import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s21491 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9298276019115222040654) (lf 155659) (lf 155659)) (node (lf 105015240155279) (lf 8560118009296671146032) (lf 105015240155279) (lf 105015240155279)) (lf 6107619411) (lf 2089087)) (node (node (lf 3288473615) (lf 1022408385615937568) (lf 3288473615) (lf 3288473615)) (lf 12819308711) (lf 14631485646) (lf 3359035)) (node (node (lf 14564139161) (lf 138003474939984) (lf 14564139161) (lf 14564139161)) (lf 4228341807) (lf 1663147) (lf 3449251)) (node (node (lf 11342766245) (lf 6789122477532624715798) (lf 11342766245) (lf 11342766245)) (lf 6107553867) (lf 2056419) (lf 138555109113976))) (node (node (node (lf 598041) (lf 1022431474018287628) (lf 598041) (lf 598041)) (node (lf 11216124826914795126800) (lf 1044956072983199812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12618104419557713788950) (lf 17047716088)) (node (node (lf 14027071633) (lf 1022424878559035428) (lf 14027071633) (lf 14027071633)) (lf 11511308765289616048152) (lf 57731273252903) (lf 3244369)) (node (node (lf 4228128783) (lf 7674521152677973508110) (lf 4228128783) (lf 4228128783)) (lf 8338874188302428700867) (lf 16980484269) (lf 3506559)) (node (node (lf 11611234467) (lf 6789122479731647971354) (lf 11611234467) (lf 11611234467)) (lf 12249124497688531337228) (lf 7986798679) (lf 9298239972726016966702))) (node (node (node (lf 13624254603) (lf 1022407285298987028) (lf 13624254603) (lf 13624254603)) (lf 3959857203) (lf 8120901719) (lf 3293453)) (node (node (lf 1220629) (lf 124809335144496) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665754) (lf 8121032745) (lf 3318163)) (node (node (lf 11476967587) (lf 990883187016384526) (lf 11476967587) (lf 11476967587)) (lf 118211393151171) (lf 16040911055) (lf 136351522422836)) (node (node (lf 97318390292645) (lf 990888685782564896) (lf 97318390292645) (lf 97318390292645)) (lf 12322920480632667160590) (lf 1693419987324829752) (lf 138550948364346))) (node (node (node (lf 112159850864778) (lf 1022424877619511318) (lf 112159850864778) (lf 112159850864778)) (lf 31339638464533) (lf 14832853203) (lf 3309861)) (node (node (lf 5972893719) (lf 1022424880303865918) (lf 5972893719) (lf 5972893719)) (lf 9224227823600260169882) (lf 909355) (lf 3506539)) (node (node (lf 11745419427) (lf 6936768486617095995412) (lf 11745419427) (lf 11745419427)) (lf 7047028805) (lf 16175145169) (lf 136353133035596)) (node (node (lf 8707655931444491223180) (lf 7010555471708161441828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7583965263) (lf 2089211) (lf 139652339056726)))) (node (node (node (node (lf 548899) (lf 1022395190134030348) (lf 548899) (lf 548899)) (node (lf 105015105872015) (lf 990906279579484216) (lf 105015105872015) (lf 105015105872015)) (lf 14698569923) (lf 1720444884832075838)) (node (node (lf 5435957261) (lf 1022421579755667488) (lf 5435957261) (lf 5435957261)) (lf 16577405079) (lf 5973352481) (lf 3522875)) (node (node (lf 120409073868939) (lf 138003475005528) (lf 120409073868939) (lf 120409073868939)) (lf 12819325103) (lf 7584194637) (lf 3375485)) (node (node (lf 11879653541) (lf 7969714098252183502870) (lf 11879653541) (lf 11879653541)) (lf 13758980235) (lf 1859763) (lf 113261375242286))) (node (node (node (lf 1384593) (lf 1022399588314824718) (lf 1384593) (lf 1384593)) (lf 97318524526737) (lf 16577667287) (lf 3416479)) (node (node (lf 1812111379) (lf 124809335046180) (lf 1812111379) (lf 1812111379)) (lf 12416622745) (lf 128108608413863) (lf 3391829)) (node (node (lf 4228046863) (lf 6789095451536813932558) (lf 4228046863) (lf 4228046863)) (lf 112163609419970) (lf 8523751535) (lf 126455380754476)) (node (node (lf 12550791339) (lf 7969714100451206758426) (lf 12550791339) (lf 12550791339)) (lf 130306155323533) (lf 2040055) (lf 136351522422836))) (node (node (node (lf 11476885643) (lf 1022424877485293588) (lf 11476885643) (lf 11476885643)) (lf 12148170915) (lf 136354006221000) (lf 3227925)) (node (node (lf 10201768082) (lf 1022424879901212728) (lf 10201768082) (lf 10201768082)) (lf 105016045559987) (lf 136905372803303) (lf 3490145)) (node (node (lf 3557138469) (lf 990888684574605326) (lf 3557138469) (lf 3557138469)) (lf 963883583378350274) (lf 16040714415) (lf 119859250413626)) (node (node (lf 95119232770189) (lf 7674701306558673305632) (lf 95119232770189) (lf 95119232770189)) (lf 114912858267791) (lf 16712114393) (lf 113263388508236))) (node (node (node (lf 5301985295) (lf 138003474464790) (lf 5301985295) (lf 5301985295)) (lf 101716973625493) (lf 14698504347) (lf 3309863)) (node (node (lf 3825475609) (lf 1022425980218163268) (lf 3825475609) (lf 3825475609)) (lf 68723570860077) (lf 1941731) (lf 3441009)) (node (node (lf 1035923583082487970) (lf 990906277163565076) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 13490512069) (lf 8892402629997261095088) (lf 131955220676686)) (node (node (lf 1433647) (lf 7010609514903689986084) (lf 1433647) (lf 1433647)) (lf 132505178595533) (lf 208915598884972) (lf 131956831289446)))) (node (node (node (node (lf 1335443) (lf 1022405085738827788) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 8560145037491505184828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5973254165) (lf 2089199)) (node (node (lf 9731956877) (lf 1022435873407041568) (lf 9731956877) (lf 9731956877)) (lf 855785096216887446) (lf 1859779) (lf 3350935)) (node (node (lf 119859250946186) (lf 990906276626694156) (lf 119859250946186) (lf 119859250946186)) (lf 139650796044462) (lf 892973) (lf 3473789)) (node (node (lf 15637815465) (lf 990888685111476246) (lf 15637815465) (lf 15637815465)) (lf 14698504387) (lf 16712114357) (lf 136351119769646))) (node (node (node (lf 1646761) (lf 1022408384407977998) (lf 1646761) (lf 1646761)) (lf 132503030833321) (lf 14430134423) (lf 3211529)) (node (node (lf 12013707411) (lf 1022431475763118118) (lf 12013707411) (lf 12013707411)) (lf 136901614280873) (lf 1908841) (lf 3424599)) (node (node (lf 10805772432) (lf 990876589946519566) (lf 10805772432) (lf 10805772432)) (lf 1630279) (lf 8523735119) (lf 1425454)) (node (node (lf 1417261) (lf 990888685379911706) (lf 1417261) (lf 1417261)) (lf 8707800064226900869260) (lf 16577781975) (lf 9150666023434607001652))) (node (node (node (lf 1206988890464952330) (lf 124809334915092) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 1466515) (lf 1117012018962432152) (lf 3211543)) (node (node (lf 1237015) (lf 124809335210040) (lf 1237015) (lf 1237015)) (lf 103916399648923) (lf 1117024664621465768) (lf 3457381)) (node (node (lf 94569275629730) (lf 990896381156114446) (lf 94569275629730) (lf 94569275629730)) (lf 1035945575865442498) (lf 13577312605488510992432) (lf 1753174)) (node (node (lf 130304007577765) (lf 7969930276531855818784) (lf 130304007577765) (lf 130304007577765)) (lf 13893198023) (lf 16711884985) (lf 139651667968076))) (node (node (node (lf 95667176464522) (lf 1022413882771505178) (lf 95667176464522) (lf 95667176464522)) (lf 9002857885867424759972) (lf 16913244378) (lf 3244337)) (node (node (lf 10805780631) (lf 1044959921273897028) (lf 10805780631) (lf 10805780631)) (lf 139100906021045) (lf 1958115) (lf 3391859)) (node (node (lf 3825541159) (lf 6493947550754970746902) (lf 3825541159) (lf 3825541159)) (lf 14027399365) (lf 1666398940255895602) (lf 136353804124246)) (node (node (lf 34637904994319) (lf 6789194543922755797030) (lf 34637904994319) (lf 34637904994319)) (lf 1080978823360118984) (lf 16980549853) (lf 136355548954736)))) (node (node (node (node (lf 204817) (lf 1022420478901846028) (lf 204817) (lf 204817)) (node (lf 1450033) (lf 1044956072446328892) (lf 1450033) (lf 1450033)) (lf 186922882859028) (lf 17114833137)) (node (node (lf 10805715085) (lf 1022413883442593828) (lf 10805715085) (lf 10805715085)) (lf 1107989974287171734) (lf 195720318353444) (lf 3342663)) (node (node (lf 2214813711) (lf 5903633721598635327502) (lf 2214813711) (lf 2214813711)) (lf 14161584323) (lf 16980517101) (lf 3383707)) (node (node (lf 3959791659) (lf 7969849206241004863510) (lf 3959791659) (lf 3959791659)) (lf 12249124497688531386436) (lf 8121147495) (lf 8855364992568851546158))) (node (node (node (lf 1812045835) (lf 1022435872199081998) (lf 1812045835) (lf 1812045835)) (lf 1080961229026328720) (lf 9076770979996205891734) (lf 3326217)) (node (node (lf 14161207443) (lf 1022418282294476848) (lf 14161207443) (lf 14161207443)) (lf 34638710399019) (lf 66528037642343) (lf 3440987)) (node (node (lf 10805772432) (lf 7674566188674247294990) (lf 10805772432) (lf 10805772432)) (lf 12027736546106405347394) (lf 17114734831) (lf 1474612)) (node (node (lf 26941055082509) (lf 6493992592248802672672) (lf 26941055082509) (lf 26941055082509)) (lf 1695823) (lf 66527500640313) (lf 119859250413626))) (node (node (node (lf 1207006484530069517) (lf 1022407285433204758) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 31339638579221) (lf 1558312547387064346) (lf 3178789)) (node (node (lf 1253401) (lf 1022431477239513148) (lf 1253401) (lf 1253401)) (lf 9224227824150620029098) (lf 909421) (lf 3228009)) (node (node (lf 56628003282983) (lf 6789122476433113088020) (lf 56628003282983) (lf 56628003282983)) (lf 5973286983) (lf 16175194289) (lf 2031736)) (node (node (lf 130304812884133) (lf 8560262115688654241824) (lf 130304812884133) (lf 130304812884133)) (lf 8781587041621250719886) (lf 1040507) (lf 126458199326806))) (node (node (node (lf 113261375774858) (lf 124809334964250) (lf 113261375774858) (lf 113261375774858)) (lf 9002857885867424645268) (lf 14698602703) (lf 3211577)) (node (node (lf 12416393365) (lf 138003474858054) (lf 12416393365) (lf 12416393365)) (lf 138551150198964) (lf 1859787) (lf 3252619)) (node (node (lf 7046766629) (lf 7674539171474529533974) (lf 7046766629) (lf 7046766629)) (lf 15638077641) (lf 2007219) (lf 136354877866086)) (node (node (lf 105015240155307) (lf 990895283255083046) (lf 105015240155307) (lf 105015240155307)) (lf 1080978823225868432) (lf 16980353213) (lf 8486466156383682871372))))) (node (node (node (node (node (lf 286731) (lf 9150621006130030886998) (lf 286731) (lf 286731)) (node (lf 131404458762415) (lf 7010609521500759752752) (lf 131404458762415) (lf 131404458762415)) (lf 14698602707) (lf 1720444884832141422)) (node (node (lf 5435957263) (lf 1022413883174158368) (lf 5435957263) (lf 5435957263)) (lf 12819308695) (lf 17047437526) (lf 3391803)) (node (node (lf 1269787) (lf 1044959922079203408) (lf 1269787) (lf 1269787)) (lf 69823216705583) (lf 9224444023323630321834) (lf 3506553)) (node (node (lf 11879653543) (lf 6936696430122569564182) (lf 11879653543) (lf 11879653543)) (lf 13893214411) (lf 2056403) (lf 117659287601196))) (node (node (node (lf 598057) (lf 1022435872064864268) (lf 598057) (lf 598057)) (node (lf 11216124826914795094032) (lf 990910679236673616) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14564384979) (lf 17047716080)) (node (node (lf 14027202705) (lf 1022425978070679588) (lf 14027202705) (lf 14027202705)) (lf 1405189058262794264) (lf 13208400242012188368966) (lf 3260753)) (node (node (lf 1812127759) (lf 990874390923231246) (lf 1812127759) (lf 1812127759)) (lf 1613893) (lf 15906480301) (lf 3539327)) (node (node (lf 12550774955) (lf 6936696432321592819738) (lf 12550774955) (lf 12550774955)) (lf 114912724082829) (lf 17114800375) (lf 9298276001523035996206))) (node (node (node (lf 10403045515) (lf 1022413882368851988) (lf 10403045515) (lf 10403045515)) (lf 3959840787) (lf 991321) (lf 3162383)) (node (node (lf 1243022086067363858) (lf 138003474677808) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 94905178124558541550600218) (lf 66528037642313) (lf 3375457)) (node (node (lf 12013838499) (lf 6789194530728616263694) (lf 12013838499) (lf 12013838499)) (lf 127007486173379) (lf 16040911023) (lf 138550545711156)) (node (node (lf 103915728511147) (lf 7969822190140798730272) (lf 103915728511147) (lf 103915728511147)) (lf 14027448523) (lf 16712130777) (lf 139650460008506))) (node (node (node (lf 112161729912970) (lf 1022431474689376278) (lf 112161729912970) (lf 112161729912970)) (lf 33538661720085) (lf 14832853147) (lf 3162407)) (node (node (lf 2214797333) (lf 1022431477373730878) (lf 2214797333) (lf 2214797333)) (lf 1548349) (lf 614443) (lf 3285391)) (node (node (lf 127005338427555) (lf 7010555462912068419604) (lf 127005338427555) (lf 127005338427555)) (lf 5973352521) (lf 16175145137) (lf 139651667968076)) (node (node (lf 8707709976289488486540) (lf 8560081973902582349860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7583965261) (lf 2056411) (lf 126458467762266)))) (node (node (node (node (lf 1204363) (lf 1022398488668962828) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 1044956072177893432) (lf 131403384938639) (lf 131403384938639)) (lf 14698569875) (lf 14093884496544902529086)) (node (node (lf 3288604689) (lf 1022424878290599968) (lf 3288604689) (lf 3288604689)) (lf 12819259543) (lf 23623041104) (lf 3195197)) (node (node (lf 102264984453258) (lf 1044959922616074328) (lf 102264984453258) (lf 102264984453258)) (lf 17114325179) (lf 7584194605) (lf 3391869)) (node (node (lf 12416524453) (lf 990879889018322966) (lf 12416524453) (lf 12416524453)) (lf 13893198019) (lf 1728691) (lf 117659421818926))) (node (node (node (lf 1646737) (lf 1022401787338113038) (lf 1646737) (lf 1646737)) (lf 132503030849709) (lf 14564384919) (lf 3514795)) (node (node (lf 1812127763) (lf 1044959919126413348) (lf 1812127763) (lf 1812127763)) (lf 16711622837) (lf 9076870068535266394310) (lf 3424597)) (node (node (lf 1318945) (lf 7010456380421731205134) (lf 1318945) (lf 1318945)) (lf 13423386818) (lf 7584211023) (lf 131952938975276)) (node (node (lf 11745452171) (lf 990879889286758426) (lf 11745452171) (lf 11745452171)) (lf 121509793800333) (lf 17114783975) (lf 139650057355316))) (node (node (node (lf 13624369291) (lf 1022425976996937748) (lf 13624369291) (lf 13624369291)) (lf 12148170899) (lf 119311374549144) (lf 3277077)) (node (node (lf 98966248267922) (lf 1022425979412856888) (lf 98966248267922) (lf 98966248267922)) (lf 105016045559979) (lf 136905372803273) (lf 3514795)) (node (node (lf 10773132750418941878306) (lf 7010609502809062080526) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1035941177416278210) (lf 1974385) (lf 136351925076026)) (node (node (lf 103915460059277) (lf 7969849211738563002400) (lf 103915460059277) (lf 103915460059277)) (lf 16040730831) (lf 16712114361) (lf 117661435084876))) (node (node (node (lf 9961593105863934074890) (lf 1044959918186889238) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 134702591025301) (lf 9224362949183415074970) (lf 3457325)) (node (node (lf 5972959257) (lf 1022431477776384068) (lf 5972959257) (lf 5972959257)) (lf 68723570810925) (lf 2056429) (lf 3457393)) (node (node (lf 1384489) (lf 990910675210141716) (lf 1384489) (lf 1384489)) (lf 14027399367) (lf 974931) (lf 136353267253326)) (node (node (lf 26941189349391) (lf 990895283120865316) (lf 26941189349391) (lf 26941189349391)) (lf 132505178595473) (lf 1711436586065690684) (lf 136354877866086)))) (node (node (node (node (lf 1597587) (lf 1022407284762116108) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 990900782289698876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 186922882973764) (lf 17114718399)) (node (node (lf 10805715087) (lf 124809335013408) (lf 10805715087) (lf 10805715087)) (lf 1107989974287270054) (lf 1859747) (lf 3547567)) (node (node (lf 981886983751221386) (lf 6493920524759159963662) (lf 981886983751221386) (lf 981886983751221386)) (lf 4765294659) (lf 8389501005) (lf 3506557)) (node (node (lf 15637881001) (lf 7969822184643240591382) (lf 15637881001) (lf 15637881001)) (lf 14698504331) (lf 16980549813) (lf 138550143057966))) (node (node (node (lf 109962438312080) (lf 1022413881966198798) (lf 109962438312080) (lf 109962438312080)) (lf 132503030833297) (lf 16577650887) (lf 3227913)) (node (node (lf 14161191059) (lf 1022435873809694758) (lf 14161191059) (lf 14161191059)) (lf 136901614280857) (lf 7584161895) (lf 3490135)) (node (node (lf 10805772432) (lf 6493974567954688507918) (lf 10805772432) (lf 10805772432)) (lf 56630687899719) (lf 8523735087) (lf 112161863598126)) (node (node (lf 26941055131661) (lf 7010609509406131847194) (lf 26941055131661) (lf 26941055131661)) (lf 8707854109071898132620) (lf 2023655) (lf 9372062981116543303732))) (node (node (node (lf 1207006482650996746) (lf 1044959918052671508) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 12550824099) (lf 136354006106264) (lf 3277079)) (node (node (lf 1252047977019793426) (lf 1044959920468590648) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 103916399583387) (lf 1080992019110232232) (lf 3506533)) (node (node (lf 98967322140834) (lf 990906276760911886) (lf 98967322140834) (lf 98967322140834)) (lf 1646665) (lf 13577312605488510795824) (lf 1785946)) (node (node (lf 103915728511117) (lf 990906277968871456) (lf 103915728511117) (lf 103915728511117)) (lf 13893197967) (lf 136904835801273) (lf 136353267253326))) (node (node (node (lf 113259362508938) (lf 1022424877887946778) (lf 113259362508938) (lf 113259362508938)) (lf 9002857885867424759956) (lf 138553297944780) (lf 3260721)) (node (node (lf 12416393367) (lf 1022431477910601798) (lf 12416393367) (lf 12416393367)) (lf 139100906021037) (lf 2056431) (lf 3424627)) (node (node (lf 7046766631) (lf 6789095455934860443670) (lf 7046766631) (lf 7046766631)) (lf 14564270277) (lf 2023669) (lf 131956025983066)) (node (node (lf 34637770711055) (lf 990888686185218086) (lf 34637770711055) (lf 34637770711055)) (lf 941365585509941392) (lf 16980549821) (lf 139654083887216)))) (node (node (node (node (lf 335889) (lf 1022421578413490188) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 990906279982137406) (lf 62125695688749) (lf 62125695688749)) (lf 1761367) (lf 17114800369)) (node (node (lf 11879456909) (lf 1022418281489170468) (lf 11879456909) (lf 11879456909)) (lf 1107989973884518550) (lf 195720049623076) (lf 3457357)) (node (node (lf 4228128795) (lf 6493929531958414721038) (lf 4228128795) (lf 4228128795)) (lf 13624729795) (lf 16175177933) (lf 3408255)) (node (node (lf 3959808043) (lf 990896381692985366) (lf 3959808043) (lf 3959808043)) (lf 12248998395249496195084) (lf 8121147479) (lf 9298086850338686091310))) (node (node (node (lf 9597722763) (lf 124809334865934) (lf 9597722763) (lf 9597722763)) (lf 1080961229026295952) (lf 1777753) (lf 3195149)) (node (node (lf 12013756563) (lf 1022424879364341808) (lf 12013756563) (lf 12013756563)) (lf 34638710399003) (lf 8121098345) (lf 3473755)) (node (node (lf 10805772432) (lf 7969714093854136991758) (lf 10805772432) (lf 10805772432)) (lf 12027736550504451858498) (lf 16175194319) (lf 112162266251316)) (node (node (lf 33538393350157) (lf 6789194540624220913696) (lf 33538393350157) (lf 33538393350157)) (lf 44535523106831) (lf 1693419988264484952) (lf 126456320278586))) (node (node (node (lf 112711552835723) (lf 1022408384944848918) (lf 112711552835723) (lf 112711552835723)) (lf 33538661834773) (lf 1558312547386998810) (lf 3195173)) (node (node (lf 1677910037) (lf 1022435875286089788) (lf 1677910037) (lf 1677910037)) (lf 9224227824150620029082) (lf 893003) (lf 3309929)) (node (node (lf 1324083581899038754) (lf 7969714097152671875092) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 7047028807) (lf 16175177961) (lf 2064508)) (node (node (lf 130303739076749) (lf 1044956070567280672) (lf 130303739076749) (lf 130303739076749)) (lf 1712209) (lf 1007707) (lf 131955757547606))) (node (node (node (lf 1187857) (lf 138003474497562) (lf 1187857) (lf 1187857)) (lf 12819308723) (lf 17114554583) (lf 3227961)) (node (node (lf 14563877013) (lf 1044959921408114758) (lf 14563877013) (lf 14563877013)) (lf 138551150198956) (lf 1859755) (lf 3375481)) (node (node (lf 3825606697) (lf 7969687076654419230742) (lf 3825606697) (lf 3825606697)) (lf 15638143177) (lf 2023651) (lf 138553901154406)) (node (node (lf 97318524510351) (lf 990896382766727206) (lf 97318524510351) (lf 97318524510351)) (lf 1728595) (lf 139104664395965) (lf 8855401037858544992332))))) (node (node (node (node (node (lf 548875) (lf 9298276023513268551766) (lf 548875) (lf 548875)) (node (lf 131403519221903) (lf 990895283926171696) (lf 131403519221903) (lf 131403519221903)) (lf 14430134467) (lf 14093884496544902529086)) (node (node (lf 2214731789) (lf 1022418281220735008) (lf 2214731789) (lf 2214731789)) (lf 16577454265) (lf 17047437518) (lf 3473723)) (node (node (lf 6107389979) (lf 124809335472216) (lf 6107389979) (lf 6107389979)) (lf 8523341883) (lf 925805) (lf 3187075)) (node (node (lf 12416524455) (lf 7010483406417541988374) (lf 12416524455) (lf 12416524455)) (lf 13758980291) (lf 2056371) (lf 102266258800686))) (node (node (node (lf 1188989886728962064) (lf 124809334849548) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11216124826914660876304) (lf 1044956073788506192) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 119311441748119) (lf 17047683312)) (node (node (lf 1204243) (lf 1022431475628900388) (lf 1204243) (lf 1204243)) (lf 11511308765289616048152) (lf 131407277777063) (lf 3293521)) (node (node (lf 4228079639) (lf 5903651735997144842254) (lf 4228079639) (lf 4228079639)) (lf 598085) (lf 1957999) (lf 98967589650476)) (node (node (lf 11611234443) (lf 7010483408616565243930) (lf 11611234443) (lf 11611234443)) (lf 121510062301381) (lf 16712130791) (lf 117659824472116))) (node (node (node (lf 11476787339) (lf 1022418280415428628) (lf 11476787339) (lf 11476787339)) (lf 1482931) (lf 136903762043081) (lf 3178773)) (node (node (lf 99516071190675) (lf 1044959919931719728) (lf 99516071190675) (lf 99516071190675)) (lf 94905178115550791936065562) (lf 66528037642281) (lf 3408225)) (node (node (lf 8338730055520019054755) (lf 7010555459613533536270) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 127008023044291) (lf 17114718415) (lf 139650057355316)) (node (node (lf 97318390292621) (lf 7010609512704666730528) (lf 97318390292621) (lf 97318390292621)) (lf 114912858300559) (lf 16712130745) (lf 8855364999165921312826))) (node (node (node (lf 112161729937549) (lf 1022435872735952918) (lf 112161729937549) (lf 112161729937549)) (lf 103916265447589) (lf 121510733439131) (lf 3211559)) (node (node (lf 3825410069) (lf 1022435875420307518) (lf 3825410069) (lf 3825410069)) (lf 33539064504365) (lf 13355992209000642461738) (lf 3375473)) (node (node (lf 15503515811) (lf 7969822183543728963604) (lf 15503515811) (lf 15503515811)) (lf 7047094345) (lf 132506789224625) (lf 117661569302606)) (node (node (lf 8707709974640019669132) (lf 990893084097576996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7583965201) (lf 2056379) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 1022399588180606988) (lf 1335435) (lf 1335435)) (node (lf 7010555477762724118670) (lf 7231979464182001549372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 981902380672499858) (lf 2089207)) (node (node (lf 5436088337) (lf 1022425977802244128) (lf 5436088337) (lf 5436088337)) (lf 12819161239) (lf 23623041056) (lf 3244349)) (node (node (lf 119857170497674) (lf 127558584336488) (lf 119857170497674) (lf 119857170497674)) (lf 140200551866543) (lf 1024109) (lf 3416479)) (node (node (lf 15637749925) (lf 8560009908611962896406) (lf 15637749925) (lf 15637749925)) (lf 14698537163) (lf 9224480056518695862450) (lf 119858445107246))) (node (node (node (lf 1384601) (lf 1022405085873045518) (lf 1384601) (lf 1384601)) (lf 132503030849705) (lf 119311441649815) (lf 3383707)) (node (node (lf 10134659219) (lf 1022413883576811558) (lf 10134659219) (lf 10134659219)) (lf 16711622825) (lf 9076870068535266394278) (lf 3490133)) (node (node (lf 270361) (lf 7674539167076483022862) (lf 270361) (lf 270361)) (lf 13691822274) (lf 7584210991) (lf 136350985551916)) (node (node (lf 12550758563) (lf 8560009910810986151962) (lf 12550758563) (lf 12550758563)) (lf 8707854109071898132676) (lf 17114783959) (lf 7600977391653600460852))) (node (node (node (lf 7453250302387237781643) (lf 1022431474555158548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1532083) (lf 136354006220952) (lf 3293461)) (node (node (lf 12080816274) (lf 1022431476971077688) (lf 12080816274) (lf 12080816274)) (lf 105016045559963) (lf 136905372803241) (lf 3391845)) (node (node (lf 99517413499043) (lf 990895281644470286) (lf 99517413499043) (lf 99517413499043)) (lf 1035945575462789314) (lf 62129454063665) (lf 1671244)) (node (node (lf 103915728511141) (lf 990896382364074016) (lf 103915728511141) (lf 103915728511141)) (lf 14027448463) (lf 16712016089) (lf 136353133035596))) (node (node (node (lf 113809185431691) (lf 1022405086678351898) (lf 113809185431691) (lf 113809185431691)) (lf 103915996881045) (lf 139103053766861) (lf 3457327)) (node (node (lf 5973155865) (lf 1022435875822960708) (lf 5973155865) (lf 5973155865)) (lf 1423205656064065580) (lf 1941707) (lf 3482023)) (node (node (lf 2751782949) (lf 1044956069761974292) (lf 2751782949) (lf 2751782949)) (lf 14564270279) (lf 974899) (lf 139651802185806)) (node (node (lf 34637904994343) (lf 990906278237306916) (lf 34637904994343) (lf 34637904994343)) (lf 132505178579145) (lf 208915598884924) (lf 138553901154406)))) (node (node (node (node (lf 1597603) (lf 1022408384273760268) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 990906279847919676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 186922882973716) (lf 2089151)) (node (node (lf 11879456911) (lf 1044959918857977888) (lf 11879456911) (lf 11879456911)) (lf 1107989974287270038) (lf 7046996005) (lf 3162439)) (node (node (lf 981886983751221386) (lf 7010429358823966933006) (lf 981886983751221386) (lf 981886983751221386)) (lf 13356277955) (lf 8389500973) (lf 3539325)) (node (node (lf 1400875) (lf 7010609507207108591638) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 2023543) (lf 139649654702126))) (node (node (node (lf 1138699) (lf 1022424877082640398) (lf 1138699) (lf 1138699)) (lf 797232803100295312) (lf 14430036119) (lf 3260681)) (node (node (lf 10403111059) (lf 124809335062566) (lf 10403111059) (lf 10403111059)) (lf 1116994424494424216) (lf 8121032807) (lf 3359067)) (node (node (lf 1319064) (lf 6789122473134578204686) (lf 1319064) (lf 1319064)) (lf 56630687948871) (lf 7449731119) (lf 131953073193006)) (node (node (lf 33538124898317) (lf 7969849208440028119066) (lf 33538124898317) (lf 33538124898317)) (lf 8707854107422429315212) (lf 2023639) (lf 113262180548666))) (node (node (node (lf 9887797121270329483274) (lf 1022401787874983958) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12550824083) (lf 1794139) (lf 3293463)) (node (node (lf 14429642899) (lf 1022424880169648188) (lf 14429642899) (lf 14429642899)) (lf 105015911276699) (lf 1117020816129196200) (lf 3424615)) (node (node (lf 98967590576290) (lf 990910674807488526) (lf 98967590576290) (lf 98967590576290)) (lf 4899528773) (lf 16175194345) (lf 1884262)) (node (node (lf 130304812916909) (lf 8560226086891635212320) (lf 130304812916909) (lf 130304812916909)) (lf 13893165199) (lf 9187586568371679461560) (lf 138552290541646))) (node (node (node (lf 927837190414786698) (lf 1022431474957811738) (lf 927837190414786698) (lf 927837190414786698)) (lf 9002839869819446395028) (lf 138553297944780) (lf 3309873)) (node (node (lf 14563877015) (lf 1022435875957178438) (lf 14563877015) (lf 14563877015)) (lf 139100905971885) (lf 1958091) (lf 3506547)) (node (node (lf 3288670245) (lf 6936669408524805292054) (lf 3288670245) (lf 3288670245)) (lf 15638012101) (lf 2007267) (lf 139652607492186)) (node (node (lf 91277957943850287122169870) (lf 8560081975002093977638) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1080978823360118928) (lf 16980484317) (lf 139654620758136)))) (node (node (node (node (lf 598033) (lf 1022424876948422668) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 990910678028714046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 48934106488855) (lf 16980582641)) (node (node (lf 14026940557) (lf 1022420480512458788) (lf 14026940557) (lf 14026940557)) (lf 1515577) (lf 195720318058532) (lf 3490125)) (node (node (lf 2214780943) (lf 6789077437138304417806) (lf 2214780943) (lf 2214780943)) (lf 14161600707) (lf 16175177901) (lf 3441023)) (node (node (lf 3959775243) (lf 990906277297782806) (lf 3959775243) (lf 3959775243)) (lf 12249124497688531386380) (lf 8523800679) (lf 8855401021365870575662))) (node (node (node (lf 10403029131) (lf 1044959917650018318) (lf 10403029131) (lf 10403029131)) (lf 1080961228892078224) (lf 729175) (lf 3244301)) (node (node (lf 14161240211) (lf 1022431476434206768) (lf 14161240211) (lf 14161240211)) (lf 33539064487963) (lf 7584161833) (lf 3490139)) (node (node (lf 2617548835) (lf 990879888481452046) (lf 2617548835) (lf 2617548835)) (lf 118210990497987) (lf 16175194287) (lf 126455917625396)) (node (node (lf 33538124849165) (lf 7010555469509138186272) (lf 33538124849165) (lf 33538124849165)) (lf 12322920481182758551622) (lf 1693419988264484920) (lf 131953878499386))) (node (node (node (lf 112711552868493) (lf 1022413882503069718) (lf 112711552868493) (lf 112711552868493)) (lf 33538930286629) (lf 12765696388194831515674) (lf 3227941)) (node (node (lf 2214797335) (lf 138003474776124) (lf 2214797335) (lf 2214797335)) (lf 9224227824150619963546) (lf 892971) (lf 3391851)) (node (node (lf 1324114368224616482) (lf 6493992585651732906004) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 5436416069) (lf 16175177937) (lf 2080894)) (node (node (lf 6936768500368374268044) (lf 6789194542823244169252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5436465229) (lf 1007675) (lf 136353804124246))) (node (node (node (lf 1140973581) (lf 1044959918455324698) (lf 1140973581) (lf 1140973581)) (lf 12416606375) (lf 17114554575) (lf 3277113)) (node (node (lf 12416458905) (lf 1022435876628267088) (lf 12416458905) (lf 12416458905)) (lf 138551150149804) (lf 2056395) (lf 3408249)) (node (node (lf 7046832169) (lf 990876590483390486) (lf 7046832169) (lf 7046832169)) (lf 5302231115) (lf 2023635) (lf 136355548954736)) (node (node (lf 105015240155303) (lf 6936804530807277813808) (lf 105015240155303) (lf 105015240155303)) (lf 712787) (lf 139104127525053) (lf 9371909871923351961676))))) (node (node (node (node (node (lf 286739) (lf 9298276032309361573990) (lf 286739) (lf 286739)) (node (lf 105015105904783) (lf 990896383437815856) (lf 105015105904783) (lf 105015105904783)) (lf 14430134419) (lf 1720444884832141374)) (node (node (lf 3288473613) (lf 1022420480244023328) (lf 3288473613) (lf 3288473613)) (lf 12416508055) (lf 17047404750) (lf 3506491)) (node (node (lf 120409073868947) (lf 120960775577688) (lf 120409073868947) (lf 120409073868947)) (lf 8523341871) (lf 8389533805) (lf 3219847)) (node (node (lf 15637749927) (lf 7674566193072293806102) (lf 15637749927) (lf 15637749927)) (lf 14698520779) (lf 1859795) (lf 8855274920576303972398))) (node (node (node (lf 1253521) (lf 1044959917515800588) (lf 1253521) (lf 1253521)) (node (lf 97318524526761) (lf 1044956074325377112) (lf 97318524526761) (lf 97318524526761)) (lf 14564384967) (lf 16913465584)) (node (node (lf 1543675923) (lf 1022435873675477028) (lf 1543675923) (lf 1543675923)) (lf 12416622761) (lf 135805324288199) (lf 3375445)) (node (node (lf 4228079631) (lf 6493947546356924235790) (lf 4228079631) (lf 4228079631)) (lf 630853) (lf 7584211047) (lf 1409068)) (node (node (lf 11745452195) (lf 7674566195271317061658) (lf 11745452195) (lf 11745452195)) (lf 121510062301325) (lf 16712130775) (lf 131953475846196))) (node (node (node (lf 13624270987) (lf 1022420479438716948) (lf 13624270987) (lf 13624270987)) (lf 12550840499) (lf 136903762043033) (lf 3195157)) (node (node (lf 98966248267922) (lf 1022420481854636088) (lf 98966248267922) (lf 98966248267922)) (lf 94905178124557991190806554) (lf 108807751488355205487591464) (lf 3440993)) (node (node (lf 1351717) (lf 7969786151448175050766) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 17114718383) (lf 1523770)) (node (node (lf 103915460059301) (lf 990895282852429856) (lf 103915460059301) (lf 103915460059301)) (lf 14027448519) (lf 16712114409) (lf 8855401027962940342330))) (node (node (node (lf 1171471) (lf 124809334931478) (lf 1171471) (lf 1171471)) (lf 103916265447573) (lf 14698569883) (lf 3227943)) (node (node (lf 5972893717) (lf 1044959920871243838) (lf 5972893717) (lf 5972893717)) (lf 68723570860085) (lf 1958125) (lf 3408241)) (node (node (lf 15503581351) (lf 7969849205141493235732) (lf 15503581351) (lf 15503581351)) (lf 7047159881) (lf 16174948529) (lf 126457662455886)) (node (node (lf 8707709976289488437388) (lf 8560118002699601379364) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 101553901283135817486237712) (lf 2072701) (lf 139652607492186)))) (node (node (node (node (lf 1597579) (lf 1022401787203895308) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 990896384243122236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5973368901) (lf 17114783935)) (node (node (lf 5436219409) (lf 1022431475360464928) (lf 5436219409) (lf 5436219409)) (lf 16577454231) (lf 1892579) (lf 3277117)) (node (node (lf 119859250946194) (lf 990895281510252556) (lf 119859250946194) (lf 119859250946194)) (lf 17114325167) (lf 893005) (lf 3441021)) (node (node (lf 12416589993) (lf 7010555464011580047382) (lf 12416589993) (lf 12416589993)) (lf 13893197963) (lf 16980582645) (lf 126455514972206))) (node (node (node (lf 1646745) (lf 1022407284896333838) (lf 1646745) (lf 1646745)) (lf 132503030849681) (lf 14430134471) (lf 3178761)) (node (node (lf 10403094675) (lf 1022424878693253158) (lf 10403094675) (lf 10403094675)) (lf 16711622809) (lf 9076870067985174806694) (lf 3408215)) (node (node (lf 270353) (lf 7969687072256372719630) (lf 270353) (lf 270353)) (lf 13691846853) (lf 8523735143) (lf 138550008840236)) (node (node (lf 12550758539) (lf 7010555466210603302938) (lf 12550758539) (lf 12550758539)) (lf 8117504253868195217548) (lf 2089207) (lf 9150620987438333214772))) (node (node (node (lf 1155085) (lf 1022435872601735188) (lf 1155085) (lf 1155085)) (lf 1466531) (lf 1117012018962432152) (lf 3162391)) (node (node (lf 12080840853) (lf 1022435875017654328) (lf 12080840853) (lf 12080840853)) (lf 103916399648939) (lf 1117024664621465800) (lf 3424613)) (node (node (lf 99517413531813) (lf 7969849201842958352398) (lf 99517413531813) (lf 99517413531813)) (lf 1035945575865450695) (lf 13577312605488510992464) (lf 1687630)) (node (node (lf 97318390243469) (lf 8560145022098342395936) (lf 97318390243469) (lf 97318390243469)) (lf 131405666967695) (lf 16712016057) (lf 138552156323916))) (node (node (node (lf 113811198697611) (lf 1022407285701640218) (lf 113811198697611) (lf 113811198697611)) (lf 6936804533563976614036) (lf 14832845004) (lf 3211569)) (node (node (lf 10268893333) (lf 124809335308356) (lf 10268893333) (lf 10268893333)) (lf 103916399665325) (lf 1941675) (lf 3359091)) (node (node (lf 3288670247) (lf 5903651740395191353366) (lf 3288670247) (lf 3288670247)) (lf 15638012103) (lf 679987) (lf 126458199326806)) (node (node (lf 26941189316623) (lf 1044956070835716132) (lf 26941189316623) (lf 26941189316623)) (lf 132505178579089) (lf 1711436586065690684) (lf 139653412798566)))) (node (node (node (node (lf 106663500726410) (lf 1022413881831981068) (lf 106663500726410) (lf 106663500726410)) (node (lf 8781505959233624260750) (lf 990910677894496316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 186922480205844) (lf 17114833145)) (node (node (lf 14026940559) (lf 1022408385884373028) (lf 14026940559) (lf 14026940559)) (lf 1107986675349635222) (lf 195720318353476) (lf 3293511)) (node (node (lf 2214813719) (lf 5682272792713718054926) (lf 2214813719) (lf 2214813719)) (lf 13624713411) (lf 7315497005) (lf 3359103)) (node (node (lf 3154485291) (lf 990895282181341206) (lf 3154485291) (lf 3154485291)) (lf 44535388872717) (lf 8523817079) (lf 8855355985369596788782))) (node (node (node (lf 1006739467) (lf 1022431474152505358) (lf 1006739467) (lf 1006739467)) (lf 1080961229026328744) (lf 16577650839) (lf 3293449)) (node (node (lf 12013723795) (lf 1044959919260631078) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 7047274537) (lf 3391835)) (node (node (lf 1319056) (lf 7010483402019495477262) (lf 1319056) (lf 1319056)) (lf 12027664488512367419458) (lf 16175194343) (lf 102266661453876)) (node (node (lf 33538393350181) (lf 990896381961420826) (lf 33538393350181) (lf 33538393350181)) (lf 8707854109071898083468) (lf 2039929) (lf 117660227125306))) (node (node (node (lf 1207006484530044938) (lf 1022405086409916438) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 1482805) (lf 1558312547387064394) (lf 3326231)) (node (node (lf 117657945956498) (lf 1022425979681292348) (lf 117657945956498) (lf 117657945956498)) (lf 105015911211163) (lf 9150666052579047833768) (lf 3178857)) (node (node (lf 1368103) (lf 6493974571253223391252) (lf 1368103) (lf 1368103)) (lf 5436416071) (lf 16175194321) (lf 1966192)) (node (node (lf 103915460010125) (lf 990910676015448096) (lf 103915460010125) (lf 103915460010125)) (lf 16040714383) (lf 1024123) (lf 139651802185806))) (node (node (node (lf 113261375783055) (lf 1022435873004388378) (lf 113261375783055) (lf 113261375783055)) (lf 9002857884217955877012) (lf 16913244364) (lf 3178809)) (node (node (lf 10805780629) (lf 124809335324742) (lf 10805780629) (lf 10805780629)) (lf 103916332548268) (lf 1958059) (lf 3539315)) (node (node (lf 3825541157) (lf 7010456384819777716246) (lf 3825541157) (lf 3825541157)) (lf 14564335817) (lf 2007251) (lf 131956831289446)) (node (node (lf 91277957943849737030778894) (lf 8560118003799113007142) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1080978823360086160) (lf 16980484285) (lf 139654889193596)))) (node (node (node (node (lf 335897) (lf 1022425976460066828) (lf 335897) (lf 335897)) (node (lf 91882494582086001678942224) (lf 990906280384790596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12618104419557713788998) (lf 139654890193136)) (node (node (lf 11879587985) (lf 1022421580024102948) (lf 11879587985) (lf 11879587985)) (lf 1405154423310975000) (lf 1892455) (lf 3457359)) (node (node (lf 4228128791) (lf 7010438366023221690382) (lf 4228128791) (lf 4228128791)) (lf 14161633475) (lf 16980484301) (lf 3473791)) (node (node (lf 11745468587) (lf 6493974574551758274586) (lf 11745468587) (lf 11745468587)) (lf 12249124496039062568972) (lf 8523800663) (lf 9298122879135705120814))) (node (node (node (lf 11476770955) (lf 1022405086275698708) (lf 11476770955) (lf 11476770955)) (lf 1466419) (lf 8120901719) (lf 3260685)) (node (node (lf 7748434236364146507923) (lf 1022435874480783408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 94905178124558541550665770) (lf 8121032777) (lf 3539291)) (node (node (lf 11208532131) (lf 6493992582353198022670) (lf 11208532131) (lf 11208532131)) (lf 118211393167559) (lf 17114718439) (lf 131953475846196)) (node (node (lf 90673421238059478307651596) (lf 7969786161343779700768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12322920481182758551566) (lf 1693419988264353848) (lf 136351925076026))) (node (node (node (lf 94567664820362) (lf 1022418280549646358) (lf 94567664820362) (lf 94567664820362)) (lf 33538930286613) (lf 12765696388194831515674) (lf 3260709)) (node (node (lf 3825410071) (lf 1044959920737026108) (lf 3825410071) (lf 3825410071)) (lf 9224218816401005428890) (lf 909387) (lf 3457387)) (node (node (lf 1324114368627277863) (lf 6789194534027151147028) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 5973286981) (lf 16175177905) (lf 126457528238156)) (node (node (lf 8707709976289488486564) (lf 6936768495413189017636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 62127843434573) (lf 2072827) (lf 138552827412566))) (node (node (node (lf 2214731791) (lf 1022407286104293408) (lf 2214731791) (lf 2214731791)) (lf 12416606359) (lf 17114521807) (lf 3309881)) (node (node (lf 14563942553) (lf 124809335406672) (lf 14563942553) (lf 14563942553)) (lf 1564735) (lf 2056363) (lf 3424633)) (node (node (lf 7046897705) (lf 6493974572352735019030) (lf 7046897705) (lf 7046897705)) (lf 6107537483) (lf 2023603) (lf 138554572243056)) (node (node (lf 97318524477583) (lf 7010591507102250238000) (lf 97318524477583) (lf 97318524477583)) (lf 745555) (lf 9335178535360133824700) (lf 9298194954321929224270))))))
set_option maxRecDepth 524288 in
private def p21491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c8a587c19f161d2a5604d8a949573068c55c4a938a622ac2545c5e5152506060c08a8a94e7064c53942e18bca0b82235c5e308d529562368a54828b124c0a2432189220c82257c48f095d12b624784ac8957123c25542d98bca0b6216dc5e505b50b762f282dc85bf179416f45ff8bbe17fa56ec5e315b917be08285ef14612d1e0388045008f011c2814b45804a030c32386309687118c087431d869a124418e858c9683163405f8b3a967f13ec0d781ad0b1a2cf62028407002d2cee27d84f9009a2aca59cc097078a2cde02380729653123c0b38b289607169c29d848f09922c0a59ac49309f6054c0f04b2f855e2cba599c0ff02752cc600880b502d20a6a597c2ad00652bd64d5898b024624f2385caf50e1517ae2eb85ea965b123c594466b8dda19aa595c381146d17b62eb85ec9487066c5214b29899216945914a118386140a506ca0d14211a7e376869e941b12545064b2785f20792379c6f300492c9601286f300b12c8e29b84ac8d6b1ad438c86c309152c8612682928da31bb43684b1f8bc2179410083108c671be4319802496272c4c0124b15804a2c540a54b1d827e0a5a58dc50d04ea09cc0a382e3093217ac367c6cf0e021c3a0fec1fd02d1193e382864e963303f458c46f18e1a1bc42b846478e0e191a379c63b0c610a8e07482a28dab19ec33846438e021bcc2b8460b8e0a190a251c59d0a5e10e4198860b0daa128a31dc7070c752c6604f8032962f178c2384b158cb618c2589c6330df21a82588c2330065197637c865c82230404019410f8222002c0874b0f84561a2629e8212889b113451b445f85861a2422f4b0d85360a4c05a80f301ad2c2e56e846b0a06102c2048b09834a068400b469384aa094c56046898d121a4c35f4a6194c21ad2358c7010d612c1e0518032960b1a4c3444b03868e12aa302c5d90c0a15b415f4b018d8a123257fca650e112bf62a88219041d2bee2ee810508b52be6018823c95ef2acc2814af58e1a1b1255bc5e5061a151c281846907260e4455b82e095e71674297860295e302540394ab784a62ada56ec4f90b0e11aa316c62d15b92bbe0c782b4945b179451582df145a094c12a8ac295db146431246358c6a0092515c5e50a0206b40d78a2a8cf71be433d467f8d8219fa575c40108412ba629486028dbf1b7c2724ae78a3a2b561c68ad495cb102400b46298c521c2a571c3df0aa52b860d4850295bf1c6435a4add8bb6116c22c84df156918262ec860895b717940d7810905bd2b660158ad7805e04ca51cc347026d1c5e29886088d9314ec542462d8bae1c5c38d862d0c521c2435b8a388c5718ac3644a418bca290254dc02515360a9251cc45b089b136c2f444498bca28e211cc449005e113211bc239005208da56ac53b0a052b4e1c7838b002d2b462ec859d0a5e1812567c19109a92b361c18aa89597123c24981689593147454381df045605a235ec62b0d79295e2ec85e90e1218b435a871714ad2b1e38686b695870e4c5614ac58096041c561c391002d2b061c48385002d0fd630183f50d6d2afe009810c957b163455dc04b063e02f400b4ab985e614840ef4ab784aa005a36ac6d50e392ad62b586029567124424980169563167c3014aaf8e221a6e376869a955b1544555c70b0e1a1b9a372ca2f0dc92aa62918a84954f17643024aa58352084a54fca9f0e2d1b5638086d48dbb1b742724aa3813608ea1dfc4e50d761bb436f41eb89ba138c2a981eb077d107e1fe841e8c0717643014aa18d6a2a7e38c87088cdb1bb43364a9d80f201dc005802701ad0a8e1518025153719f431ac6e30c692a66128858d01720a5213cc315069504fe0c0813f02a509be137857904f12a5e04f813a952b074c02f40b3816602c42c64a93848e0b62548c24505292a3e2c880ce826f16cc09b49d9884610a42c649d5817a119c20649d193aa27641b289d093ab0d9c1b189d4951b03e40194a8b827e0542544c19f034205a2543c1830302077a1e8c3d114520d3c1a683c7062a0eb2514c36906d60eb21e8c3d114512a162f281a30a052a0e080837b030a00ca063c0af018d2a060bd829e94ff067c2918433870e140a217c433085e163253ec36b078e0fda53dc56107f129e60e9823c94ef0b340854a75813204c2539c3790b9e158426b465b8e0e196a34ac0fd02711a0638286948bdf175c34086870c5a18ac38486bd08b6136c2f74a71834607940ef82df007a29be04d806094db0de40194a6b815a0332534c0270895299e1fe843d083d299638c868094c7293c2454a618e321b0a1fac6290e350fc61f8802b07e9297e12382768833143c193841904c2127252ec43d0915296e2da858c94b3178c1c3846a94af176429883810c0615ac22b4a558bbe147c1c385ff0aee11aa529c105058d2946126858c949f28bc3614a4d829e00ca525c5e5049a0b62524c5f90c45291e2ec860909b217aa522c71b0d071c343414a4384820afa520c24d03520b6251fc3dd091528f62ec86b50d6e18b431487090e3617a426c8602947704140cd84590ade0b1a51cc24d05b51b7638686dc946f176c1ff8456946b0c54519c369065528c62ed8105058528be38c8716945b11ac2c582de945711ac204840b002d04de247854302ce12ba09ac135004e04da514c31b06a11346013802d0479133e267803109a1) (q (ReplayFast.packedGroup 6 0xe0c29d84a307b2185424f851b0e3215a42e787df8fbe177c3104b17821e02fa3efc1930b9e140c022820700e200ac26a4719812a080458f8b468947127c1f4851b070614ec2a587df08361c641d684a31802187430d85cf0ad2300c58b85029817178c2414c038706127c20d87190762026c140818f075a0e541dc849109260d345f9802f06a60f54241813908c60a0c6018c0b09123022605c875111e045c4314c099116301e44a8c05892a21fa601c83911fa22cc48588651122020c0b980dd1625300628d83e90706127c3ef841b0e320eb430a8bff8c422fee23684828947146c1f48383093e1f7c20d871907620eb429d84fb007e18545f684a3055618845fd805f00562fa25fdc4fb0a3607142b4836f17d1128e28d83e90706127c3ef841b0e320ec429d8bff09462fec2e781f90ad12ffe014802701360ad45fec5cf0ad12fee28d83e90706127c3ef841b0e320ec429d84a30b9e15a40c78bfc8947146c1f48383093e1f7c20d8719075a14ec30a8bed09f618845f484a306de15a25f6c5f10b9618823efc49f0a360fa429d87df17da15a40c9836f09a92fa62ef828504f610bc5f44bed87d2146c1c18bed0c2a2fea38cc3690e312fee3ef86210bbe063c1f4851b070614ec13d84a30552164c019836914520ec42fc8bfb0a0607e45fec1c504692fee28d83e9070600cc1b483b1092613ec5f982770192002c057805f05be08ac1884bf9827a052a5f9c1cf02a1128e141827b050a18842ef849f031e158c1f4851b07060bfc15a802f01f203f45f4834117e22fbc2fc832b085e124c0a984a317e61ea43d98bf79092125442047b384c62294453848910fd1ea642982631155128e2c384a30f6612d4221890a8947128c25a87a897eb1ce43a382e50e4d2fce42388d50822236a5f7c34107062fba5f8c5f117df0cac1d64be98bbe0c7438c85f107591f7e1f4851b0a76187430d85cf0ad22fa45f78b2f067e1f7a5f7c3830a360fa45f6c02b01360ec418a832a97d30abc1f4853b0a3615a40c7838317d20d0419f803301360cac1d84be98a1a2fa42f44beb8402025411a4be98e1228bc57987e097cf17941268a5a97cb03ec0674be38af20b7a5e8c24d17a12f861fe841497bf024c03b4bdd8a82140a5edc043021924de091893697b3093414a4bd7849a0c2c16d4bd5887a123224ec50f09392f4e013823a97a30c245e7c1a905c12f362cb86069797059c14d4bc9816a035a37bc6f702d200340864bc789be115a5abc2ab16ad2f0639087130c1213642f446bf8d7e1af4582872117812f162a085b1068e12aa5e1c3070c0d2f0618286090c0e13842b682c6977b0c1c5de4bbf85ce1bba5dec5330c112d5e1228b569777093c0b44bb9848a0aac1384bb7833e078a5dac19f04252ece0cf8502858b04141624bb187fe116224ec32709392ebe1238b3f15152eb6168858c975719c45d4c67b05492e9e354871a974b2cfc16f4ba38076005a5d0c5150bd12e7e12382da9333045c08d89988c931a3432480c2973b00c45cdc02d08a52e6628081e2972f00a457bc02d02652af6084810705ae2bda307c6130c1e2af45424b95859a043a5c9c1d90a052e465a68aa10e0d2e3e17885fe971b15242814b8b8b3e10f43038a4f09192e26123858c970f1a643558643082a09642df4b1396260f9a5c2c50d0bd12e0e02280789703068c5454b7f807e017a5bcc14d03bd28f61ff844d147a115c38d8b7896fb1b143618629145e17a426c860296f728bc22b8b7989be180a5bbc4b1066212aa5bac6bd08b12dce54f85ea96172d341ee8b0b0e25108608b842096e32d1c1ec4b6f8de21c6a5b6c29d04e129de1938a7696d7010c0384b698c521bf25b3c19309a52d9625a85bc960311345804b638c6e19a40ad4b6183520b625afc04300f12d7631b8675044528ee2878a3a94ef29dc3834b5b954217aa5acc5150bd51136563862908992d5e2c8827296ab034c5a9c64f0c5d2d460218af0969f010c0394b4d8a2617a25a5c513156e2d2655085e89663025c03b4b1b8886122a58cc0a102652c2e315848a956f10041bf845694f306442694a77882629c634c86b894a7110c2dd4a438c6e19d41124a3b864e125a51bc19b058d135e0c884d693ab025403b4719862a0d32386c43f0b751c1e1bf8a368947176425145d78bae2c6a382c5e316151c060d48ab688bf177422f41eb8a6a07aa37fc5e514e11be61808a3a8def0944598444d8bae113237ac5dd14a51bbe2ee8a428ddb063c58c46eb88462752371c03d14ed1b6604d8a788587177416146078bb2181a354c70d0d511b3638686cc8c731c6431c465f8dc6197a31fc6e30c7d19ce37186728d471b8c35146cb8df21b62333c6f90ccd192637c86488d671b2c35946ad8d961ab234ec6cb0d391b7e37686de8db71bb437546ab8e021bfa34cc7010d551a4634886988d831b0436d46758d8219d2334c6c10cd1198636086608d171c1c34546638e0a198a2b8c6f70ae11b8637a85708c731bbc2b844e58dc21392012c639004918de31b80248c6318c4012462f8c5e009235bc305020a0b042b785d90586138c2b684e1154e1c6c38686b708b91c5e2ec8716857f177415f42c78bba0b1a160c5dd05810b162ee82c48bd3175c2f4445b8bb6116a22bc5db08ad11662ed845888bb176c22e4b23891e) (ReplayFast.packedGroup 6 0x1b962fc86e4990f15ec2c48c869953124c0c68152994f0f8c19388ea994b222c208889099470f343ef4ca18802116264fc49106552cd6014809d01462cd2360c6c10c6d32762478491084e0d3264dc1ef043d32261d2837106511b96372861d0eb11b963728c88993322ac429826111a51df6247877d0ef312cc3bc4c89891e133c3f58c890fe11b96290861705ea1b9264bc0f9019d3256247873f192712cc39e46e58eba322c24787550eae1414259890d0b9a14a4449890509121b945794c8b98fe15ec2ba845b191604ec648cc790ba9323e2488c8d86e60caa645c45b16653226259890c982f027460b4c85820200cc0c78c84990f035414b4c8583160782641c09d07e52d0e24384f109f2161c2c483d916860c4405f806f156532060c5815298ff116c34a4c7d815e31ee01e8ab298f3123c63bc02f005a134a22dc029013e026459a43818702116a63ac3790aca31ce05183f698e3026c02f4c6f84a606b416c4c6d8136028c1d84c6b8b8a172c2c64c69813e2cca580c4431601319e37d85be98cb2dcc3014c6381e2035a630c58b08c2119c51582e098bf298458d4c5d86160b8262dcab318a11ba6374854e98b31c4436d854e98af119c5164c558b523142629c4bb0b7531462f28a509883310424c466f810e0874028863b0cdd313e55384e1057d1ba635586e8989b1b4435d46d38d3a1b4a625c47d07e131262f085af0285311e294850907c6153a5b6c199057d154625882190aa116f638f871d0da21aac24c85bd028e2db261dcc3b0e3d31161238a5f04e203e406446cd8d9a1b9a621c4bb092d310636686fc987f03fc58c4c3d83ce078c0a681a5002d30ee36d8550987315f42ea4c378b520aac5484c3585ce17aa619c0fb08952ebe2f28bae8dcb1b942a74c318166308a617c1f302b530b6130814a816f02e405b858c985700ec048805f00c21f7c0388c29870615246014131812604c21dbcc210c5d0ebe1db84ed075d309e12981ad05bd3096061829f0c9b19fc3264c2381ee0322610c66302b6307e0f48070983b13bc28083b28caf1a4432b421f8c6e19d410f4c1b805a114260cc0a307f1305e1d383f8982b02741fb4c13806200b42254bd3805a2f4a608c1731649303627384f50765300e2918bb2980300c401483f697ff02b40644bfb81322cca31cc5070c712fc61ad863297df028c1fb803104752fb6122842e97d716cc2a1816709592fa629085930bfd0a661d183a90a050a4614c857f05212c7e07380a7083a034a05dc0bb007a0b440894661817616320a1c2450b19008e0a181528043008400e80230296198432686411627030c000805095a702bc0644289851209fc2c64349878e10d41a44aad807a0182519c0490219228e330864c84a3094400b406b806e01aa3efc03b012201ca38cc5890af60a5a302c5dd0dbe1a1438f86048ddb2a9c52282be8d4b06240a94639955a17a2254cad317b9129e0c58150885f16a414943d1813e1a521a1c6390df50cfe3678496867315b415f40098012146c1f4853b067215a438c83e90a76146c19c85690c2a00241c183d90686172c2e284a707a217946058311067e08bc59743d1831e0e0c28181f907a209ec217831c86870fa429d851b067215a40048343094f0a141408b228687063c30a83830c42177c28181f906860f460158369046a07141d8434387061854310834317da2fa21a1c38307a20eb41a0832a86730e0c1f4853b0b9e064c19c83d906de13541f483830a760ce41ec836f0b9e158c00483470686129c25483830a76185428d86a50622179428182cb05ae188452a84828d4b14ec30a82110356069c27f801704a21a942c6840b09051a961f4851b07062fc4310466782de057a19cc53b07aa0ce414084a38b6612ba19cc5cf0c2a002428d83830a761f7a004c3830a360fa424785870af600242e7819309aa0dbc5ff400989460fa428d853b0a9615a424883830012199c19c468186c6240a333c3b907060a0400483d50cce063c249839501362fcc37685b70d4a1a54340883d112a240c455808301d60d8c589468186ce05cc26386cb0d821a84340888f106e03ac03f86368d030f9c00c86808d4b225c45888b7106205e41b18083098e0f9c36086a48ddb124c0c78bf301360f5430a8281072a0ee43108a330dda00cc06c88a3112e22c445b817906c61a02451c575031e123c1ea86150c421624519809b0af6160418e8bef075600cc06c849317e60e541dc88a3107a23c448188ab01060d7c589c16d1625228e0c7809b0c2a1884519803306ce05cc4514a3387060cfc5fd8a2891470a0c1ca83b901b203f4340888f10c6047441b46819626020c046882c8ccf063c249839511fa22cc485817306ca20e404183e70d42199c3408bf3114e1b5e09e815c8d03124419cca3307610026140818f09f616241c1839507720f6404a820117d61854038831116d606c401d828305be0bcc0e686950c4216dc59783530012208c47e88b312162194448808902e603745924009980630340b984c70dae1a04331815d001204f419c88a289470fa428d83830a76127c25183d9163e161c2bd8bff0ad20a0404a86951802300c60684a1111a303e24488f2981b22c42448880980722542448902980323d445984a112152ffe30a85cf03261354141837508722ffc1d64b1f87d2))) (q (ReplayFast.packedGroup 6 0x15d437285ff056a0cac01881590af613ec2c48493075607940a98a7394e609ca5ffc27302a529d627d849119e2078a539c29513a303bc5ff445b94ea03dc54b81e2856b056429086e5056a274409a8891111616242ba845b04e629cc04f8af781ee04ea539c48f099e338a22dc49308b604d4442888704be097441f887f0f5f29cc0a9445b8f5e321422d8af6990b1ebc31287b109f6124c0a981e5013604ec0788cb719091ebe24784cf110a1ebc44a4c85891e133c64d87af190a22523d7c48f0b721eba64dc4111089274615a8159091e124c2b182310ace08cc115816913a2321609d8c0581e21c6258bcb17108e09744204b1784be098444e49d189262214448888b112a223c4e880ed02fe16e46028bf302a6204412b808915350ad60ac85210aea1b942ff84fb0362078c15a8a75110a2244445888301da2c5c1af817b0a963214447808f148532162b083a7112a16e43e64b17910a224424784cf112a2c5c2dc83a70f9b0c9c3e64a7581ee29d258bc48f099e22144488883112a223c2a685b90fe129ce016814f019d0ad629084fb0dca077c0ac85750b12124c1398153005200b409d8ca482b3148437284fb091e06c407e815914e6064c26784d50a96158c015835306f6334c0f181df04d20ad458b888f1106224441f8881011e039c0b7821f03d207bc4168b43807601c258bc2b502b2123c0c984d506ea0dec2ba85210dca133c66984fb0ac6077c13481e306de0d4c01586190a9629cc2ff857b0b1206c45a1829b19b22c5c236805b15662ed606a8482962f038c030803b162e23f420888ea9687161c2bd84fb0b120a0c21c8cdd05be2d0a58bc08d091222cc45f883902de326a564c8d90912236a15ac58702b2123c0c984d50aea148437284cf19a613ec2b181df04d2078c01585ff0b120a1c5da828100760b6458b41598a4213ec37285750bfe03f4278848f092632140ac82b515922a1c5f98bb50ad2025c01d8cc9874e018215ac52109f61b942ba85ff01fa0ad40ac8c8509e222046648567074e02744418061007620b410881ef0e61332629084fb0dca15d42ff80fd056a22540ac8c8509e215a40e7887f1822332215accbb056933765568463001300242424ccb891e332c3a04c11892233c258ac36506c223aa45bc13d16290ad60ac852109f61b942ba85ff01fa32140d885e7056a159c1d3809d03be2ab4640826910fa095c42980a901c61d7e3248cdc856b1b9446f81590a4213ec07e8c8509e2123c24981b10bce15a40c781cf159222ac45b816d027a330408082b504ae052c32e868d05d9056629086e509f603f464281b103ca078c0c58c8104d2159c11581590926148437284fb03ca062c24780fd190a078c11581691902159c134849103621d7c1ca832b06a60dcc6778cc119b2038c3998cf50912208460888b099eb22cc608882299df2254408883f111e2204448808900b205cc07386f28ebf12441964733810a023441041598926123c0b484f9076233ac65d8853104e23c448188b701c602141cb835d164a1d7c0ac873299db18cc318863d1627191c5894cbb8eb2123c65d4ceb891e2254408888f11160e5c3b08ce9896a1d7a07ec0fd0276027c04c81e2990b14842ba86e50bfe15ec27d8589190a33b40ef81e5031e026c11d8cef01f233a41d3862501920c3c056829b0efa33ac4814ce98a4215d437285ff09f633b40f281df031e33bc07c809b19d133ce00580c899e30eac1964cef8b1212442ba827719a60ad40808bf707560ca25fbccef17ee214a677c77d11e210444854ca5994a20fa676c147053a123c3be87590eaa1d5c282859918822d92675c8fb09e213e4247849302d207fc1ec883d07761d3a58bc061156611b458b4bb589e2123c249816905022ed2672c2691901321629086e50aea17fc6428ce499d331fc0644cc1920612244854c8589f6123c248836b069a305c0f281e30316028c6428cc1006501d601d807499cf1f7c1084ce599c6327466d4ce38efa225266dccdb09121df44854ce18a9a326a66fccdf118a05bc45b4cdf82fa05cc4564cdd85da237a64ec36d1939336e3be890299b3213c244884c99af15945b34cd58052009c15a4cd3805e00c415a4cd191fe153446047b181ee033a3d7c7af09661ec265cc0af01991df665c877c999f0c9c3a64c3b8a0a30ea65fc371193d32f6247819309aa00bc15a4c818926320263fc00b00c11b9637285b7091e31fc65e8377197e2e6c26a4ccd87920d2a665c4b50e79332624a888a998b04fc38c4cbf8bf20bd42498c7f197a0ddc37285b708a600b40a9810101ea036465f8521121a2344248832b09f2123c0d8817f198a0ed40e98893097632e41f4834b19920d8466388c0999305fc47488bb06b6331e0458a42998b2cd427d83f90ace0784030803b1077224c433811d107532f665e86e49987123c2b084ce998303cc65a4cbf8a420bd463f8b350dca2ccc65ec5f90886241265ac57b0b0e123c2488439195f0f1c1a54c7f8dca16dc17a848f0a4232bc63f845b166604ec017802d09aa17e448689050b722342657ccaf0dca16dc24785f9196a243465dc4b50ea932e625d848f0eef12d43bb4cb78af61624247849302d20c3c14a4cb5891e0dec26a802d0326061c2288cb388561c62658c6150c4932be2fc8cad912632ae47f84891209) (q (ReplayFast.packedGroup 6 0x1bfc418875f0e6e32042ea8c9d118e232c46b825f10951cde2ba857b0e7620c43af82570e6d20c62c485751062033406482b304e120c62c4857504ee231c66788d51142098c424473b89f6162424785750b9e31e406482731952077c1f28a7906f21cec653873e8dff15ec24985750dfe1d7c39b82571902054c09f85d5006200b4659844a8ebf0334064826901f6175239bc73716ae32523a2c04315651cde429873708c621f239bc0e3036202a43af46ff89f61624247849303be079437f8831150e07f453a885b055632543a28737060a239a53ac48f04ae0334567875709661d52418c09b00c200ec27884fb14ea095c06683e5031e08ec10b8283159e123c41884a10ea92b3e3d488de94eb216c15588c7992a1cec19388f090b716242ba82710e71213e64a8cc09063216c08e88308ffb21dc2448874839f13ec0e747fb8a4215d4372846f0bfd1fe61ff8b6e8d172b243248ace88b7122446743e5962e226c463826310890bb62c4858715662ed405f40fd80fe20da02bc5210aea1b940ac861d09f6162402b8c8b01fa116c13941cf83ca1a940f140578a4215d437284fb0bfe124402b81e5039e33c444541cf80ae21fc372852109f6056430e81df14ea21fc44385b70b12123c2ba85cf14f21734442827106a60de4448825d02ee223c07682a50f4e19f41f2863480af1b940ac861d0b6e123c02b81cf11060bb444a85cf1952063444282571736134c0bd82a506a60de433e888f011e18d2176c057039e220c37288870a4215d40ac861d0bfe124c0d885e702fa1a3c44282ed17ee054c41f803104be305c3d386798a9a223a176c885110e16dc12b8b9b054a19e434582ec8d1f0aac64040578dca14840ac84fb03c61a945cd82ab04ae148427d86e503c60864408857502b2185c30e857b09f2161c2c4848f036209cc4428057112217542588a7906de0dd41bc888d1116223c1d883971976034420e84390ff21ff43fd852718762bca02bc61d0b6e12442e68c8d01f6225444580c902fe02bc4368039175218f44278057111e0e543474b9b8b1215d45cd8273110a037c65dc9d110ad2e6e13485d1162b20fc0738890909f0e5c04480588d1f0ddc60c46498c9202945594673817e2aca31fcb1511e20d74481449b84c62fe2207c8df113a125446a43718ac6133a15ac0eb01c6213a0acc6e50362179c0ac82b506e218fc207849b1736334c65d88c510fa05ec045811710d6332c176868f0ce6087408c81e9107a2d0e0488b429997095c12f8a6b10a52fde24987ae8937162437281590aea103c0e782710c7e0dc45cd8cdd04621df467188de881f18fc2078371056a056429085750dca13ec2c481e503c60624352827319ba321424d463f8dca13ec290863f17ee07940c481e297ef1484372863f005a00a424885750bfe103c1958371056a13c45568c7d074e114c5fb818917ff15a466d4bf789f6077c1188bf68c7f14842ba86e502b213ec2c4849317fe18fc013809b19dd18fe29086e502b22ffc2ba85ff081e0dc415a85e70066332c29086e502b22ffc2ba8371056a13ec2c48493036207940a9825704e602bc07d8ab3006a18fc46f877d0ace2b22207c371056a056429085750dca17fc27d85890926179c015802f0062103c5ff8ccb19df07940a98ad304e518fe2f382ed0d1e18fc65d8827010a014224dc8d3119e1df42b3849a999716242ba81b1039e00f463e8271156602946778ceb0c92234c44d8263199519260718b170c920bb2677c5890aea09c446f88c7162e332a675c1cf155a31f442083ab10a612544244bff89f61624249857503c6077c63e8bfe881f00c41b88159081e2e6c66ec6e506e20ad40ac81b10bce32ec24988df10fa33740a98ce39156097439c4cdd91be1624249857504ae09c41768bf30d1e209c31f8a81810a1a3601c8050881f13ec372803106e20ad40ac8521092606c42f381df028e054c12b8b9b01d2103c3be88df118a0bb4346867b1501103e30c840f19a732ec46f440f8b1213ec16f848f1976103c43e4b9b9976234a1b8c2b502b214842ba86e509f6162424781b10962133c2b0854b0c32158c0f181df028e32a40c6827309aa0d4c1bd8c7d06e22b3e467849b891223321b8c58909f60b7c2478ac9081e21c40bd8370881f1d643a387550eba16642ee82bb057a2b4438f871d0da21aac321849b081e16ea1b8c0e9198e21c215ac48f06e22e6c56781590a4215d437282b5173613ec2c48371190a09cc35281e501362ccc43f8491191a29d444546a589261a925cdc5210aea1b9415a8371190a16240ac827309f6124c0ef8b9b02a5321607d845286e3124429085750dca0ad4646815909f61624249802b005e00c41b88c8503c6077c03081530016326e0648272990b0ddc1bd803109262b6444a8c8517e633aa642c887110a16242ba827110fe09746654371856a0dec01884910aea1b9464681590b12124c1b8827302a62b646044a75892a22521b8c4910a4215d437282b5191a13e41bb83b106f600c40ac84f10b12124c5f289d104e22fcc2b4857b0b1232c414a42b582b214842ba86e50bfe15ec2c3848f092612440d882b514ea0cac015802f00620d4c1b8837506d232140fe832d072a0eac09d888511222254440888d19de16e425089d1087210f44014c8589220ad419684910a42) (ReplayFast.packedGroup 6 0x153a6a5c5a10c85352621f8414877f1774082837f077d351e007801302152c8e1c183b2822b198408a44338a3610ca22ec5b116450efe1df845c9a8b145c36f4d43829a07926a0c1a3048e0bbc16f4b8185de2e02571c52b15c52f3e1868bce88bb0ffc1bf845c9a7f232c03042ed85da00f40f24b7996f20b7a4cbc94d138e04744cb4a418612290255fc00f157d34f608b89c09a77166c21f85be9a730d1400b4d37813a33e25b8c4f709f614045b84d3581ea035a699c19104792f2e2d98bca9a63012c01e83b29a5f19840864d2d93a22a42695c0a3047934a618f840c8b17162c168846a95cb1794170858d0cc204245724d27841e2bc410b4c9b84a62db41704c45849a2f44201810908122c340b0801696f32db452f4063807a018a52fc24716f202bc52f84a704e52de61238c4502a200b40c58c9a8aa306845bc44ad8a86083c2a884ac8933143424c4d258a460ed2691c3871551309e5b68c2695fb150c5f5816709622bf229ac70909c214d267ec1a314952efe0cf851d0a05117e08286090c0e138426f856b08bd1b2628e838d0d912dce12682de96db0034008810c954f2dcc5534aff986a2bfc5df42e584820b945b644a9891e12a25d2c5e517492af62f28abc984b03946124b3f8bca2cfa37cc5dd0df12a1e2f28a86996705cc6594c5788c2315a055c0e101551cde072873680ab021c02a4cf5872233f224dc16d093530b60bb8c2c85d70bac3934b658b322d92598c3cd16610e261c48cf4962703bc5894bf982da2fe259ac4e91669310e2828c42839f13a40e74bed85562fb21a4c36b069101ae03e806a97e706245f941fd830607f2375c3190dd51b660c786d8909f00ec4274075812201d213cc36904f1092e1858a4a8493092c1244d2184562eda29aca65057d0f0626c84dd0dd907de0348535060e2a9c38f866d0d3e07dc27183c08223063c088415981f20562032c09d00c90d3e1b583c7069d05660ac8a7a8157107405580d29a3f00c4015823a9a3b03843194d1b8a7608ea105c1ab0416011a68cc097079a2d3a68bc54907b1345628e85689a270324067800b0066053c02f4d11813633e2687c09516d5343604e83a7155909a60c882689a17012c02485028493092400b43f3879a025c1f94d098a760e0c28d85029a0f041c00b4b898bca2e22682c1fb1a0702545a34d0186fa0e62555caab0aa508561b5834a841b085427b820c99ff11ac2018486922b0c1c034891499df33bc1d64cfd801e004c204810b08d533ee2bc829499f300f402f4cf78a0e30d267ac05b034a0132677c52300be0eba330c0bd0cc133ae01b8cea996707cc6594ceb80fa014a0e4c1c90a05338e07d8377006533761b6803299b703dc58c4cd3872a0cb2664c09d1991332e1e6809700e532ce250815e994f17242e180b699170db407f842708950a9613082a483cf03fc22941dd83ba13bc0f34c3b86f6114a60bc41b01a5195e069865706752fde005805e97d3118c238436f86de0d3223ac46308e92f261d58060889f04042e9837b089d2ed618a836906512ea61b9844a973700e4029428f816e035a145c28b051e163258bc03b01220182589c0ad01ad2b3e142827b0b192a3e05785e6950f164412389d891cf239c0644a7b8166032253ac63b162529be013802b08a529b605b86fe94d3032c473ca8f016523961bc8a7a91af064c26a48cb807e010428148c78856214a42dc37701ea10ac225437586ea0caa429c0f51791213e048805e8ff7026401943c5878a0f3c28147b386ee0fe2102c2f517d107ee0fd82050a051cde0548261018501560dc80548dff03d421580d68cff18dc33f829e8dcb19a40ae468b886202e406b464987a62cda2f3c0fb0191103e0158a68857b121c1c6846a84d70f545a74269814629b20acc26b192d04ae2c9815280af1484249848f0b1213ec2bd86e50dfe002c02b82bd025602b4176826902b2078c418829682b31bfc005805709220cb40ac861d00c202743a68ca70ead0bb60ef8a6f03c904ae29086e50dfe002c02b82bd02b215d42c4812b0ba209ca15ec4fb0926073c03080290136054c0ef412b8a421b940ac812b0dfe015c00585210aea1b940ac861d0af613ec2478061005600a404d84d30e6e077a095cb57039d015e37f80570a4215d437281590c2e18742ff85e708da0af4176840f0b9e174434784fb0b1215d40f28277074e213c0958cd90f662b22207c0b5001613ec2c48575036209cc0e783ab00ba0e9c3fd81df081e17343458cd8881f0f942c4857504e606c42078ceb192a19244694831950e07f414a47fb8b1215d41398cc485db002c17647f99042122441142bd8a4215d437285ff08da1bfc02b81590c2e187427d84f90b12124405782bd0ff217446468be501f609c40a787fb074e0ddc0f18c6d00651fee2c4857517ca09c40a780fb09f20ec402e8033088a120a3fcc57b0aea17543afc2ab192d1cee472848911c50af62c4848f0aea173c2e68c79019e09c40a784d306f2162427d82df091e2b243ab875d0eaa1d1c3a987fd0bb214a42ce8603057a1fe237fc5210aea1b940ac861d0af61bfc3fd873b019231e43af473b8a421b940ac86ff16ae1cec0e747fb89f6079439dc05b15651bfe248832d0dfd1cde34785d48dff015c29085750dca056430b861d0bfe15ec2f387fb0e76)))) (q (q (ReplayFast.packedGroup 6 0x542117c22f006510b62478491085a0d326d6c8a7091222926d5c57b0b12123c249829503fa1c62443cac9110d369e13088a69b430c2417b4d7f8b9e133a421c843082222ea6b8c1871595358e2478d4d805600a42694d3b89220dd2690c57b0b1208040ff829299a3124c0e68c6783120542632ccd1121919e644a867911050a36146821297c722a424a88ee96f7222c40e8873010a038c6bf4745816a1d12580ca6f15c70ddc1fb4aa786f21352550c3ff08b22a842f64a779ac60b6a52dc2fd148128de2cb844308ba319a4f4c4430b7d23961278a5a8eef132c26680328e2314c46cb46e9899215fa369c58f18a91a8e0fd8b468cff0c145e18a45146d17ae29085fe8b27148417981a317c617fa251c36b069905960b284a289b7086c57143a1813a23921cdc3a109b60e6a26ac48f09a9164628385ea8adf06340a8425384a606b4170453591962a52287c94b138a04744ca44c18b3a3192176c2ef05d912fe2f18d4c892f152c31243c187822a9c29a85ea887f35c4209c9e90826095c21f85930eb510fe21f850d170a1c4438787130da21aac31584970e1a34ec2608da6893312ec3bb441388261d442c8847b0ea5125e19284bf092d104e4f4859304ae1d6c2868b8516921c3c22183ff0d32104c192841514ee2e14580844d0e12038c3628adf16362ec404680a90186192c35183e709761262162c105058a15bc22c42ed85da35021eec50f07ba28ea097c51d1a4104b6096812f0cfd17062cc86e885db0bb45c044ab8a020eb224cc443170a1c3c389862b0d561c44368850d092e12642e0832502ee369a22ecadf16f507de29b845d0956055c0fb45918b221b4a0fbc33103ed1e7e5f5879e8da7164c31043dd8da60f725f0c43d17c127e6502894d03de27e2161c30505850ce6304860709c20ce2506c47f0fa527a62c887588dbf2d6c59546c18d521b1220bc3fd082d1ae650689e8882f10f4209439f86fe0ffc28783270bb236843838a770d761ae4368869b0dbe1a6451d839f073214bc20b817906ca022407386c0955f14141938aaf1699353e2cf8a3c94bb14a4304466f87c217a43858a5c897b12f43374aaf955e353a6c0cd810bd11be656f8a650df136a629e8432958b0ec423b42ed85ae2af4176814d1589369e246848b01d2023433f41098a3604226d2c42b04711b0636084c69b470f8c5314da18e0e313424e4d9f86da0d326cec5a70ba9366e2d485d49b330f84283848b0e1617a26cbc5970c0522de0b688b69b2b074c6884d1b812a340c68d807682230dcc04a81108137026c11e4d9387060fa41d64d9188822c2a5c6c1a91719363e6798c708d9f12643678b849aff1bcc540445f860a117a128c58904a104262f281089adf177c6bf4a7f8bc629fa64dc1ad1935310e2f18c428867178c2194bb38bbe2eca307c5e50c1d34061bf839c8b5716ac6b746e98dd22e121eec32707b91ba625a8d8e87bb0f7468044b98a4e12e43744d8f96d2294a374c6e914a50d0e1a18c5295c714245714d4587c2154a69cc3e30a12154a5d3c5311a891eb62f1848f0a8629fa3cdc3e30f5912be2ef84ae8d6f1104245445f8d6e291422f41d18a661e6a0e0c1c103a2140a3cdc5310f351ab619386ac96f32e9c6a44b7788de2de2553c3c1154d12be2a48bb2877b34e425743418a0e17a2190c3410641069e1be854f16ee0ef20b1c1a702c535161be8d44975f164c1788bae956314a45584b6f8bb62dbc3014d6d87fa35b26c6c181052d15062d985409b170e1c236846a9af7147c6bd46ed860614cc0cd86ec9b13100c5f34d879a16042a321c6430d72115a538c41514e2115a6c2c4f703c5360e28e81e080d30c04034894e9b032a845d84ce78a0a1b7a57fc30115fd09462ba818104e1093e127825098b7015c29085e3033e310c29e822b03be078c09f8ce6961f1474187819f04562c3c23e87df03c52f5e2d6858c95b7093456d8bd70b5e316a6bfc5930285280e11b8a02928b26f44c7811d12892bb657685fe87eb0fd438346bf820a1afc22c4d7d8d7a1c1a6bdc46d0bfd35e629d83e90ad115c62ec85709aa32b746a8846a989f178c29e8a7e8ae315c43218b050e3a313a084c53d15c1041e0848107156535de2f0854714fd2d265a48b2a9ac7358c17042d385a6140a6a8c409081635442814d758a360fa45914d7392a2266c08e89cc99fb0bcc67e4d7184e2056413b41159a1604525bcc2050b260bc412385ff09de2de262fc3e118be2caa6b7c53f095535b62cd83430e192ece290805717651ad61ee86b50e0d2986530870694ef0ffc53b4d6b853a34ea6a4c3fd1a912efe0d4853d0456178c1848bd1041e0424083816115662b145df4d69870e0eca6b3c5b5167d35965508b849ac7068c17e45418a8212aa6a5c3fd1a9512b64e88c3682c7058c2564d61830209d26afc5a90b220aac2ea42dd85c20b7412382fc958706a42c5c2e105ba094c12a8ac30b1530e62bb8c3898b7041c2338c5a8aff169425545798af215fc2ea4d5d84ca0be26adc10308b107d608c845709c607d26acc30b170131760d1824d18b9355e0d1824a9aab0c641ba4d53816603326a8c1ab034e005a6a7c3df1a012ee62c88bb88dc3030420a46ad88261ab43704d4d88061632621c549071a140a386c59b0e191b3629584bb0a0a0c9c1ef8c430d9a) (q (ReplayFast.packedGroup 6 0x3042c484930aea00dc40e8bf31b2a228446a827704c6159c64a403781a6028c01b80851bcd00de06980db003e18ec09c8051006e064e68c883482bf08045b5413981a606c40ad40db8272007c43980a901a6191c06180e701b623b442d88608273007c31d8873027220740c9815f1175064e04381850d19057e0af888b04ae320406980a1027213ec274818f02b6015c2b3823b17a22c9a0afc87302722074069801f0c762a040d881851176056e0c780a30ace08f209cc13901a6027434a4139911621cc09c8119106904e665180d3803e196c06988af02ba057c45d816f026a222c071813903d207bc41a8b43032604d406988af02be22ec0b7815b103a06145bd419382be22ec06988af003e196c0ae816f026a222c07188eb027207bc41a81e916d600ac013848911da1744229413991d604e40ad8b5c830b124c0d881b9094e22820afcddf02be20d409088e11bca0a0c430415f803e196c06988af02ba191c0af88a107a2222c071818500762acc0528dd711aa098c061418581a622bc00f865b02ba057c450816d02b60f4444580e309f213a41d881850362015c5bd847511dd0616450816d012a063c11a81e916c5057e0c7801f0c76124c640815117e6095c0d8881d14ea1a3406d88730e8a21820aec8eb0926023c0418089117620d440e8dd717e631c446a88a10362126a069c15b11d6061456580d3011e020c45d81ff1069056e1a9815a81a7034c143886101b60614565828111c213c427d86350ca637546f48213023e04c444540d3830a2b2c14088e1050e218406986550cea057445d81ff1ba105760c28acb03d2123c249817502fa2284478868f02a2133c0d8854b0441034e14088e1050e21840c28acb09e213ec6ea88bb0426047c092817d111621cc478809304d623a45418b1f11d9007e27884fb0ca2007c0c2828705023754565886102ba238445d821301b6029c08f812501a6222c439841b0126346413588eb11d2023c58f863111da05f422788f082bb123c248835302b605740af88f106b632bc474415f8326174c553415d86a615ec2c48581091e15d44768359196a35c20adc48f11d60d8c31f88ed0ba6235a09cc48f0a9615346bf88f0803f22bc09c828311c21994247815b003e038c073888b11da322c37f88e90016057447885d306f6235a0aeccb3094220d40af8093183d056e14188e10cca124c19986670cc623c43528c0502b604f44508c81031605441328b8111aa057441a808100fa1bca0aec48f09221d1443982bb0f76128447483d5086a0d420adcc2f02ba056c41a84a103d201dc1ea88e88cc70ccc14188e101e619940c98b67114204f4617815b106a07a40f68071117600ec019881d06a6198c3184b678326124c3478033154e0d4c47586310112023c379c81d17e622ea333c16f02e622ec37988f0866703cc247802b066605b40b78173114222ec4788daf16cd0cce03d802b05062384332848f0c621a9447888d70d1e174c45088ed027a0d8c61788eb012e20d209cc8af0cca19442bd85890b02123c2ba88610536036c05380d30836379445d816f1bd204e4015807b1bc60c74318883511d207bc19986668273378409c8835023a222a6f4c0db014e034c20d857b0b1216042478575005e040418e88ed163e23a26f1c57b0b1216042478575005601ec04b831d1bc618c26f0c1391116022c08b863110e63464475826b1bc137966f28835012a08045b58873022e379e34a888a9bcb04746efc3d1111537560c7828115960a1c0ff88e110c237460948834980b05cc31846f3891e173c1b8415782ae2a5c14e8c048cc7022413488ea81df03bc07480ed111631a447640ef853a055c38c8dd50cc605c40568ab3006a03bc3798b63914204f45b146f389262fcc40e86f31ba103be0ab85890af60a74149866301de01ec6ef81391115375624783531baa23c431f835b0146159c53e88e88cc70a7433b86629bc723ac6f0c35711d1377e03f8085106a2074100803b00f601c26e3c4b511e11a961a98dc706b610b621688e88cef16242ba8cd104e61a92331c84901ca05c4450813d04c2056c3318677053d3776072829e97fb16dc5fe4ddb83a608da638c03b18e1376614e815701a21c626ebc03b152937560c8856309a5374e6728c811092095c07180c29ba3319c0d880509ae30c744744d3391a622ac12e88de851b13c427d828d1ae120ce03f808b106520a66e88117023220a2444c5631a651cee39d88889ba3215c091882c9b9f124c2488043015e005a699cd631a65373625986ce9b97372c4794dc99b922232340c68106ce0d9447e46818d02242a644c4911911372e48184a11161372644084a11129371e1b0836711d937162478491069a11e41a54841892a229c20888409017207441184111015370e2fc82fc9b6313a427d84f1006608cc68a8db103bd37060c78d2a84cf099c64b4843908622fa66bc48f06f2335a633c49318cd03c609d869501e236aa5fec48f06e12da627884e917f92d965b48b649b7f204444181b910fd36f60a8826503c521f60f7888090ab2154415811d10d921c60c3816890df21bc43881b9101d21ae44a886b022e21f26ddc37b09a936e6015802909a936de0bb817b113136d62bd85750ac217526d9c17b011608926d8c4fb09d2078c0a7809d006536be24981891622) (ReplayFast.packedGroup 6 0x224409c80950af6161c247818f151a0da44468dc9087210743ec432981de04e40888895111e0d9443f8179065218dc3348881112a05e451a8dc90dad0ca6647889101c232ea088c895111e0d9441f8329102202241a6835101ca039c442811111210d46077887f0272220409e889502f21244318863b06a221b46698b9a86a304e4440809500860eda1a6c32901de13c427d84e90cf215a46df81e10e550cce09c857b0b120a6a194cb170756224a135c885112a15ec2ba843b0b72175413540ef912a03bc442817f197e223c1b2857b092612442ba8c8f1122175407685b904d62fcc633881103620cb40448395164909ae27884e90cf215a43f840ef912a32fc447849303163204672815104ae099441f8c8f1122039c44980ef07562c5a077c1b106ca13ec274881103c6022453a8c0501de220211dc26d1951019e0018067026a123c1dc8279111a0eec1994067800609ac0338a351119019e0018cbf0922000c1ba806709e213e4274848f047603dc51a83d911f61d9c2598769152e15a211dc23b146a212c47d8491069a2b64194434d903e0d241b284f909e2019c1ec8083091e0e546758c8f0ece18f447a84b701ce18ca1a4ca3511e509ae03380030af613c427c84e9091e15d4198826b066634ec65f83d91206323c3b384b3096a1da43b585d507a215a219bc491065a23fc1ca83ab19d62082141c48f05050cce65f888e8507159453c426b8662019c27884f907b60f6409a8003191e0cc4248828306ea09aa141c891066215ec2c38857087210743b2426b891e1d9c2bd8575112a372425a876b050e175211dc09915ae327a0abcad9193d052e51a83d8826717e4239401f89220cb4001c0031092055c44580f7029623bc231887302660264049801f106a048c4304157800621244e8815710c108860f082fc843b0e9c23b419386ee32120abc0031092045c08e88731b9e20d20a5c19302ae052c0ffc6170eb1064e0ab848f0b6e064c26786190295064e47881570b6e052c30c877c830b02b4559415782ae23ba0aec48f19d1055e0ab85b70006212427c84e902ba321423885e700560ddc02b846f0016017c1d8415d91da110c0abc8ef02ae1d6430e847082af18943ae848f0eaa1d5c2978af30a0a12cc38f88f10db6358c63c85cd0a9e04ec47684891115052e23888ee8263095c53540db874e0192069ccf300bd02a624784910945007e07b80ad02622cea001c01f0005014623180218bf211c200fc01f119203040bd8177117619dc4504003800623ac00f88c901ca008443080a70152207406980c300a2023c6d588ba81a7007c464849304ae098412f88a111aa075c0aa40a980422184053800311d6007c46480e501120144061825704c233144504051814e23ac00f88c901ca123c24886450c96193c31a835306ae23a460b834c8043000c475801f119203940608589091e15d401080d30cfa192c0ab86310cb60144450827504c21cdc0618873014a001c0a58c7b103a06e445d873d05422ff46e34051800623ac0ab8021003e232407280db106a18c431d80d30c96030427884fb09d2124c24886771176057412b80c3014a0004054801710e600f440e8051036215bc0c088f10ad222bc108854d03de1cd20aec01f018219dc45d88c901ca124c09f8ca902aa22bc47881b119c1036e00188eb02ae034c3258021003e2324072849302ba22ec0c288a10e8a21cc05480c304ae097c09f8ca902aa235445788f10362075c602881d0c76036a0c2c0d30c96007c46487370e8a21ca0aec01f1192030433b88a10e6e21cc6908d0e82af007c464807b011e020c044808d117620d440e888b02ae00ec45781ff00e1034e00188eb0cbe034c047808302ba22ec41a88af0273060c077c1ff1595034e00188eb0042007c46480e50c6900861a9836306ae10b44764003800621cc054801f1192034c12b802081a7007c00188730152232406980218042309206dc039010e0142069c00310e6007c464802101ca03042bd85870b1216042478493092215d4130825f1142235433b8153195205540eb88bb006223c40d8881d010e1a3431e863317e21a944748ccd168100de0de87248007000c09a888a8007000c03f81928007007c46480210926000c12b826104be228446a8155027e075c0d888af103a00dc0288035156602d46ec8860806f18f4320867501b50086247816b02fe05ec47888bb0aca0de42694003803e2324072803711c2123c249849101a618f433881851142000c0fe88af01de07a46878835023a2184463834911da23a41ac88b70ace06c411b4003803e228446480e5117604e40018d371039000e0dc805114ea000c0108630827313ec274813903c1061600f80c1092619dc45d818502aa04fc0d88b35115e08740f481ef16d620d20c2c01f018223240728589092615d4139829f184a19f40528001014e18d437188610d4a20744788051036215ba069c01f01a6232206dc01f1192030433b88bb02f603942478493092232a40aa813f02a623c40d888af00622fc410e88e903de0d2c1e4883481a719ec6ee40378242064a00fc8ef006e22ec110888b0116038c06d80d3003e191c31d84fb09d2343440e818500a229d400082571ba622840f082631b86235211ac3b9066d088606980a10d2904e668688ee806f034c66b88f101b6))) (q (ReplayFast.packedGroup 6 0x175a250c5d9174d126e29d83e90a360e1c2f1846d1aea0eb41918001029730ac0a544758c521a0c1208c3509ba0afa22dc2f11481041e0838adc889f163c2ff44358232248a216c327143d107e4a9811d133910763838c4d147507ee0d68d0683b307ec68d413d838e07641eb4089827a02221ebc3d707a6140a13ac41304e9024e0498694879303cc3458288877727541eb8d0285d70bac39c43b780fa18ba148c29117760a521bac2690aca13421b4c5c50b96198202ac0fb00a90d961558413049a30dc5f68b81162635821b1c107097d069e29586db0d3e0f7c0d341ef83e207bc4fd41ed929225040f6895086b716143498ae086a7104c1778270809b06ac037804c86930b3405a829a867706a410741dd8a4205060ee81e30282054a0fec29503fa0a5a19bc50715fd0cd6090812912fd0cce13089b8865316bc1858b208627104c62442c5960a1c8c52e42bb8a6e1ba2143c51316b61c1a141c5ed0e1209ae5328a2f060a0ce211aca3f149e1c4210acbd1049a28e40b385b3161908062b58ae8831f0f8c62c40fd81fa0ed20b4cafb09c60b120afc9a5126e26120abc5070cdd04be29181e081fb0e0c1fb40c381d2259205fc335083d02a62da8413048a12fa022c0450a05022661688a30e6d020e2a6836516b901ee3ca8059860a1e1202acbe5082629ea00fc5df0bca0be200eca9f1709006e02b8476800f04d4001807b0036001c4478083011e20b4441815f0665001e003801b00063434449401b800e000c436801b003220a200dc01b0006001c0058cc91125006e00180070b0e1624249888f0106023c4168883007600644278bf3017e06c400e800310fe04e4440813d003601ec12b805917f1007664b8daa8033124c2488ba2800f007c02a8007010e000c441807b15ee021c00083231085001e6d5801f00fa000c03d800702721a5441640079b5602240028055007202a40018019003a006c03d800101861a5444888811b922234189841d0676195c34b80070dc9030e6d5800300f61a5442b40398af6161c01c84388113007c0438089000601ec44788bd0d2a36aa02ac01f00aa0224001888f010e31a445e405580f62ccc02a408d879a300202ac377003e021c03e800300f620b444183cd0ace0fda01cc36b1969007e00181351021000e042807f003e1ccc4048003101a346408b880e8007021400f807f10121d1400f8085000601fc4048139102a1ccc002882700aa207c25084fb0b12123c407808d10320b7c3dd82bb0071023600f808500061ccc00288270002334424a88128073206c1008b30803f000c046807b007203f46eb803b0272236445880c3025e21d400f811b11c504be2498bf3114a31f4426849b03623442061c08d0072124c0018bf3114a03f409c88b1027a00ec00d807b00b3308432c40398926000c5f9807f0002001401c883d092a20ba012c3c7004901561e48024807300ec00183cd15e1009624784910429007e1008070800b0de4141400381160234419818f117a00ec66488c08003000c647800309220dd4247849302ae00040b58025121600140be8173117e22cc5f9801f02d10096001826b092233c4000833702e6000c1358c8900aa009424488b0804b000419b817902ae05ac0be8039050e009201cc4fb09d2124c44c8dbd19010096247849302d20a0402a801f113e047c42c401f89260544668868f025e1df2002c90b02f2229a000c329000a208c02a800304d6322447e808d0d02007c1ca8c9f000221dc08b8b9b10ca18f431989d105690006001826b19121a0400283291046007c1ca805511fa0234249802f00622b4c15a8cd90c6218ec323805300b200040d880c302a2095c45381bd1b862b22002c00304d6322402a835300aa000c1358c890d020cdc07584910c62009431d8691065a000c1358c890692015424488f301d615ec2c383950756208401c805319d6118c00288370e8a10f421c823509010d5e318863b17350d4e03d80fd0e6600ec5e4433780aa000c1358c8919810ca60018c1104d5055e001826b02ae01546448491065a0eac3fc415780aa055c001826b19121a04660832919b20cdc4678353146a23d21a9c17f00aa02140018bf10c7a18c432384930922327c1968031072a014c59280010362030c0a88da6866f0154001826b19123304042857b0aea17540ab8587091e122446685b902fe00e41a488f317e218f421e8337193e20dc0188745022210e46e58802869328d4001403980aa000c1358c89010a1ff41a4803909222fc431e8cd300a50ca602a808502ae000c1358c890922327c1968a35005e0e5456987fd0072014c31e832917e2303c47a4329865205fc22d426b800632fc135434d891e0d3426a435182fa05d40bd88ab19ca234a1a6cdb509a50ca60bf8179119a3394452426b995601520b6c16d1159063e0458085102d055e075813181d2233a07ec08d01f904462bd8589091e124c0b48209052903be2b3862680cf17e431340558006055c0338003092220b41ba8cbf112a03bc43f8179111e0d940888c8f1122063c441826b011e015432e8d1d10ae02b4559803b1b7e0a1c440813117f101566e7886d0c7a224c2488cf1065a20441ca803900a9063e088888f092612441948089102200ec00b80ad1b5604442488493111e0ca404488110076005c0568857191e) (q (ReplayFast.packedGroup 6 0x17342a58a7d0b56216c2e885c300460a420a5c3830f2a323c0a543b78a96185c3254023833e008c0ef4385849209ca020c2390c2a073c2078041166603ec5698b13162e057a131c6a504c6097c4ee4041881e304c2e681cf16662ab458b80410b561974137c61502bd01060e7840f00c2010458b8aad1666174437f85e10c2a1844137838501ea057a137c27304de16240e44385839e103c0308041162e152c3d9800f1b3e18441ec86150b9a00345568b331826174437f85e102a60edc33a41cf8dfe08e460985d10c2e0e14274858909f2323c3b581cf04e603ec2cc83b101f62b4c3dd4385847217442e68c13081e18542f0854b070a1ecc53e8ae310b616ac6148290870b08e430b85c9081e184430686150bc22ccc1c2847708e2148c53f8463168e29b40af4385881e152c3c285230dae0dce3918373070a0caa3c2c2390c2e152c3cb877988fa192a37fc7790dfe323c2bd8615081e08e42e887c50f0a34b45f247c58c2a15ec2c4885b05291e160eb805709f216243c2803d17d21da237fc77900ae323c27c84e90dfe216c46383b10f7711dc56e87968f6b2db408782ef02a51e8e068897c8ef308e42e480d70dff185411c86170b8617443bc46d78dfe0eba305c1d5142105e630586d713ba05e450046538ca6274a06bc0f501ad19d658b867502bd1e863ad8dcd0ea900c60188c1a8f03098439c474b8f021d2c17387408f3f262c4e68125135507be0f781ec8f3b32741a4479b870634923ccc6150ef11e5e3a987510eb62d2c3a6479580b60174677478584ea1e123c8c0e915351e1e063878594ee0be2011cb5700462c72217c189004604fc2174779986e076c17c476b89d213ec0f140d78bc2035c2d780b68ed333bc030476589da2e623a2c4e71b091cd62f086611b0d1cce0e38b928e47148c1d945058a0a310462946a593be27f4130896083b70c2c5ec41c983b60722199c957066626ea1dbc48f07ca1c8c45288d9119a0edc481465582a6008c352407384fa163427d8654808b192402280728e571cac08d8117131d1cae4d7811f12e11c8e1f0879a8e0f3004695460b8dae182a37fc37701f91bd600088c5092a2262379c9cf0a9a272234ec3e107c61f2232ac213159505de34e817702fe27ba0afc65502bd12ae27784aa852316bc14846e989761de2372c12513451b8e4bf854d1319194e4e0854d13b5057e0af8653124a04a44b746d782fa05d40bd817113cd182e0b8860a8d4b124c2c64171827e05c2305c17702fe278a1dbc25d192501ae1db860b00d51a764f281791415060e0c180328187039c061469792f6047c4da46958b9a189a32ac6530caa048408f89168123024401940fd81fa0fe2348c4eb09fa0eca19fc33f0bd9011e0d5804704211a3608e89788d031744313467b892616240a882748ceb329c06b466f813a0fe2334c51b1b25114607a84508ccf178427984eb0bbe188431185cd0ad119962f08c0a8cc71854310465f89d213e41d8417382ea27920b8c17102e605f40b789f682e705c44f88173140105c60b8817f02f627d232ec0f519b90a960bb82a48cb709346b3465987fe28da32bc3ff068d19564bb89a5023a24aa329c653024e046c09289188ca7057c08c8117123d19463a381050ea5193e3a68751156e1d4a254c4a916dd192e3a787570ea2055c3ad462d95822aa21adc58906b5182631683ff089a17b438d87090c122b7c5e3462d860a0c1c51e8d4f0bda16743848adf0c5a2cac081873117a21eec3da8a390f6d039e07380eb01da25621a4c4f909e20f62024c0430092084a107c0b718c503ce5208bd1049a06a418785af0a8e0a4c14d820f042e0d240798095073e2d3a323c413171d1916493899f023a25c2321c43d14c62ac2320c43d1b462ac2068c0d115ea045c08e8930884b109414a463d8e3e297231bca6314b918ce2b782708c5f2fb40c085248b4b104c1788aec8a6310fc209802d031629ec1394525848a0aac13a44e1815e043226cca6116350e6634e8398842b150c0d4830902ce2f4410a8d270086085a055c0ab06b22d4a23ac2e708e912a626f8642873f11fc06b434796ea05920e8cd7d02c9020e0be8082835b03ec5d441658e42181c39086090c02115424281650e422b4452e8bc103a21fa42cf8a390fb505963908ad114ba2f040e887e9179a1fc42d285250a6214cc270859f0ada123c34387a10f3a1e642ef858f068e059437a8633035a3144203839f0952147c3cb41d18c6e1364317872103a118de317872115a21fb20e8c6070c12167c0e844d98c5e1c845e6871309b118be3908bcd15a218743f5861d0c1214cc303859f0e2e1e443ee8a390fa51366303859f15a21c5c30484d90a6617a431741d18a6613243cf8b0316520742317c62f100d18ce3c387c514721f1a0d6c1ad035e17943f8879d0b1e2cf4528462f900a1e8c51c88008bff0de41fc45d78b8601522e9c03d021516f616682f88b7317845eb459986ee2c1a271c41309c516164208000896f13fc25b456b882200020fdc04903f50e3e2f28b8c80b30c1c02c434d86f20d321a9c24706a501361c7804c842b0c2410a4321880a0c822a7c413171109c6209827084ef104c13b4273882609ca0fac11b03e9144e20985bc89c7091453944dd8826297a25cc5990971134e2cf8420896f13bc5b844a38826) (ReplayFast.packedGroup 6 0x20e0478082815b178c6a8404d8b620ef2021c945066a246c08f8932803f174400f80430cce169c02a84470f2a3192021c54b008611142d3801f088e30fc33783f9012e013431185e102f2274441d8a7a809b2a3c2ef8055167602b42d54043803e152c2228043013a305427e82d08087007c22284ea803f108c0218bfb003e169c223854b0f2a05e4333804d0196319411e40cb8a96188c23f87df04dd013600f86670a9605e4211804317f6169c02680cb047a0edc02b8062847b1634330868c819711e43ef842b0846296405dc69d0195013630b801f0cce152c0bc842b084e108c02185a7090a013405d87790f3a2762026c617009a1bfc5fd8b17019501365fd86670a9605e41db858d049a12143bc82630f45010e021804d039711ec03dc54b0c45010e2238795003e072c09a858f009a11e4201807b0b4e10ac2f1869d047a010c63286610f0a042a11ec41f0ca5072e2c7804d0806178c2358add07260e4447241138f0a043a026c54b02260b4403d82990c2e111c3ca8113003e04d42fb81cb0cce152c0bc85a70876108c215804d18ca1e12026c37307a60e8c11e8673071e01340a543a385fe18da1b9cb410592057a14cc1cb05f6111c3ca81cb003e0bdc2d3842318ca35ba0e5c54b0226072c17982d08397044c2a582d1022601ec215810f026a185c21d80d107a612bc3b341158b3a0fd2089c07b08761ad203dc01f0a9601ec6b4847b022501ee09a801f0a9601ec591847f0227147c311407b80f6007c348844505320edc2d3854b02f234bc00f81130a96188c2228299079e01e45e7830d0d261c8a089c3af06e60bea03dc6170909016603d805906021f0a00fc54b02f2169c222801f013a305423c811502260b4208ac54b088a007c60a81150b1213ec27881cb04ea075c0c0884f04220b441788617062218ba0e5c115003e072c17e81d711a221443c088a88397045400f81350ef210ac2d541158a96111400f866f075230541d1809d0396188c2f085450229072e2a58445003e305433783a9074602742ef83cb022b232c0e5401f888a152c00f8115078613a42c48c8f038a09d407e83f1005211e43da867a8787045400f854b088a109417883c3021e11e41f84425822a152c00f862308f62a1c08743c38bee0bc46a3810f070e191208ac54b02f2169c222811509d216042c48587191e03f404b842b1681045608a801e85a311fc3114115826a152c02e86230a9611fc3c3826e80bb169c2118d6e803f152c22387950b4e111400f83c3022a0fe41f88029012e11e45e2810f059a0b442788aa50e621bdc02e42d188f2043c2a582d102f2276208ac7970786152c0bc85a7022a0be42de878505a2109208ac3c3003e152c0bc85a70bee1a8c23c8383022a0ed2351c3c30c2e17dc2a581790b4e1e5c2228423090a1e142348cf50c8b0cac1da43c58e8e0b1618282c505810f0e00f81350a960f0c31182fd05f20f1423f83f0878b068c2a587970a460f3c1e28786879f152c311826f885609ba1e1c01f0a9617dc1e18b390f0e025c1e787b30f2e2d1c1c786a305ed0f0e30b85f70b4e1e6c2a583f1003e04d40bc842308560f0c1e58b410c8a140c16782f7033e1e8a3cdc6170bee04d42a581790f2e1e6c1c1801f08560f2c4ec8503059e0bdc61487a38622057a3cdc42314b2121227ec0fb17ca0bd406944eb81f60324009832b038a175c27584fd07691e5e64781c48f2b173461d46b58e9a1d4c35a874e8f0f025c57145c9848a0bda0bcc5f30b92189a0b8c17102f11e162f28bac8dd7244c4a18261127d04561e58114822734dc02b8112822b323c3758bad0229044e2ef8661007a33e417981128397072c02f47238e4630740f847798fbe2d0c58b884f070612ba113c229044e00ca3b3c75d0e8e18dc18187308c6f1d7431b86ff87c61d32379c0af02251a9663f8c2289af0dec26b43df87be1d3a12ec25d0d491b8e65486d787ca1ce2351cc29191e1e6a34ac46317291a3601e82d1021519d618c840c8cbb016c0a581cb8a46072c28142638706345a12ec26312be09744ae46458aea16242c38b408b5720a442a41ed90fa20b2065c1ed0196046434640cb925a045c49040b1819602c43c3444d87a61a8a21ac645086a046408b891a886b24cc091897e83df264469e89b083db261c49c8123134d03463d180d1086a2bd202ec1ef03da017450341f185ba0bea035c1f100d5108625b82e08523032c534800b00be0712011c2910a961974340802310a6183423e81db021d04a64c58129127908f611e89c9130e04944d3423d8dc6035c2a686f3024a26b206bc9bd024a267a011c615052204d401183cd10b6057a011c29104721724011840f0a96304c11e865d0d2a11f423881350c2a10ec632865301ae1d6c283815f07aa16ac3a987510eaa0ffc2268d810b421abc21046738a9608dc0d6872a8cbb185c11c464b8706147c1d943b7991e073a14cc3af001e0caa148c3b7047107ce293852b0ecd073e27484f90759071627484f9076906b6393821b0e6101760f989f28083091413940238472073c020805d0bc2152c30b8c13004606b467185d709f21e543bc84708047073c0208c130dfe0edc30a8022829716242c38672804715142f0805d0c2e1744291854b08fa11c40a5885b079a008c2f081c515460a6465b82168047))))) (q (q (q (ReplayFast.packedGroup 6 0x6e6227862482fb148428f87830f960c9c1f18d39093a06e41cd406b80ca018c312844f0a3e10f40be859f00d61c84315848b0dfe1d5a0bec7f30fa20f8c19384170d82122a035cae90c0e0c143de40658906018c30e8aed0aee0af4081841300d61764032859f045e10f40be8738845f126c243417d8e8e1d3412080af87fa1ab2035c7c30fc21eac3fa85dd04820ff42cd86f11ada1abc25884b514ce1fbc1988541090d019630e87b70fba1e941828597048208bc33f878318b61e2a031c623090602bc0328a2d05d2178c50b89c7091203ac2348487142a080c1dc83e9078e0f342b3856105ae018c509894d140a2864507890f06b205f403542e980ca120c0578621044a104c62b8c54844b0bac3ad4065815e152c1598a17138e188407584890b6e28542b38561140a28640458367044a121c502817d0a960fa41e68065121e2d740dc89f9030227aa159c7470e4e0ba43ad42b185660ac417242f7942e271c2448a1485cb0fbc1f68032815f120c05786c9090d02be0d8854b015e285c4e3862101d612242db8a150ace15845028a1901160d9c112c17d044a19c436584c7093e0d3c5f88a12815f188428e84830bc6121c1c6853b0e0a342c3ad8cf51b0e02bc1b4838505ab1ce4173874685a315e42d48d5f16390b3e2f18ae6850f053421f42038aae080a141c51b0a0206bc25583b507de017a118c305045f0b945228bcc845b0ffc254422782022bba0b9c17b02e5080e2ae8502823b25cc494811d1341060e1bd83770ad105de0bb879e82f305e408f811d12a105e64cd8121124505de0bb811f022e26da0bbc97d0236266a084c37707e5041e000836106aa23ea03ec4b50d9d01ee03d801f0c3a1d5a03dc10900fa05dc03d8445088e16dc00f81070b9a17440c1417788ee042403d807d08f61d742228c9f09e213e427d858909d2123c2ba84470b4e0b8c21d85cd0ba205e41b1847905c20bfc101848b07b615a432f8cd1044e05dc63680d304e9080e36286c30c5228bc5798a470e2e1ffa0bcc2fb05f205e42b483a707de29340f0407d88e2042403d8445193e111c2db801f0b9a174430d890d030601f46688be283072434468817f09e213a417d82f902f206c412b8569118230fc44980e9175636ca03ec75d00f60b8c03e8182821301ec30e820300f604242238445150e089e0bb82fc842f0ffc538420380f6187403d8109088e11140bc41c3845a08ba0bcc2fb02ef08c458841098212186c03d4115861e30da082c1051541042603d861d022a10ec08484790eb61d34585874e82131d7403d81150806169c171838702ee153c08482fd1a4614dc3ad85ed0e1228bc5de8af30f1d05de171875b0bda1c241358746822b01ec30e807b02f205dc08a818385c61f942f68709145e2ef4579878d042a1f8a08ac07b02f205dc171807d8c12060c0e18b0300fa1fb408a87ce83072cac35e872102ca0c1c3c9821515e61fb20bbc2e30c3a1f9c3fb81770a1a1b7a0bcc07b0eba187417181790f720a0c3f2417985c6060c0e1807d0c1205e40e887ce838718243ea418396561af438981650bda05e618287c082ef1fdc3f387d7050e01f43e841158a5e045203ec5cd0a3635e203dc01f0ead01760bd82a2803f152c00f805d091e01ec26b807d0bf2123c374890c80fb152c313407b803e017403e807b02ee152c02b82370ba217e40bc8d210f3905e634e88fe82ef000419184f909d217e41d6407b8a96017400f848f088a29e403e80010646334403d817708ee2f8c486417780020c8c27c84e905aa0eb203ec01f06ee152c639847f00f902ee13a82fc80fb152c00f837718e6017405180010646334427884f909f61624274807b00ae0cfc6e08237030617e407e84fd109e09d46d0821680bb017423f854b0c4a017423c801f18d20b3c2ef84450b4e111c2c7842308562764089817900fa15240af80950bee113203ec5df0a9608dc0ea83bb02bd017603e847b08560b3c2ef805d003e152c6348203044e29bc0bb82d103aa070c17985470a06043c32480ba844f0b3c30b807c8407152c00f82cf00fa0bdc2ef805d0a3e080c29a831680fb0bdc21482cf0bbe017400f854b00aa0c840d881d503a6073418b86250b9a17442228447065e089c1dd869d00f90c5e1d983af062e3232190c01f059e177c17b84290a9613440bb8445046e163c4ec8423090a05e41908ac30b9105e66b7817886431e142e442f78bf20b3a168cbd31a3e114a0bcc2c902f20bda167c54b0c461a0431385ad08561e62101c5471bb630320bbc4d114de2be4229407d82ee28244a9891113da289450f896900fa0d84072826119d901762a5801f06ee31cc60c838305a2147c23f833f0642177c1e589d90c16140c16782f700ba18920fcc1f90406140a19fc4d1095e2f4a168c54b003e0ddc1688c72866b141c55585908643163c2294179844e0c4200fc179003d0b5623d8470854b17ec5f441cb8bf211da0bcc5f9039611c2022c40314b1007e022801f0a96189424784cf08fe2c046324045808a007c2a5847b0c49011600f82a50b5a04d42a581790c4e17dc30a847f0846044c53785e11b4a1844022815e854b007c24b40c381c6030a14cc50d067d09be07282a48133026435241db8b5e076a131c38b064108f616a860e83ef16c40fb40cb86123112042c08506ad) (q (ReplayFast.packedGroup 6 0x213c27586350cfa01d408c87fc80eb0a84442401980ea01cc05d8363047613ec27481e10bf2006203ac35d095a02ec0398363047604c427d84e903c206c4075826f111e21b4441889114d6215c68e86a10aea15ec03985f901d6160423b83f5072a152c091821f07ce20b40f483b900e909be1ae826f0ff90af6431848910c909be535857b0b0215d41fa854b022e331c42e40bb80e603ac1b18001064613ec2c484e9091e02ec1398ca907ca09bc1a68db5000a03140b582bd03be0e5424f872510de0c94042880a84df01cc1b1858904e632a4137444d823213aa05dc07306c613ec27485f9089a0d3400280c5031a078403980bb06c511362fc8001064613e42748ac500e60d8c249844d04dd135e2b1862284df01cc24f85b7000233643fe8dad0822233c39b864d04dd1256603800080e71d7c0394335844a0c82039c0730b9e1a3c2c2890c865f2434158c001092a22a2039c5cf00e6015c2fc84a705610c86000889d092a237a158c58904ee05d439c85850f5101ce5f48073095107ce482841110a1021e0018883010e2042039c0730af613ec2c4857503e6015c2fc82df0c3a0c840ba84a7098d0886667800083e711c403980ed07b613ec2c4822105be05d4159876b04320cbc2b3847d091e1d6c3ab850703e6154c37386291709088623b847100e603b41ed848f05c6088410c832f0ace11f43ad875703e60cd2110c3b70c2a292415884fb09d2320411043b789f6162427482e1076e07c20f6c61b189501ce65684d70b9e01cc2318001064613e42748be908de015c1d18c6d19f101ce2318021110e15ec27885870b0215d45f4846f00ae0e8c67c884f094e00a42638a4100e61cc427781ec89af135c2e7801b80020c8c27c84e9092613d45f98c670762006a27ac00106463024277c585198113b63fc881081370004191857b09f213a42ba83a318da1ddc04d44eb905a20dc2448838894f124c25344d796d213c427d858909ae17e431184770c2a0aac12a44d785be05d434784c789f61624274827703be2fd2256c003111e023c44144a9920a15ac4284317862e000224ec2730dc50d7e1f2858904e61ce20bac8db0ad6211a039c28100e504c624e8db702ea226a075c0eb026222421aec00106ba0d7c47e42b5856a2c5224fc00106463292048c057162613c42748a950ad20244311444d83ae15ba1d0c5890926015c2fc8632818f063406343498b12124c02b861d0ade31e4063c271018d02361b18db5011a0d3210ec89310f2045c43340c5874e0e8200cc9d108e20064048c615089900661b1857b0b0e188c26584cd1b8a10e424383490032031404840ed843a015c06d40eb81da03ac442449d9b6e22e205dc589092615bc05d416f82ea05bc44b449b821e28cc5454499830a016c239862108f62c4a214c66303e1037e27884e90851037606e888501be215a06ec0dd01d2217a149c181052511462da808108622a42226c5af15211116054846e886f10dc218854e88570f341f8429f8cca1112111c17b04461b5414f4429885610a2223c485008a121a222c48315aa121a06bc72b01ae25fa214c18308a1047608e8429126a048c4c044298232045c48e404b809611a40864427884e10a437289828853047c08d8974884f27144ca8117136510961d38c82862f0d541af88f485d3252c4ca81231365050e18b814305d2270a211c48f0bc60e345ee441f803e008a1a5ca290695081e10383d687f32cfc17043f783462dfa0f6c1ed110509864b189ff04c22782113c5d1044d0ea606780cd004e2fda169c5e505a5064627c83a881cf288c4b48411143d03964b68a270822288204dc1d30db2064404d40c38186039c072431781d60c5a072c9c301ca03a44ad43f5992e033c5f28c911aa50fce0d08b3c8283148c0a0425585f20bf453b82530b12095431640bf8b4202fa1f7c3e10d6d0fa61f08642879f2e1c38e43c7820632821e1c4ad0a49086e285821b032e06fa1dec4bb0a090eee0cd83030c0909a65e98268876f35740f040b9817234a21dac16717d9072629181c90761069e28481a687670aac17a84e2875b0bcc2f543a98bc613b427a83871a7d0e161c283f086b305ec0dd835887470004191865e87371ba424c87f0871716246338276870b1c1c6bb8bee86e700bc01383f6864334ac6e0819183221752093c86d024e20b2092c3211352272c092898886cf177c3b2874500ae2ecc5a34359811e0d641f18a4286c715d42bd85d482f305e44e581791352049c49d4359811e05ec5924357899221c21a7c5a901010bae1758a1c8147028c2b285fe867f1d1468a433189de13dc2b4432f8ace188a190c9990d2d05e60bc89b50232253a0bcc11b024224ba01ec03d0de504a60bc81291ae50c5e07080ed1301050e07480dd1325022e2b98cfa8103104c0a1407f8102022c03f8946810326fc040893a85d7255409089d685d3037c4c4422f94821cc2057ca1d143612244e6406380c62414035c43d0ea101964e8806a80c7120c3ae875100c6019451680af0372147c3a686410ead02be2cf85d90a3208bc21e86471972285c39c896b0e9a096c05742d7848208b2162c43d08861f7211ac44304690af66a685fe82fb0904162406b848a0aac5dc85a91b1901960318065037201ac3ed87b70fc214a41828a5d0e3e1b4434d86db02f9) (ReplayFast.packedGroup 6 0x1f458c856880fb0014062406780ce00240038005091e133c00c803117f61daa033c0070012001427884e900ce060c0f34053987e15a2018c589092601f40aa400780120214003800509e216242748493011a09cc31381830ad2014c0aa81530ed600c41d3842508f211ca046c009000e021427884e9020200d40c18053094e32040c58db080a713a427d858904ee077c19a4035800a189a00cc00509f61624274827703be1df446288df11561ea40db8724800f00242bd85890122001c46386950529001e00480850122327408380050af613c42c385890b0213a42ba80c700ce15a406f808d000e03740a58b41006a042400c83950c6218ec0298811101e045c4064067800a019a063c00909e213ec2c484e904ea0bf40f080c701da15a2063c58904ea001430f877d083e326439f4091800a13c427481010c4e060c2294085800a00241bd84d5030e123c26780df11ae1c62010c057010900260488021000a162424980c700ae0024139815507ca1d042218585121500260108589018e015c04884a709e213e427d84e901c6186419084c705be0b6455e80090441038e00284fb0c4a05d412584c6818f02440108be909f6162416f800509e213a4313856901da078c1598174812300140488ad9018b2e5c26a409180421624249809100ae15bc04280a584ee1b5a048c0051986008427d8589091e11c45f482df110e02441398ca90e960f943a1809d8b821cf2048c005091e235c0158cc3110e13ec2c482df099e198c31082b30e7611f45878077024e046c090882a804300842fc847717d20244076800509e216243318255076e09d401dc1470075024600284f109d215a43be81350113330444a40218042118c2fc8477026a0014661835d056a12b404880010646001466184f909d20ec427884fb0b02198c310825503e211f412b805b03ae19743ef8ab3051a02940448b448123336441f408982de05b444c4085800a1624249856f04ee32f203ec4a704e501ce3be886a8077001424787550eb601f43ac401982d6044466f4005826a01cc00c8589007602741388005011203ec0c4859909262fcc04885cd15a60004191863f1126243446888ff104a21e4074817f072e021204ec08914d60272048c00501120064039803b0121027603980191b55024607d858909262f941388bf30312319c2cc811881130064039803b0cee0d7a039c03b000a00041918589044202240e781c506ee027400c807304e609c407d8d1280e7124c03980910f5e0552048c08900020c8c11081c500e6001407d81cf013a00ec274857b09f616040ef829080e702244498089000a124c04881550362051c00c85cd02e200ec274844f00e6000419288c1018a331a048c03b00321b5a044c2210076001427d858909d202241d381e300320244139825106ee03ec2258c870bcd02ee5798754812300145f2822101120e9c01d84fb09d2078c00285cd0926055419080910c3a0892048c019092600ec27d84e9044202241d381e302aa0f9400285cd02e2021c00083250121022601d80050b6e13c42c484e9018e095c07182730b9a15a43ab808901760d440bf88c481c70aac063c00509e213a400c85cd0ad205c43ab8001064600142e6863f095a16dc33c82a30111031624787a081770004191863f095a19e43c88088812316dc64a88d30f22225202fca4300bb06dc0dd88128077001402e8cd100761734197405d8076123c248800500f6367c2db8001112623dc460800306aa174402e88d08077001403d803b000a2f9413380fb0192002c2078c130896338c1bd81cb0746024402f403b8bf2001401d807b07b60b8c21d80bb0eba008c30d877f09161c2c2f640bb94c6123c579876f0ef6122c2cf8b7c811b075c06d403b8032162401d867704ea17e4000832309f213a417e81d31589022646688b90a9a234a039c0e300e500ee27484f1007615a4002807b0112008c3ab4089807617e427484f10ad2188a039c0e9108900ee2e6800480331744002c07306c6006401d8005011a0d340448cac811b162401680c6811300ec00c807306c600141a48050800b00ec00c807306c60014569802d069a32b2002c07306c60224002803b09f60d340c380c509d208ec0f08db50bf20bec1948622811317e401d801900a3000419184f909d231f4562403b80e600ec1b18589093900ee00c800100a207ca00cc07306c6006401d834d030e06346da808900020c8c274802906f203f401680d3003212a2044c1b111a221e410e88a9116a27440448850807732b400cc0bb003200ec039858906c60d340c68271030e29ac38c403b80e60d8c01d808d1112046602b809b80020c8c27c84e915890236039803b003202ec2c4849317e601d61388a6b1b5500ee1ae84fb0b12006405d807301d60d8c2748493110e00ec0f184ed0ade09c403a888f110a0d6444140758ffa045c53582bc80770064443807309f6162416f8363092600ec2b7827117e900ee039801901760d8c27d84e903be32a412b803b00ea22140bd888280eb1ff44e88117057900ee256835d00e603ac2db803b1536221201dc7fd022e0af40c2803b0899006603980bb0032274404685aa803301cc2fc83630032158c63c809b08ed00662fc8001064613e42748ac500e602ec2fc801905fa095c1b1823b026212b41ae80eb0b6e))) (q (ReplayFast.packedGroup 6 0x14e40048a8b04aa0b72004c0b1082600242388319081a01cc15482a705ca099c015832a84ab06dc0538d2880a702c429c85e104aa014a004c4710011099e1fb8c1c84ab101c074810c84a311042cd8116849714e402f423d94c6180a11dc5970781089e2958d44843f0e0c10f42218826092402e421f8a46017a10ec52300be06941f9421585aa1d6a069c53901a50806342871f0671059e35d871f0402115a0b1c75d0ea6117c3a3413785e2309c2908085970202146a040ab882602ac6ce40d5861e0ed2026c5b515fa059c09b854302c606ac1a2804d049e03545e541f9854a07e2107c00f06361da20efc413175e2e9417f81de841703441668996840f1d6c101c2e70e7107f6181875c80f701ec6ce41f988c6044c2d185a7090507ce02a827283cf169c07e41e1887a045a0efc1030cad076618282e704d611d4384871b148d045e35e862b0d663284246811715d5075e12280f4839f16a4209816b186d019e28e80668397169c59e80b0839316a41fa40018002081a0e2c001086d07060008450837b000422241bb80020a7a0dbc00105a506c600081c8832700041c2418d80020d3a0c5c0011b51061e0008286830b0004101417b80020b3a040c001010105d60008c6a82e30004369416f800207e2089c001022505b6000878482d70004147415d8002182a0adc0010e650566000873482a7000431640478002011a0a8c001041d052e0008530827b00042eb413980020f22098c0010279049e0008368824700040ec411b80020f5a08cc001071d044600081c0821300041444107800216e2054c0010151015600080548203000468240ff8002239207ec001097d03d6000843e81e3000468d40ef80022b32076c0011add03ae0008c4e81d3000468540e3800235da070c0011a05037e0008ae481bb000461440db8002310a069c0010865032e00086c8818f000469140c58002082a05bc00102b102ce0008d08816300042a740ab80022a1a053c0010cc102960008a7a813f0004567409d8002239a04dc001016d02660008c2a81230004618408d8002300a044c0010625021e0008be6810b000411e407d80021c0203ac001016501ce0008a9880cf0004542405f8002140a02ec0010b19015e0bc8a9d0249014e209824707f101465df8a5a807700440fe4039860a1d1a01bc001051500d60008d888063000462a4025977a0086579801b8e6208543aa40198a660eea004c1a30505000e2be8002800f1594134400581c202aa001c40b019500060018001000e13c42748009121a31a402980350006124c02b8b9702a20012004c001000600245994001800e000c00083230036073c66d80188037001c00180010042243400c8099104a006c1cb8cdb11fd008600380030012008457b88508043001c2b58904800b001c1584003800e224c0018021000a0004191823914de2e7420d803700660ddc0e78005000e2e74012890d000200c4193815c806f00040038025121a0d8406c80fb020203d442888d110ce029c0bf8b54806300143e68000804b00146dd40218002001c6568905087a10442218851000a274401c87708037057400287608033001c2544009800a36e2003c0070012027c07840098032002400380050b12006c010805718ce036c2b3815b04e21df446f88ab1a6600dc4134021804a006e00d8019000e1624018805718ce01d4018800700ae006c07c8d8f004100c600d8051000e001433189d10b1215ec14d81390b55006e00c8009000e001400d803100ae319c1c580db02b6159c1f2877d0e4a237c45581bd104d00c600d8025804a001a00dc0070032002400d80570716319c00280010646123c01883e51b561d0439e8da5181212d46604031844e13d200dc00700320024249801b17e6026a00dc0050b12123c13b801b07ca1d0c04e87408037089c00d4025800a03ba00cc5f9000e00d42b385f9000e006404d800509f636542144019800e074c04d4009891e001c0028370800f04d40048007003217e402b80050b12123c24980310326009406d8317010e00ec2a586190eba017c075805d02aa1c9c3ac87550b2e2bcc28884b50a25017e67280668077015c2fc80db000a15ec2c48cb100ce33941494031800e006400284f109d215a40188a8f13a201ca018c4e909e215a4002848f0736022200cc007001200640028cc300430e8c110401980ae001424783a9074203e446b802b01a5002609a8007000a13c4274800904723214238847b0306187a004c019000a13c427480090042189c075854b0ad2009418b803101b6021c01d805d82621bd402f8320806313a427d803b03bd00860048019000e001427d84e9091e0a7467281df092a008406d86f506420174397872d0e522d945c24021800a13c42748bfe801300146618019000e13ec2c4866305b200c40108019000a198c003857b0b1200243b540318b1213ec16c84e919ca077c010c2b3110d0066003800509f6198c133802100322fa40f84019800a198c00384fb09d2006463e81e0804315ec2c385810aea09b432a802d01610066002857b09f6162427482e105f209b40f0800989320a52003c007001213a402b84f1003200842b4803101b6019e37a832100ba1c9a010c0570b12124c010856f01490066002848f099e00c400c40098bf2001e004800701fe13c427480670306) (q (ReplayFast.packedGroup 6 0x17d42fc80210eba1d4c30e87570a52163c23783ff01161cc4126801f060e00b45de81650cae1c7c35e866d010e07d45c58750812b00843ae87530c3a1d5c29485d90b1e095c2ef8135090612142d380df0206043c5b68abf014e0eb400b8bdb0e4e036c285874d0dfe0dfc04a80dd02aa339c34d81491a0206d44f540df8042120c09a87530eba18742c783ff0d7e1d1c0188bd1075a10c4016823703dd037608782cd022610c409440db8bbe147c69883cb01d1011e6308030804307fc008c0110042011c03bc47b08fe1d4c62f874e808f008400880230ea2011c03b80198e9a11f400c40778b361104010801108da11f4483874f07de0ff45c386c6808f1d4401087530b36110408b870318a500863ab86190021006e023801680231d7400d80110e4e08c43a340118022110c00d8039179a1c7438d86830d321c7c36880210e8e09042db82570a420a2c11c8a6f17ca036c20185b505c6097c06e81b908f2037c3a780770e620c4448a40dd88da10643a64011803600e45e6871b0d061c7434c80210e8e09042db825708860a2c06d82e304be00442368d490e9a1d4411a8200802314842f581b90ae615dc00880df0622259a06dc5210b2e1bb42b882bf05821cc41fd81950206036c3a782351b161d32010c597004200e40b08bcc8043165c4f486fb145e008200dc0dd0b2e1d4c010871d0d5606bc5298751096212ec25a875700361d540fb820188f21d3a0d7c59700421c742ec81ae80432f0c01041af87fa110c5c340dd8b2e196422180dd04b206bc26f821683e70ffc35f41eb80321d320efc0e10c4907762da80fc839f151c55241c18b8606fe2e881f28367110c0d8c59701ba0ffc32c823f08ba0a7413986a70dc106be2cb85d907fe0f3c6cb419d8976294c1a183bd0dfa08fc0a386a90dc209da0c4c393002d061e2aa855b00bd05fe09a806282fb06bc00b4171882615846cd416781f6018a0b0c71d0d5627a20afc3ff08ba1bec35384430cb2294c06e841502fe09041218c24818b194465040478356011c0628212827b11dc03141378bc2092a095c763083a1dd208cc2510e2504560f0816481ff104c04f804081e7157c0b7404d8bc60132076c5830439037e0768c5a81bb176c11640d5849208840c38b3c819f0c5410740a386da112a003c00706ea028c06e8c74819b0aac0e040af8bc20c3c06a8c77039d018607981610a8e16bc1848bd1148206a412685e505fa104c044811501be029c3458abf002e1344024402d835a1d5a008c2570bbe15cc02a8cb90f62004411586190be2159c2c987470e6207f418880ae8023095c067802d019a00440958027001632e430e81dd1572018452a861905161d7200cc0190eb62abc3a740198e9e1b3400c8758809b100c09c84388033185c07f858f0e9e0df429583df0eba01343a381370332066c0ce801902320ae431e41378bb2142413840198eba0df42848747003206640ce81190072080208cc37d0a121a6c36d839d188e12f4113404d8bb20df42958509026e1a6c36d8ce7009a0e7411382f303661c9a026c04d02321c9a09bc71f02ce2a4c3a980350ea104661be852b0d3e1b6c10c81eb0e6101360268197045d03fe3a785210e4e185c3ae804d0332065c3a3873101fe17f452040ff872a152c1f884e70e9e0f7c1ee842d096212cc5da857f0ea901362ec837d0a56142425086dd0e3e1b9c5498a5d15e6136c3a882ff009a1d52027c51f0bbe0e0c28582e30bf2192c02781bf04360654398854900bd03d612381de81e3151407740e185ea148409b8269016f031c1764087810e16d41fd8d5b1749025635d871f156a1162045c383023101c605a808a80db0f8c26c4037848a079a014c3e30971007e1ca8029003e00dc2368446806f0e54038401f803e33f408785210a960e54014875d08da06e41718103003e33f4036873902fa1d1a00fc0b7062214842a5809508da06e41ca809508da00a43d68521016e177c24385b5003e17cc01b4095872a00a404a875c816f152c17980b70b1e189204ac2ff012a297205bc395005235ec24240958e362b1c3a78b2b0ea501b62ef82f500da189414185a905562ee44e8813d013a31dc168407180521212036c5b30bbe104c17a8245050603b431289d1027a01d405280b701ea061c6af8373052e355456084a5036100de1c38cf508060d2c01b843880531d743a6854b0052189412682f303460b7c0818cfd0b1e35ec0b883fb05fe0d1c3a940298e9a0e0c2ef80dd092e163c2d48135062201641468731177a0a2417185eb1af600a408782af0ba201b414380ff00e202543a2848302720f5410e8438805316a42ef80dd0622163c039828d026a0e0c29085eb1af6043c03680ff01e213dc584815f074a0c5425b83d9005203840ee415f84c6120a078c52101e103fe04c83ab02be120c218826301fd03c60f2842f03c501b62ef80dd0a42016c1c481a500da07941b3818901e10a362d483b2851717643ac87470e721d4c2cb82d685131c6c34187470dde1ce2143c15f0d1604220d0c1a11a850a0e5ab862484e30c9c1cc84e484331b6c34d8509073a154c0278219176d09be59e826b8b6a0202134c4f70c262a2a133c30d18c1095629c8066826f104c09b404d809a1cc2029c1a305e62dca004c5e10c2a1834058851b18c2014c5c086190826) (ReplayFast.packedGroup 6 0x1474122841313a20a5c00980a5006613fc2f1802b0466103c0f184710ff6018a009c00101f6004c2ea847708e203ac1ab4033848a16a415589d1052e0014136814d029e147420980a50eee00cc27984ff1b3600e40c182bb1061004e07b8166800b000415585a9048a104c13a803b02e2175430d84d70992132c002836f063a004c27f85e31b0603242388027019d0016000803b055616a420985d50aaa1334264861b09ae05c41a9824504ea14744e882971512360c002818d013a01d402f8027032234a2002c00113a2178c238803d11f2230c480817310f62424434808f000900ee155824504ea16a407d80a30576014c06489d10075014e155824504ea03ec2d4805509e614740c1844a80730db4619402980020aca00fcb311672332c215801f0356178c0c2401f96620f3459c8ccb085612140d5855d026d005600082fc8023082c094400f8ab2157c0744003813634d2000c001001e1c9a000c0010c2e016c1ff80110006036a008c75d0d7e1d1a001c001002a185c3a885a700b60bc407a875c800300543a8801f0eb2004439c841300b6000c2ef80290c4a000417881b30eda196c059400180221ce400082e303661d72014c7590c3201dc3ab40018002058a00fc75900b62cac35e87210e221d7462f80528007016c0148003003d00a6014874d0eba00e40e840298c2e00543a8874d00da020430c851700521d5a040c6190a2e1fc43df852703320efa036c5af0e9a0dfc1ff84570d7601b430c87f10fd614fc0d38a0c80db01b4029401f80022ddc39c4015802a1d7400f87590c3a1d5c55887210b3e00040f08752803f00543ae859f00021d4c0018739088206c40af82f10e8d005600087530c321d5c30b87590836166c22080150046000c0f087030b7616fc09a801f098613140964015802a000c39c824505fe003c1788c6f09ba0b6a03fc1390249005602d801500061ce403f82450102021c3a382f1078e0b6a043c07f01020adc00080c481031af40b286190eb901fe00a807f001e1c9c00187390332065c3a382450e620bc45b0407f80061ce400a807f0d0e1c0c0b2875d01020b8c1788a310e8d02062d780030e72185c2718d6b0eb101fe0018739002a01fc17181e10b2a166c27182ab0eb101fe0018739002a003c03f874708b60bc40168a0280ff1af400082b70ca22ec200ac0150b3e045402dc0010ea5005630a875c801f005400780010905005630b801480af2aec27080fe803f000408786511351005e2a2821e802b00043a9800f0eb2004439c80150c320b1417a81b10eb90056007875900221ce416281df002a003c3a884010bb6166c008873905ea06743ab4015801e1d442cd80110e720bd400087490ee617741fe819c801f036c29080010bbe104c10282f5001e091400b86250b4e003402e846f0296101c2028015167a2b0461e81230712126c0b78bd3013a2d5a00bc24505ea081420985210002177c07085ad020e043c0068407080a005459e846f029630f41c48ac10245003e00f852105ea005c0d082050bbe003c00581a5187a07942ac8111158206f200fc2f5002e14840d085df04dd005e2ef826b002b0bd410280010bbe15f42038405001a005c02d846e801b005400680d48003007c000807f00ae177c24384030b4e020200fc01f0002021c00181eb0f4d021e30e805680ff185c02bc01f0002015c24381eb00a5015e00f800108f61d743a78759046a1d3200fc01f0152036a00fc46d01b6104c00f813500fe0e1c28f800104720b1424386150c1a18440ac80ad00ad007e000838708da185c67f81030a3e113c30e858f00061ce43ab875d003e021a03fc46d0a3e000c323873880a718643ab4001811617e4045846300a60254060847d08f2036c0008b9f05fe1d643ae875116f22f32000c053011611e404a847d00060e3406e80c901b203e411c89d1026a177c16281250bea189418880f30002152c0f4807e81bb036c2098053011611e411c809513a204d423e8003071a177c03a82c5024a17d4312831101e60a14000854b03d2050c03fc11d086a01fc11140db80061ce2029c0950bbe163c30e81c90116118c04a89d108fa0e3406d84af00a60c4461b40db80ca025604a80db08f208e206dc479012a022c09a80030bbe1ce416280410826118c2308139013e049204ac00316ae1ce2045c47d071a025423583fb000611e439c813501161d443ae80870b3e10f401c86070e3a1c84358862b09a62f5204ac00308f21ce40818087826a022c10284130ea21d743a387270072167c30381990e361a0c16182c705c608fc57685df010d022e2d285df05e2091c043c1c100c50216129817d05c1013e2098084808b080c2f740218df21c241a040038022000c3ac401f83ce08fc022400380421d7400f80870c3a1d5c294858f00061d3c0f583e11af6013c02283e90ea1011617185a7080601140b681030789013e11f856d03ce01ac11e400380421d7400f80870c3a1d5c2c785df08f21d44558871f0e3a19ac34c85a9011608fc120805d0e8e000c1d686430c822f8401682370e4e1d341ed825b009e2812045c61d0eae00843ae801f010e11e43a88ab10e3a1a642ec86431a96105c1ed86ff0eaa0c8c255851f0845021e30e875708da1d340f5864108f21d4200fc0210eba1d4c00f81f30e8d007e0108485012a)))) (q (q (ReplayFast.packedGroup 6 0x54c55d80b503f204a2009c1a90a8e0c345e7804d0a460d6a003c0530bca001c02185c7061a00c400980450a8e16bc0b680a700b6054c00a80cd00a9016e1868c9a80ab02f400d8675075d014e0168730807f00fc016878d0eae141c0168b490f1100fe016803e808b16bc0718267004600c6117802d805a07a411b803118b900ee185824d00a500c6185802d03d208dc021803b03aa16bc2f28611036e012c0938030807700b40f48d57046d00c603880a6805b0c2c018802d1aae1d5c0f481ac805b1d5c308802d08fa318401d80c703d500ee2d78022805b1d5c0f4802d05c600f43a985910e122b7c308803b008311fc595874e80771204077864e8007093416d800300a500c60188615026a035c00d80628063185430881350bca27440f4804300da0ca401d80311aae060412e8738806300c439c403b8bca03341b24031849a17944e8825700a6005405a80610096056c130833302421baa009cd95002500ae18681ce8047008c02040278002010a011c0b10029005e2038ac101d9002e00587508007005c0188135048e179417184130006009c0e281770596185401184850e620f4c037820900aa00cc0e58187028a09940554027890612041ea83cd004e18540bb4027979e16bc2f2816b0616009c2104003826a00c42f2841301a2071424185af00060c2c0358178802f0b8c0158bd1002e1cc2015c2470bca104c3ae85af00ba102c204830b0109008e3ae8017807a2ef403a871a8017002c01d80330017008c00580170eae00f430d8759088200ac014872716b21c3c35886ab08fa1c343a784b117d602fc3aa402b807a03ac0cf874d02f636443a74023807a1d4c3288d651941002e00b875708361cc401187530e8e0c040cd803d0bc201142f782e3005216bc00581d68047005c3ab841b0046186c11c40238e62005c3ab841b0c361d64220874700aa11f4032874e802f00f43a380170e72016c67b870915be29940b4875308fa00f40ab874e802f008400b841b0046152c0578d5e8043152c0214017807a1d1c39880210ea6005c3ac844108fa36643a74017807a1d1c39883370e72104c01087530836008c2f085a3005612c40c687310a5a152c01e85070bc2102c204815700ee18e43a7874d002e00b2032c3b903d201a454e8b5f17be049200bcb09002d00ee02385a9000b1d1c30d8005005201040328731007607f43778b050e2a17b401e4065800a00a430d8b29007a1c9c3ae87550a2a14bc260403b8e7201945ab4005807a186c3a3803b05c6016c3ae8005177202a40a3850d0ea617a452b86cf0e121d3c2588a2f178a02ea01dc61b00f200ec00280a9006200ec155841300f612c4054803b0556091430d8747094609b41e182ff0a1a17b414c8709064628bc53283390eea2d2409586690ed901e630d874700fe171c2b085cd010200145ab80a900620bdc03c809080ff1d1c30d807f01031ce40ec875c80ff00146af8245015206fc03cc03111b901de0c78b4c80eb18a42f6407381ce020c0724061849a0c2c5b58061004e0e7a036c5cb0271018e4e08991023e281a030c05f16be0b82015c02b0ba900160198005008d017e0d48b8280570aac015400180020182028c00100a1016e000820680b3000411240558002198a029c00114ed013600082dc808f000431040438002189a020c00105f500fe0008792807b00043ad4031800211c2015c5cb007a00ac30a8046805700c42e5803d0056171401f82c901fa121a01fc5cb008e00f2018c001007a00ac23e80310c4500f600082f9005500ee00082f8806b28ac2c5403181960bf2015c0010076172c2e285e3006a00c410a802b0ba21854308847d027204d417b842703da34646008193014e042c2e9804302820124016403b826a118401885cb000208542f1809f0212118c2134035800200ac31140338002188a018c0010b9600ac56d862280570004015861b0bc6172c2e883d1006600c410a803f0b96174430d85590abe00cc01883d1055e178c2e2800f006a09fc127803b0722040201dc3d10a1e016423181c300c60cf402640358bc6172c2e8817503ba11940314031849a00c452582db081207ea019c3d10bc609ec04f81dd08c2018a015c0010056186c2e585d10b9e0cc401a8215007600f4140827b0622077429e818b0422024c019403d8ba2172c30d80350bc6171401e8093007f04e4213403d855e178c143868900b20ba40a8827f03cd00ee2e885cb0c3600ac2e78331006a17142f180a7026a174c19f803a806b0934018803505be11940bf403b8002089401cc46305ed00ae000802b0ace186c2f185c50b9617442e782ad165e025c1f5803903ce0134201803504fa09ec10a8b2d041a09e402c86550d7100e60158b2f01420abc15682e50c361744019c063005f000423b402b8b96171430d85d106d6013400085d1005600bc31183ed000204ec09e401b80022fa2009c001152a074c01f81f08017000400580050c41002e0a6851d082617842d780890a72004c01981cd04ca056c0058073063e006a019c5af000a004c6ac85390bc21474209813502b2138c11c82c500fd004e00080050cc5002e0a6815b026a2aec019800108e202e4694800b01a204c403c4005855600140098041038e186c28e81ba80670c7c205818880270004002826d0c3605340a782ab0b52) (q (ReplayFast.packedGroup 4 0x1794008800f004e02dc0d182ef151635042f28b6d00ad00b601685e502362cda01fc03f0e8e00f410181050ea500fe005847b0e8e1ce401f803d05ce0014120875d0eb20c1411d403f807a1ce43a381d9007e1d74021c47b001500fe39c8747007a0b9c2c8870915be29940b48752800b002c2d380048003152c000403384aa1d5a002c0050ead003e00787568063034c3ab402d826e1d5a015c0510ead009e0338756801300243ab402383761d5a00fcb030ead00662a580328027186c3ab40118ab21d5a003c5390ead000e28e87568003014c0008013000e17942a3803105c6009c114815d0266192409a8011000602d40254003861a000a000c01300a601f4018804303aa0002009c30b00060c2c01685af0062004c01180bd0032151423e810d00921cc200cc0310b5e004c01180bd18c22f6c015803e8027010c018802d002616bc2f2816d014e31845ed801e8027001c3ab801900620bbc65c80070b96171c09a802f0eae107c0168abf065a004c00fc02b0e61004e061801f17b602d40398062800f16bc2f28053061a151c0d480450062004c003802b06762f6c04c80a7017a104c011813f025d001e02980130eae00c420f80430b5e001c0268023002a0aac61c404d80a6004c09a830d0062010c02285470bca03c40468b511936) (ReplayFast.packedGroup 3 0x1c9c00a8ba10e12185423f8adf08921d3c08183808003006c20980190002002c010803700320004005803d0a0e1d4c2f4870915be010200dc01b007d009e5d087268047010c011802d08ce16bc0588135000e11a40138059002a00bc231847b0026185416282ea805f346401c402d8086185401a802d006200ba016c013026a00b2018c47d08f600c402f800a805b185423d8023058a05e2011c01308f608e200dc0010031000e0d180030045003e023800f03460004019803b0616000c09a804b016a006c0ed8cd5005a04a2008c03d0eb21d4c3a881190bd9003e00782ef0042000c2a8804f008d003e01080031a82))) (q (ReplayFast.packedGroup 2 0x7c24240078eba002400585ad0e8e000401f8007004617843a9800f0e9a04141718029001a005c044400f800200243ae80230ea61d1c1bf8b4d0e122b7c57d400980021d740118753001e00245c8874c801f1d740008023002a004c00780590021004e0008012802b00043ae801300021d740118753001e) (q (ReplayFast.packedGroup 1 0x1c012871b0c52009a002c0070c02011c00487530806001c00080050b4e02c40158731003a2ef2004c007147a001c22a86010002165c2ce87590eaa) (ReplayFast.packedGroup 0 0x7a001c002800b0c02000400180050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21491 : (runProg 6 (evenMask 217) (s21491,get4 s21491 0) p21491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u15 := (R (R (R (R (R Z4738 u14 14) u32 32) u78 78) u79 79) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have u48 := (R (R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96) u112 112)
  have u50 := (R (R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96) u114 114)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have good : Claims4 f s21491 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5750,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1163,Z7641,Z1163,Z1163⟩,(R u57 Z2095 57),Z3211⟩,⟨⟨(R u4 Z340 4),Z6298,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u91 Z1372 91),(R (R u111 (R Z2449 u79 79) 111) u112 112),Z3589⟩,⟨⟨(R u68 Z592 68),(R Z6660 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u15 Z1567 15),(R u117 Z2751 117),Z3861⟩,⟨⟨(R u68 Z999 68),Z7191,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u53 Z1885 53),(R u121 Z2939 121),(R (R Z4901 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6006,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1206 u32 32),(R Z7813 u46 46),(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R Z2212 u47 47),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u68 Z378 68),Z6370,(R u68 Z378 68),(R u68 Z378 68)⟩,(R Z1418 u27 27),Z2623,Z3691⟩,⟨⟨(R u15 Z713 15),Z6911,(R u15 Z713 15),(R u15 Z713 15)⟩,Z1706,(R u117 Z2788 117),Z3885⟩,⟨⟨(R u117 Z1056 117),Z7296,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z1950 u46 46),(R u57 Z3013 57),Z5308⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6114,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u57 Z1242 57),(R u48 Z2248 48),Z3378⟩,⟨⟨Z440,(R Z6478 u46 46),Z440,Z440⟩,Z1470,(R u50 Z2681 50),Z3756⟩,⟨⟨(R u65 Z843 65),(R Z6967 u46 46),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1802,(R u117 Z2844 117),(R (R Z4796 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z7430 u46 46),Z1103,Z1103⟩,(R Z2003 u47 47),(R (R Z3078 u58 58) u64 64),(R (R Z5519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z6202,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1302,(R u111 Z2322 111),Z3495⟩,⟨⟨(R u4 Z555 4),Z6570,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1499,(R u53 Z2729 53),Z3808⟩,⟨⟨(R u91 Z954 91),Z7108,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u4 Z1834 4),(R u128 Z2902 128),(R (R Z4846 u14 14) u78 78)⟩,⟨⟨Z1125,Z7503,Z1125,Z1125⟩,(R u48 Z2038 48),(R u121 (R u117 Z3142 117) 121),(R (R Z5624 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5954,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1172,(R Z7719 u46 46),Z1172,Z1172⟩,(R u121 Z2126 121),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z347 4),Z6314,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u91 Z1377 91),(R u48 Z2472 48),Z3596⟩,⟨⟨Z645,(R Z6676 u46 46),Z645,Z645⟩,(R u91 Z1590 91),(R u53 Z2756 53),Z3873⟩,⟨⟨(R u68 Z1008 68),Z7197,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u117 Z1907 117),(R u121 Z2943 121),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6034,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1211,(R u111 Z2221 111),Z3331⟩,⟨⟨(R u1 Z392 1),(R Z6386 u46 46),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u91 Z1423 91),Z2649,Z3708⟩,⟨⟨(R u15 Z722 15),Z6921,(R u15 Z722 15),(R u15 Z722 15)⟩,(R (R Z1760 u66 66) u106 106),(R u53 Z2808 53),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),Z7302,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1966,(R u121 (R u91 Z3029 91) 121),(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6138,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u121 Z1270 121),(R (R Z2289 u106 106) u112 112),Z3415⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6502,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,Z1474,Z2697,Z3762⟩,⟨⟨(R u50 Z882 50),(R Z6978 u46 46),(R u50 Z882 50),(R u50 Z882 50)⟩,(R Z1813 u67 67),(R u117 Z2848 117),(R (R Z4818 u14 14) u78 78)⟩,⟨⟨Z1108,Z7455,Z1108,Z1108⟩,Z2010,(R u128 Z3090 128),(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u15 Z301 15),(R Z6220 u46 46),(R u15 Z301 15),(R u15 Z301 15)⟩,Z1328,(R u111 Z2336 111),Z3505⟩,⟨⟨(R u4 Z563 4),Z6602,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1509,(R u117 Z2738 117),Z3828⟩,⟨⟨(R Z966 u67 67),(R Z7159 u46 46),(R Z966 u67 67),(R Z966 u67 67)⟩,(R u68 Z1848 68),Z2908,(R (R Z4855 u14 14) u78 78)⟩,⟨⟨Z1129,Z7522,Z1129,Z1129⟩,Z2059,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z5643 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5970,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,Z7739,Z1178,Z1178⟩,(R u42 Z2151 42),(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R u68 Z361 68),Z6330,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u91 Z1388 91),(R u121 (R u117 Z2550 117) 121),Z3613⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z6870 u46 46),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,(R (R Z1603 u79 79) u96 96),(R u53 (R u50 Z2760 50) 53),Z3877⟩,⟨⟨(R u68 Z1015 68),(R Z7234 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u117 Z1914 117),(R u121 Z2976 121),(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6050,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1221,(R u111 Z2228 111),Z3352⟩,⟨⟨(R u65 Z421 65),Z6426,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1435,Z2666,Z3719⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z6928 u46 46),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,Z1765,(R u53 Z2820 53),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1076,(R Z7339 u46 46),Z1076,Z1076⟩,Z1973,(R u121 Z3039 121),Z5412⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z6154 u46 46),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,(R u121 (R u91 Z1277 91) 121),(R Z2293 u112 112),Z3424⟩,⟨⟨Z493,(R Z6518 u46 46),Z493,Z493⟩,Z1479,(R Z2714 u114 114),Z3780⟩,⟨⟨(R (R Z913 u66 66) u114 114),(R Z7005 u46 46),(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,(R Z1817 u67 67),(R Z2881 u64 64),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1115,Z7474,Z1115,Z1115⟩,(R u111 Z2014 111),(R u128 Z3097 128),(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z6246,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,Z1336,(R (R (R Z2397 u78 78) u106 106) u112 112),Z3547⟩,⟨⟨(R u68 Z577 68),Z6622,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1533,(R u117 Z2742 117),Z3835⟩,⟨⟨(R u4 Z978 4),Z7176,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u68 Z1857 68),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R Z4873 u14 14) u78 78)⟩,⟨⟨Z1137,Z7567,Z1137,Z1137⟩,(R Z2077 u112 112),(R u128 Z3196 128),(R (R Z5647 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5990,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1182,(R Z7764 u46 46),Z1182,Z1182⟩,(R (R (R u42 Z2162 42) u46 46) u58 58),(R u128 Z3292 128)⟩,⟨⟨(R u68 Z371 68),Z6354,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u91 Z1392 91),(R (R u50 (R Z2582 u49 49) 50) u58 58),Z3651⟩,⟨⟨(R u15 Z707 15),Z6902,(R u15 Z707 15),(R u15 Z707 15)⟩,(R u65 Z1694 65),(R u117 Z2781 117),Z3881⟩,⟨⟨(R u53 Z1032 53),Z7260,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z1945 u46 46),(R u57 Z3001 57),Z5264⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6082,(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1232 u96 96),Z2239,Z3359⟩,⟨⟨(R u65 Z428 65),Z6450,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1449,Z2671,Z3737⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z6940,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R Z1788 u3 3),(R u117 Z2834 117),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1088,Z7399,Z1088,Z1088⟩,Z1977,Z3072,(R (R Z5513 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z6178,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,Z1291,(R (R Z2318 u46 46) u47 47),Z3488⟩,⟨⟨Z546,Z6546,Z546,Z546⟩,Z1495,(R u53 Z2721 53),Z3795⟩,⟨⟨Z924,Z7071,Z924,Z924⟩,(R u4 Z1827 4),(R u128 Z2894 128),(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1120,Z7481,Z1120,Z1120⟩,Z2026,(R u57 (R u53 Z3116 53) 57),(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R Z6278 u46 46),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,Z1340,(R u111 Z2438 111),Z3582⟩,⟨⟨(R u68 Z586 68),(R Z6640 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2747 117),Z3854⟩,⟨⟨(R u4 Z986 4),Z7182,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u68 Z1863 68),(R u121 Z2934 121),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨Z1157,(R Z7593 u46 46),Z1157,Z1157⟩,(R Z2082 u112 112),(R u128 Z3200 128),Z5675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5808,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1164,Z7643,Z1164,Z1164⟩,(R u121 Z2121 121),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z341 4),Z6302,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u91 Z1373 91),(R (R u111 (R Z2450 u79 79) 111) u112 112),Z3591⟩,⟨⟨Z599,Z6666,Z599,Z599⟩,Z1568,(R u117 Z2752 117),Z3863⟩,⟨⟨(R u68 Z1002 68),Z7192,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u117 Z1900 117),(R u121 Z2940 121),(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6010,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1207 u32 32),(R Z7833 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u111 Z2216 111),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R u68 Z379 68),Z6374,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1419 u27 27) u32 32),(R Z2634 u49 49),Z3692⟩,⟨⟨(R u15 Z716 15),(R Z6913 u46 46),(R u15 Z716 15),(R u15 Z716 15)⟩,Z1712,(R u117 Z2789 117),Z3886⟩,⟨⟨(R u117 Z1058 117),Z7297,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1954,(R u121 Z3026 121),Z5310⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6122,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u57 Z1254 57),(R u48 (R u42 Z2254 42) 48),Z3382⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z6480 u46 46),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,Z1471,Z2683,Z3758⟩,⟨⟨(R u65 Z845 65),Z6971,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1803,(R u117 Z2845 117),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨Z1104,Z7439,Z1104,Z1104⟩,(R u111 Z2005 111),(R u128 Z3084 128),(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z6210,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,Z1305,(R u111 Z2325 111),Z3498⟩,⟨⟨(R u4 Z557 4),Z6578,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1500,(R u53 Z2735 53),Z3823⟩,⟨⟨Z956,Z7109,Z956,Z956⟩,(R u4 Z1836 4),(R u128 Z2903 128),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨Z1126,Z7510,Z1126,Z1126⟩,(R u48 Z2044 48),(R u121 (R u117 Z3148 117) 121),(R (R Z5627 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5958,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1174,(R Z7728 u46 46),Z1174,Z1174⟩,(R u121 Z2128 121),(R Z3237 u47 47)⟩,⟨⟨(R u4 Z351 4),Z6318,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u91 Z1379 91),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),Z3599⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6682,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u91 Z1592 91),(R u53 Z2757 53),Z3874⟩,⟨⟨(R u68 Z1010 68),(R Z7198 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u117 Z1909 117),(R u121 Z2944 121),(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6038,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1212,(R u111 Z2222 111),Z3337⟩,⟨⟨(R u1 Z398 1),Z6394,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u91 Z1424 91),Z2660,Z3710⟩,⟨⟨Z758,Z6923,Z758,Z758⟩,(R (R (R Z1762 u66 66) u106 106) u114 114),(R u53 Z2809 53),(R (R Z4764 u14 14) u78 78)⟩,⟨⟨(R u117 Z1065 117),(R Z7303 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1968,(R u121 Z3036 121),(R (R Z5351 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6142,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u121 Z1271 121),(R (R Z2290 u106 106) u112 112),Z3417⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6506,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,Z1475,Z2709,Z3763⟩,⟨⟨(R Z885 u2 2),Z6992,(R Z885 u2 2),(R Z885 u2 2)⟩,(R Z1814 u67 67),Z2859,(R (R Z4823 u14 14) u78 78)⟩,⟨⟨Z1110,Z7456,Z1110,Z1110⟩,(R u111 Z2011 111),(R u128 Z3091 128),(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z304 u3 3),Z6226,(R Z304 u3 3),(R Z304 u3 3)⟩,Z1330,Z2346,Z3531⟩,⟨⟨(R u4 Z564 4),Z6606,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1518,(R u117 Z2739 117),Z3829⟩,⟨⟨Z970,(R Z7163 u46 46),Z970,Z970⟩,(R u68 Z1851 68),(R u57 Z2921 57),(R (R Z4856 u14 14) u78 78)⟩,⟨⟨Z1132,(R Z7527 u46 46),Z1132,Z1132⟩,Z2066,(R (R Z3180 u58 58) u64 64),(R (R Z5644 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5974,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,(R Z7750 u46 46),Z1179,Z1179⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),(R u128 Z3246 128)⟩,⟨⟨(R u68 Z365 68),(R Z6334 u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u91 Z1389 91),(R u121 (R u117 Z2551 117) 121),Z3620⟩,⟨⟨(R Z650 u78 78),Z6889,(R Z650 u78 78),(R Z650 u78 78)⟩,(R u1 Z1663 1),(R u53 Z2761 53),Z3878⟩,⟨⟨(R u68 Z1016 68),Z7243,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u117 Z1917 117),(R u121 Z2979 121),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6054,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1224,(R u111 Z2232 111),Z3353⟩,⟨⟨(R u65 Z422 65),Z6430,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1436,(R u50 Z2667 50),Z3722⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z6934,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,Z1773,(R u53 Z2821 53),(R (R Z4772 u14 14) u78 78)⟩,⟨⟨Z1079,Z7353,Z1079,Z1079⟩,Z1974,(R u121 (R u91 Z3040 91) 121),Z5416⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6162,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,(R u121 Z1279 121),(R (R Z2294 u106 106) u112 112),Z3427⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z6526,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,Z1481,(R Z2715 u114 114),Z3782⟩,⟨⟨(R (R Z914 u66 66) u114 114),(R Z7023 u46 46),(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,Z1818,(R Z2883 u64 64),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1116,(R Z7475 u46 46),Z1116,Z1116⟩,(R u111 Z2018 111),Z3098,(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z6262,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,Z1337,(R (R Z2398 u78 78) u112 112),Z3548⟩,⟨⟨(R u68 Z580 68),Z6630,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1535,(R u117 Z2743 117),Z3837⟩,⟨⟨(R u4 Z980 4),Z7177,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u68 Z1859 68),(R u121 Z2930 121),(R (R Z4879 u14 14) u78 78)⟩,⟨⟨Z1146,(R Z7574 u46 46),Z1146,Z1146⟩,(R Z2078 u112 112),(R u128 Z3197 128),(R (R Z5649 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5994,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,(R Z7783 u46 46),Z1186,Z1186⟩,Z2189,(R u128 Z3295 128)⟩,⟨⟨(R u68 Z372 68),Z6358,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u91 Z1393 91),(R (R u50 (R Z2584 u49 49) 50) u58 58),Z3675⟩,⟨⟨(R u15 Z708 15),Z6905,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u65 Z1698 65),(R u117 Z2782 117),Z3882⟩,⟨⟨(R u53 Z1038 53),(R Z7261 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z1946 u46 46),(R u57 Z3002 57),Z5266⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6086 u46 46),(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1233 u96 96),Z2242,Z3373⟩,⟨⟨(R u65 Z430 65),Z6462,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1450,(R u50 Z2677 50),Z3738⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6941,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R Z1789 u3 3),(R u117 Z2835 117),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨Z1090,Z7423,Z1090,Z1090⟩,Z1984,(R (R Z3073 u58 58) u64 64),(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,Z6182,Z264,Z264⟩,Z1294,(R (R Z2319 u46 46) u47 47),Z3489⟩,⟨⟨(R u4 Z548 4),Z6550,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1496,(R u53 Z2724 53),Z3799⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z7077,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,(R u4 Z1828 4),(R u128 Z2896 128),(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1121,(R Z7484 u46 46),Z1121,Z1121⟩,Z2030,(R u57 (R u53 Z3122 53) 57),(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,(R Z6280 u46 46),Z334,Z334⟩,(R u91 Z1368 91),(R u111 Z2439 111),Z3583⟩,⟨⟨(R u68 Z587 68),Z6646,(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R Z1550 u78 78) u96 96),(R u117 Z2748 117),Z3858⟩,⟨⟨(R u4 Z987 4),Z7183,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u68 Z1864 68),(R u121 Z2936 121),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨Z1158,(R Z7601 u46 46),Z1158,Z1158⟩,Z2083,Z3203,Z5676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5814,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1165,(R Z7648 u46 46),Z1165,Z1165⟩,(R u121 Z2123 121),(R Z3233 u64 64)⟩,⟨⟨(R u4 Z345 4),Z6306,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u91 Z1374 91),(R (R u111 (R Z2451 u79 79) 111) u112 112),Z3594⟩,⟨⟨(R u15 Z615 15),(R Z6674 u46 46),(R u15 Z615 15),(R u15 Z615 15)⟩,(R u15 Z1569 15),(R u53 (R u50 Z2754 50) 53),Z3866⟩,⟨⟨(R u68 Z1004 68),Z7193,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u117 Z1903 117),(R u121 Z2941 121),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z6014 u46 46),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R Z1208 u32 32),(R Z7838 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2219,(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,⟨⟨Z387,Z6378,Z387,Z387⟩,(R Z1420 u32 32),Z2646,Z3694⟩,⟨⟨(R u15 Z717 15),Z6917,(R u15 Z717 15),(R u15 Z717 15)⟩,(R u50 (R u42 Z1726 42) 50),Z2806,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u117 Z1059 117),Z7298,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1961,(R u121 Z3027 121),(R (R Z5343 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6126,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2276,Z3412⟩,⟨⟨Z469,Z6486,Z469,Z469⟩,Z1472,Z2684,Z3759⟩,⟨⟨Z859,Z6973,Z859,Z859⟩,Z1805,(R u117 Z2846 117),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨Z1105,Z7444,Z1105,Z1105⟩,Z2007,(R u128 Z3085 128),Z5538⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z6214,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,Z1325,Z2328,Z3500⟩,⟨⟨(R u4 Z560 4),Z6582,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1505,(R u53 (R Z2736 u49 49) 53),Z3826⟩,⟨⟨(R u91 Z958 91),Z7123,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u4 Z1837 4),Z2904,(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z1127,(R Z7518 u46 46),Z1127,Z1127⟩,(R u48 Z2050 48),(R u121 (R u117 Z3149 117) 121),(R (R Z5630 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5962,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,Z7733,Z1176,Z1176⟩,(R Z2131 u106 106),(R u128 (R u111 Z3243 111) 128)⟩,⟨⟨(R u4 Z352 4),Z6322,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u91 Z1384 91),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),Z3601⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z6694 u46 46),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z1594,(R u53 (R u50 Z2758 50) 53),Z3875⟩,⟨⟨(R u68 Z1012 68),Z7200,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u117 Z1911 117),(R u121 Z2945 121),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6042,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1215,Z2224,Z3341⟩,⟨⟨(R u65 Z415 65),Z6402,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u91 Z1429 91),Z2661,Z3713⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z6926,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R (R (R Z1763 u66 66) u106 106) u114 114),(R u53 Z2810 53),(R (R Z4765 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z7305,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1971,(R u121 Z3037 121),Z5352⟩⟩,⟨⟨⟨Z225,Z6146,Z225,Z225⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2291 u106 106) u112 112),Z3418⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z6510,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,Z1476,Z2710,Z3776⟩,⟨⟨Z895,(R Z6997 u46 46),Z895,Z895⟩,(R Z1815 u67 67),Z2878,(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1113,(R Z7457 u46 46),Z1113,Z1113⟩,(R u111 Z2012 111),(R u128 Z3095 128),(R (R Z5595 u32 32) u96 96)⟩⟩,⟨⟨⟨Z311,Z6234,Z311,Z311⟩,Z1331,Z2382,Z3540⟩,⟨⟨(R u4 Z566 4),Z6610,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1526 u14 14) u32 32),(R u117 Z2740 117),Z3830⟩,⟨⟨(R u4 Z973 4),(R Z7168 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u68 Z1853 68),(R u57 Z2922 57),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨Z1134,(R Z7553 u46 46),Z1134,Z1134⟩,Z2068,(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z5645 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5978,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,(R Z7755 u46 46),Z1180,Z1180⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u68 Z366 68),Z6342,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u91 Z1390 91),(R u50 Z2576 50),Z3642⟩,⟨⟨(R Z651 u79 79),Z6892,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u65 Z1689 65),(R u53 Z2762 53),Z3879⟩,⟨⟨Z1023,Z7248,Z1023,Z1023⟩,Z1924,Z2999,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z6070,Z175,Z175⟩,(R Z1229 u96 96),(R u111 Z2233 111),Z3355⟩,⟨⟨(R u65 Z424 65),(R Z6434 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1446 u96 96),(R u50 Z2668 50),Z3733⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z6935,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,Z1782,(R u53 Z2822 53),(R (R Z4780 u14 14) u78 78)⟩,⟨⟨Z1084,Z7365,Z1084,Z1084⟩,Z1975,(R u121 (R u91 Z3041 91) 121),(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6170,(R Z251 u2 2),(R Z251 u2 2)⟩,(R u121 Z1280 121),Z2295,Z3428⟩,⟨⟨(R u91 Z535 91),Z6538,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1485,(R Z2716 u114 114),Z3787⟩,⟨⟨(R (R Z915 u66 66) u114 114),(R Z7027 u46 46),(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R u4 Z1822 4),(R u128 Z2890 128),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1117,Z7477,Z1117,Z1117⟩,(R u111 Z2021 111),Z3102,(R (R Z5606 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z6270,(R Z330 u67 67),(R Z330 u67 67)⟩,Z1338,(R (R Z2399 u78 78) u106 106),Z3550⟩,⟨⟨(R u68 Z581 68),Z6634,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1544,(R u117 Z2744 117),Z3840⟩,⟨⟨(R u4 Z982 4),Z7178,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u68 Z1860 68),(R u121 Z2932 121),(R (R Z4882 u14 14) u78 78)⟩,⟨⟨Z1153,Z7576,Z1153,Z1153⟩,(R Z2080 u112 112),(R u128 Z3198 128),(R (R Z5651 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5998,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),(R Z7787 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2198,(R u128 Z3301 128)⟩,⟨⟨(R u68 Z373 68),Z6362,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1394,(R (R u50 (R Z2585 u49 49) 50) u58 58),Z3677⟩,⟨⟨(R u15 Z710 15),Z6906,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u65 Z1700 65),(R u117 Z2783 117),Z3883⟩,⟨⟨(R u53 Z1043 53),(R Z7279 u46 46),(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R Z1948 u46 46),(R u57 Z3010 57),Z5281⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6094,(R u65 Z206 65),(R u65 Z206 65)⟩,(R Z1234 u96 96),(R u48 (R u42 Z2243 42) 48),Z3375⟩,⟨⟨(R u65 Z431 65),Z6470,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1453,(R u50 Z2679 50),Z3739⟩,⟨⟨(R u1 Z814 1),(R Z6942 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1793,(R u117 Z2836 117),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨Z1093,Z7425,Z1093,Z1093⟩,(R Z1998 u47 47),(R (R Z3074 u58 58) u64 64),(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z6186,Z270,Z270⟩,Z1299,(R Z2320 u46 46),Z3491⟩,⟨⟨(R u4 Z551 4),(R Z6556 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1497,(R u53 Z2725 53),Z3803⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z7083,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,(R u4 Z1831 4),(R u128 Z2899 128),(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1123,Z7501,Z1123,Z1123⟩,(R u48 Z2032 48),(R u57 (R u53 Z3123 53) 57),(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6286,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u91 Z1369 91),(R u111 Z2441 111),Z3585⟩,⟨⟨(R u68 Z589 68),Z6654,(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R Z1552 u78 78) u96 96),(R u117 Z2749 117),Z3859⟩,⟨⟨(R u4 Z989 4),(R Z7184 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u53 Z1874 53),(R u121 Z2937 121),(R (R Z4898 u14 14) u78 78)⟩,⟨⟨Z1160,Z7633,Z1160,Z1160⟩,(R u57 (R u42 Z2086 42) 57),Z3204,Z5679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1169,(R Z7656 u46 46),Z1169,Z1169⟩,(R u121 Z2125 121),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z346 4),Z6310,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u91 Z1375 91),(R (R u111 (R Z2452 u79 79) 111) u112 112),Z3595⟩,⟨⟨Z644,(R Z6675 u46 46),Z644,Z644⟩,(R u15 Z1573 15),(R u53 Z2755 53),Z3868⟩,⟨⟨(R u68 Z1006 68),Z7196,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u117 Z1905 117),(R u121 Z2942 121),Z5231⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6022,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1209,(R Z7844 u46 46),Z1209,Z1209⟩,(R u111 Z2220 111),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨(R u1 Z389 1),Z6382,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 Z1422 91),Z2647,Z3707⟩,⟨⟨(R u15 Z719 15),Z6920,(R u15 Z719 15),(R u15 Z719 15)⟩,(R u50 (R u42 Z1729 42) 50),(R u53 Z2807 53),(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨(R u117 Z1062 117),Z7301,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1965,(R u121 Z3028 121),(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6130,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u121 Z1268 121),Z2278,Z3413⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6494,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,Z1473,Z2691,Z3760⟩,⟨⟨Z864,Z6977,Z864,Z864⟩,Z1808,(R u117 Z2847 117),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1107,(R Z7449 u46 46),Z1107,Z1107⟩,(R u111 Z2008 111),(R u128 Z3089 128),Z5555⟩⟩,⟨⟨⟨Z281,(R Z6218 u46 46),Z281,Z281⟩,Z1326,(R u111 Z2334 111),Z3501⟩,⟨⟨(R u4 Z561 4),Z6594,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1507,(R u117 Z2737 117),Z3827⟩,⟨⟨(R u91 Z961 91),Z7140,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u4 Z1838 4),(R u128 Z2905 128),(R (R Z4854 u14 14) u78 78)⟩,⟨⟨Z1128,Z7520,Z1128,Z1128⟩,Z2053,Z3158,(R (R Z5631 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5966,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,(R Z7737 u46 46),Z1177,Z1177⟩,(R u42 Z2138 42),(R u128 Z3244 128)⟩,⟨⟨(R u4 Z353 4),Z6326,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u91 Z1386 91),(R u121 (R u117 Z2544 117) 121),Z3602⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z6844 u46 46),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,(R u91 Z1597 91),(R u53 (R u50 Z2759 50) 53),Z3876⟩,⟨⟨(R u68 Z1013 68),Z7229,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u117 Z1913 117),(R u121 Z2973 121),(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6046,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1218,(R u111 Z2226 111),Z3351⟩,⟨⟨(R u65 Z418 65),Z6418,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u91 Z1430 91),Z2665,Z3718⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6927,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R (R (R Z1764 u66 66) u106 106) u114 114),(R u53 Z2817 53),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),Z7334,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1972,(R u121 (R u91 Z3038 91) 121),Z5409⟩⟩,⟨⟨⟨Z228,Z6150,Z228,Z228⟩,(R u121 (R u91 Z1276 91) 121),(R Z2292 u106 106),Z3422⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z6514,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,Z1478,(R Z2713 u114 114),Z3778⟩,⟨⟨Z901,Z7004,Z901,Z901⟩,(R Z1816 u67 67),(R Z2880 u64 64),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1114,Z7459,Z1114,Z1114⟩,Z2013,(R u128 Z3096 128),(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨Z323,Z6238,Z323,Z323⟩,Z1335,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3546⟩,⟨⟨(R u68 Z574 68),(R Z6614 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1531,(R u117 Z2741 117),Z3833⟩,⟨⟨(R u4 Z976 4),Z7173,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u68 Z1854 68),(R u57 Z2928 57),(R (R Z4871 u14 14) u78 78)⟩,⟨⟨Z1135,(R Z7562 u46 46),Z1135,Z1135⟩,Z2072,(R (R Z3183 u46 46) u58 58),(R (R Z5646 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5982,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1181,(R Z7759 u46 46),Z1181,Z1181⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),(R u128 Z3291 128)⟩,⟨⟨(R u68 Z367 68),Z6350,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u91 Z1391 91),(R (R u50 (R Z2581 u49 49) 50) u58 58),Z3649⟩,⟨⟨(R u15 Z706 15),Z6901,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u65 Z1692 65),(R u53 Z2763 53),Z3880⟩,⟨⟨(R u53 Z1027 53),(R Z7253 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1937,(R u57 Z3000 57),Z5254⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6078,(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1230 u96 96),(R u111 Z2234 111),Z3357⟩,⟨⟨(R u65 Z427 65),Z6442,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1447,(R u50 Z2670 50),Z3735⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z6937,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,(R Z1787 u3 3),(R u117 Z2833 117),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z1087,(R Z7366 u46 46),Z1087,Z1087⟩,Z1976,Z3052,(R (R Z5512 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z6174,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,Z1288,(R (R Z2316 u46 46) u47 47),Z3430⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z6542,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1487,Z2717,Z3793⟩,⟨⟨Z917,Z7070,Z917,Z917⟩,(R u4 Z1825 4),(R u128 Z2893 128),(R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96)⟩,⟨⟨Z1119,(R Z7479 u46 46),Z1119,Z1119⟩,(R u111 Z2023 111),(R u57 (R u53 Z3110 53) 57),(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z6274,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,Z1339,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3581⟩,⟨⟨(R u68 Z583 68),(R Z6638 u46 46),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R Z1547 u78 78) u96 96),(R u117 Z2745 117),Z3841⟩,⟨⟨(R u4 Z984 4),Z7179,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u68 Z1862 68),(R u121 Z2933 121),(R (R Z4894 u14 14) u78 78)⟩,⟨⟨Z1155,Z7586,Z1155,Z1155⟩,(R Z2081 u112 112),(R u128 Z3199 128),(R (R Z5652 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z6002,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1205,(R Z7804 u46 46),Z1205,Z1205⟩,(R Z2210 u47 47),(R u128 (R Z3311 u112 112) 128)⟩,⟨⟨(R u68 Z377 68),Z6366,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R Z1415 u27 27) u32 32),Z2613,Z3684⟩,⟨⟨(R u15 Z711 15),Z6908,(R u15 Z711 15),(R u15 Z711 15)⟩,(R u65 Z1703 65),(R u117 Z2787 117),Z3884⟩,⟨⟨(R u117 Z1053 117),Z7295,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z1949 u46 46),(R u57 Z3011 57),Z5283⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6110,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1235,(R u42 Z2245 42),Z3376⟩,⟨⟨Z436,Z6474,Z436,Z436⟩,Z1469,(R u50 Z2680 50),Z3741⟩,⟨⟨(R u65 Z840 65),Z6947,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1796,(R u117 Z2843 117),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨Z1100,Z7429,Z1100,Z1100⟩,(R Z2001 u47 47),(R (R Z3075 u58 58) u64 64),(R (R Z5518 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6190,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1300,(R Z2321 u47 47),Z3493⟩,⟨⟨(R u4 Z554 4),Z6562,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1498,(R u53 Z2728 53),Z3806⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z7107,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,(R u4 Z1833 4),(R u128 Z2900 128),(R (R Z4844 u14 14) u78 78)⟩,⟨⟨Z1124,Z7502,Z1124,Z1124⟩,Z2033,(R u121 (R u117 Z3136 117) 121),(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6294,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u91 Z1370 91),(R u111 Z2444 111),Z3586⟩,⟨⟨(R u68 Z590 68),(R Z6658 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1553,(R u117 Z2750 117),Z3860⟩,⟨⟨(R u4 Z990 4),Z7190,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u53 Z1879 53),(R u121 Z2938 121),(R (R Z4899 u14 14) u78 78)⟩,⟨⟨Z1161,Z7634,Z1161,Z1161⟩,(R u57 (R u42 Z2089 42) 57),Z3209,Z5745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21491 ok21491)
