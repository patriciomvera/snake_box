import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s20159 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1117004865827602437) (lf 155659) (lf 155659)) (node (lf 1450153) (lf 1144027563506122796) (lf 1450153) (lf 1450153)) (node (lf 999920078253867210) (lf 1022439175700070488) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 999917870841004112) (lf 3162383) (lf 3162383))) (node (node (lf 24740957888523) (lf 95664222879772) (lf 24740957888523) (lf 24740957888523)) (node (lf 855786745484361882) (lf 1008908577555300404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510223393) (lf 882783597659455502) (lf 6510223393) (lf 6510223393)) (lf 3473749)) (node (node (lf 3825475609) (lf 14630469676) (lf 3825475609) (lf 3825475609)) (node (lf 14564270277) (lf 9371864826031473524794) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 891817189756682302) (lf 7449927759) (lf 7449927759)) (lf 1089564)) (node (node (lf 127005875298467) (lf 15033172052) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933443) (lf 9371954915616207143002) (lf 5704933443) (lf 5704933443)) (node (lf 16712130775) (lf 8191201133424225517600) (lf 16712130775) (lf 16712130775)) (lf 136348502523948))) (node (node (node (lf 1597603) (lf 8926298196) (lf 1597603) (lf 1597603)) (node (lf 93091568025198314593337380) (lf 1144050653250650156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890977997) (lf 999880490532716556) (lf 123709890977997) (lf 123709890977997)) (lf 3211553)) (node (node (lf 927837190414786694) (lf 981884780365135900) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 17114325175) (lf 1035941170838618164) (lf 17114325175) (lf 17114325175)) (node (lf 57731139018789) (lf 846761402273595418) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 50031738724379) (lf 12482723892) (lf 50031738724379) (lf 50031738724379)) (node (lf 14698504387) (lf 8265069198701746569292) (lf 14698504387) (lf 14698504387)) (node (lf 1949928) (lf 1044957169273602142) (lf 1949928) (lf 1949928)) (lf 8926167068)) (node (node (lf 11342766245) (lf 139653010145376) (lf 11342766245) (lf 11342766245)) (node (lf 48934106488855) (lf 1022424877082640398) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 7010510435711887654948) (lf 136905775456473) (lf 136905775456473)) (lf 1144009971790233646))) (node (node (node (lf 1630343) (lf 139646903238756) (lf 1630343) (lf 1630343)) (node (lf 135802505322647) (lf 9150404811357684154414) (lf 135802505322647) (lf 135802505322647)) (node (lf 12913153249393756520526) (lf 7969714092754625363980) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3309873)) (node (node (lf 10805715085) (lf 1008919572671741980) (lf 10805715085) (lf 10805715085)) (node (lf 104465954111648) (lf 123152013983796) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500755045) (lf 999887088139354144) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 51129505521677) (lf 12214632502) (lf 51129505521677) (lf 51129505521677)) (node (lf 112713566560397) (lf 8265105228598277226574) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 8117288053041151606810) (lf 2023669) (lf 2023669)) (lf 13825531982)) (node (node (lf 12550758563) (lf 1116988373152940076) (lf 12550758563) (lf 12550758563)) (node (lf 9076798001593970114710) (lf 124805307826208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1999036) (lf 7010591501604692099110) (lf 1999036) (lf 1999036)) (lf 139646903238708))) (node (node (node (lf 1646745) (lf 15435874332) (lf 1646745) (lf 1646745)) (node (lf 16711622825) (lf 1144009971320258606) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 972854491232206860) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 10000416900) (lf 1144034160575987740) (lf 10000416900) (lf 10000416900)) (node (lf 127008023044291) (lf 1144014369366638646) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 855780696156258352) (lf 811083) (lf 811083)) (lf 3539321)) (node (node (lf 87650737709102135901454371) (lf 119860458373196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 113813078204559) (lf 1144037459110920276) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852564533) (lf 8117540254620284813338) (lf 7852564533) (lf 7852564533)) (lf 112155286667269)) (node (node (lf 91277957943850287122169870) (lf 918836583665713196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1117012018962432152) (lf 1022424880169648188) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195139) (lf 972878680488017976) (lf 3195139) (lf 3195139)) (lf 1008908577555300357)))) (node (node (node (node (lf 1138821) (lf 1144026463994478599) (lf 1138821) (lf 1138821)) (node (lf 3959857203) (lf 136347495596076) (lf 3959857203) (lf 3959857203)) (node (lf 999919527894007962) (lf 693635715870965772) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211543)) (node (node (lf 81000834017446539126980612) (lf 113254932578332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33539064438813) (lf 927853678659469364) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 738672812193251350) (lf 123709890961569) (lf 123709890961569)) (lf 3490135)) (node (node (lf 10805780631) (lf 17046683692) (lf 10805780631) (lf 10805780631)) (node (lf 5302231115) (lf 9150512904345811009594) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 999903580813770814) (lf 7449731119) (lf 7449731119)) (lf 95666437472284)) (node (node (lf 8486322021408760414342) (lf 119861129461846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134467) (lf 9371981937213971415130) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 8191210140623480274976) (lf 17114783927) (lf 17114783927)) (lf 837765197128482862))) (node (node (node (lf 565253) (lf 981902375437156438) (lf 565253) (lf 565253)) (node (lf 1499191) (lf 927837185984856110) (lf 1499191) (lf 1499191)) (node (lf 123160135155916) (lf 5903651734897633214476) (lf 123160135155916) (lf 123160135155916)) (lf 3227943)) (node (node (lf 2214731791) (lf 1144014369366392860) (lf 2214731791) (lf 2214731791)) (node (lf 12819341497) (lf 123151745450036) (lf 12819341497) (lf 12819341497)) (node (lf 65427989127207) (lf 990876590349713434) (lf 65427989127207) (lf 65427989127207)) (lf 3424613)) (node (node (lf 102264984453258) (lf 14362001460) (lf 102264984453258) (lf 102264984453258)) (node (lf 44535388921869) (lf 981896875664425036) (lf 44535388921869) (lf 44535388921869)) (node (lf 1900720) (lf 7010483406417541988374) (lf 1900720) (lf 1900720)) (lf 8926298140)) (node (node (lf 11879653541) (lf 136354877866086) (lf 11879653541) (lf 11879653541)) (node (lf 122610110882003) (lf 124805576818724) (lf 122610110882003) (lf 122610110882003)) (node (lf 136904835801273) (lf 8117396144929766834212) (lf 136904835801273) (lf 136904835801273)) (lf 112155286732805))) (node (node (node (lf 1187975) (lf 360476) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 8264979110216524578862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162959) (lf 7231862344203410636812) (lf 123710025162959) (lf 123710025162959)) (lf 3506485)) (node (node (lf 1812127763) (lf 119852807913500) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 139646433263668) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 846766899831734308) (lf 16712016103) (lf 16712016103)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 113262180548666) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112713499443340) (lf 8486484171881704013902) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023651) (lf 7010510430214329516058) (lf 2023651) (lf 2023651)) (lf 15435874309)) (node (node (lf 26941055082509) (lf 113254932578348) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 1022418281489170468) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523735103) (lf 8191210143922015158310) (lf 8523735103) (lf 8523735103)) (lf 1008906378532012039))) (node (node (node (lf 1812045835) (lf 3490021404) (lf 1812045835) (lf 1812045835)) (node (lf 94905178124558541550665770) (lf 918834384642424884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338137) (lf 738671712278970382) (lf 6510338137) (lf 6510338137)) (lf 3547567)) (node (node (lf 10256777027746147745798) (lf 126450683117596) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8486466157489772093574) (lf 8265123229802647207990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 855785094202769464) (lf 1958115) (lf 1958115)) (lf 3359103)) (node (node (lf 12013887651) (lf 136353133035596) (lf 12013887651) (lf 12013887651)) (node (lf 1071970524325265550) (lf 1144050653250650196) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523817079) (lf 7010510433512864399392) (lf 8523817079) (lf 8523817079)) (lf 113254932512775)) (node (node (lf 97318524477583) (lf 1008908577555300396) (lf 97318524477583) (lf 97318524477583)) (node (lf 52233044189211) (lf 1022435875420307518) (lf 52233044189211) (lf 52233044189211)) (node (lf 3482023) (lf 7305793463174249873470) (lf 3482023) (lf 3482023)) (lf 102261292744711)))) (node (node (node (node (lf 1138823) (lf 1144027563976278094) (lf 1138823) (lf 1138823)) (node (lf 12550856883) (lf 1008926169741606956) (lf 12550856883) (lf 12550856883)) (node (lf 53332555816989) (lf 792714907673296908) (lf 53332555816989) (lf 53332555816989)) (lf 3326231)) (node (node (lf 112159850864772) (lf 123151745187868) (lf 112159850864772) (lf 112159850864772)) (node (lf 34638576148527) (lf 1008918473160097844) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709958062240) (lf 855766402505097238) (lf 123709958062240) (lf 123709958062240)) (lf 3342681)) (node (node (lf 12416393365) (lf 112161863598126) (lf 12416393365) (lf 12416393365)) (node (lf 99739700883462732043010058) (lf 8265105217603160948794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958063) (lf 999906879348654148) (lf 1958063) (lf 1958063)) (lf 9060122652)) (node (node (lf 3288670247) (lf 139652339056726) (lf 3288670247) (lf 3288670247)) (node (lf 981902380672499858) (lf 1144050653250650212) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 891800692518862880) (lf 2039929) (lf 2039929)) (lf 95666572001326))) (node (node (node (lf 1613957) (lf 1008926169741606917) (lf 1613957) (lf 1613957)) (node (lf 34638307581975) (lf 1035923578652360750) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 8117261023746805940236) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 3288473613) (lf 112155823800348) (lf 3288473613) (lf 3288473613)) (node (lf 12819308705) (lf 139646433132596) (lf 12819308705) (lf 12819308705)) (node (lf 108202919607636519910162470) (lf 747685509006147616) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3359079)) (node (node (lf 981886983751221386) (lf 16643981364) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 51132458639373) (lf 8486511192379956658252) (lf 51132458639373) (lf 51132458639373)) (node (lf 958515) (lf 6936804516513626652694) (lf 958515) (lf 958515)) (lf 1089580)) (node (node (lf 15637881001) (lf 819750793317302316) (lf 15637881001) (lf 15637881001)) (node (lf 122610110881943) (lf 122055723606110) (lf 122610110881943) (lf 122610110881943)) (node (lf 9187586568371679461560) (lf 8191210142822503530532) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 8926167092))) (node (node (node (lf 1187973) (lf 12482723868) (lf 1187973) (lf 1187973)) (node (lf 66524279136309) (lf 9371864819434403758126) (lf 66524279136309) (lf 66524279136309)) (node (lf 140202699612375) (lf 792710505600253964) (lf 140202699612375) (lf 140202699612375)) (lf 3424567)) (node (node (lf 14161191059) (lf 981902372551442460) (lf 14161191059) (lf 14161191059)) (node (lf 918844288368394372) (lf 837769592960401462) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1117020816129196200) (lf 972867689398337572) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473779)) (node (node (lf 1297054836503805968) (lf 123157785346106) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1695823) (lf 1035941170838798414) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 8117396139432208695322) (lf 1859763) (lf 1859763)) (lf 95666437472300)) (node (node (lf 90673421238059478307651620) (lf 123151745187884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709622509769) (lf 1022421580158320678) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204243271870) (lf 8191210149419573297200) (lf 140204243271870) (lf 140204243271870)) (lf 918836583665713157))) (node (node (node (lf 11476770955) (lf 5637505052) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124557991190806554) (lf 981884780365135924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338081) (lf 990873291412176910) (lf 6510338081) (lf 6510338081)) (lf 3457357)) (node (node (lf 819738705199775878) (lf 11677319212) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5973286983) (lf 8486511180285328752694) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 999900282278887480) (lf 1859755) (lf 1859755)) (lf 3473791)) (node (node (lf 92370051022980) (lf 119860592590926) (lf 92370051022980) (lf 92370051022980)) (node (lf 12396644407632502292552) (lf 1008923970986836054) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523800679) (lf 7010591498306157215776) (lf 8523800679) (lf 8523800679)) (lf 119852807585797)) (node (node (lf 7010555477762724118670) (lf 981896874993221676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 104576584816600607743361050) (lf 124807723745348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 972881979022901310) (lf 3211529) (lf 3211529)) (lf 112155823800325)))) (node (node (node (node (lf 1335435) (lf 123151745449989) (lf 1335435) (lf 1335435)) (node (lf 12550824083) (lf 1035951066443415596) (lf 12550824083) (lf 12550824083)) (node (lf 53332555767885) (lf 882786900220870668) (lf 53332555767885) (lf 53332555767885)) (lf 3440925)) (node (node (lf 113811198713999) (lf 139646432870428) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325111) (lf 113255335444532) (lf 12819325111) (lf 12819325111)) (node (lf 811043) (lf 720660612706992154) (lf 811043) (lf 811043)) (lf 3473755)) (node (node (lf 14564139161) (lf 11677761582) (lf 14564139161) (lf 14564139161)) (node (lf 13758980235) (lf 9371954898024021098554) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 990910675210174552) (lf 17114718415) (lf 17114718415)) (lf 112155286536197)) (node (node (lf 7046766629) (lf 139652607492186) (lf 7046766629) (lf 7046766629)) (node (lf 12544308438262509879364) (lf 1022405085738827788) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121032793) (lf 8117540257918819696672) (lf 8121032793) (lf 8121032793)) (lf 95666437914670))) (node (node (node (lf 581639) (lf 1144034161046044762) (lf 581639) (lf 581639)) (node (lf 101717107957911) (lf 8043600166933097791534) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909938767) (lf 6936696424625011425292) (lf 52232909938767) (lf 52232909938767)) (lf 3457327)) (node (node (lf 5436219409) (lf 1117004865827602460) (lf 5436219409) (lf 5436219409)) (node (lf 12685025441) (lf 119853479051316) (lf 12685025441) (lf 12685025441)) (node (lf 9076870068535266394310) (lf 855771900063236128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309929)) (node (node (lf 33537051025421) (lf 113261912113206) (lf 33537051025421) (lf 33537051025421)) (node (lf 100344827939109294114947084) (lf 9372062994310682837068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 6789122479731647971354) (lf 811091) (lf 811091)) (lf 1105972)) (node (node (lf 3959808043) (lf 95663149137964) (lf 3959808043) (lf 3959808043)) (node (lf 135804653068439) (lf 1022439171270885398) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007707) (lf 8191246171619522560036) (lf 1007707) (lf 1007707)) (lf 6711312389))) (node (node (node (lf 1253521) (lf 14362001436) (lf 1253521) (lf 1253521)) (node (lf 12416639145) (lf 981880382990008366) (lf 12416639145) (lf 12416639145)) (node (lf 1144037465621479638) (lf 7969840193544191967244) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326265)) (node (node (lf 12013756563) (lf 1144031961552699420) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 9371864823832450269238) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 846767999343362086) (lf 892971) (lf 892971)) (lf 3408249)) (node (node (lf 1297089471455625232) (lf 139650460008506) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 52232238784527) (lf 1144031961552699476) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121131109) (lf 8117459189826991996954) (lf 8121131109) (lf 8121131109)) (lf 100064618266668)) (node (node (lf 1433647) (lf 918834384642424876) (lf 1433647) (lf 1433647)) (node (lf 136904298930329) (lf 846777891659677752) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523817057) (lf 855785089639366712) (lf 8523817057) (lf 8523817057)) (lf 102260219002885))) (node (node (node (lf 13624270987) (lf 6711246876) (lf 13624270987) (lf 13624270987)) (node (lf 855787295844221098) (lf 1144014369366392884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321697) (lf 8117261024846317568014) (lf 6510321697) (lf 6510321697)) (lf 3260753)) (node (node (lf 1253401) (lf 13690830892) (lf 1253401) (lf 1253401)) (node (lf 5973352521) (lf 9371981917422762115126) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 972880883537870908) (lf 7315693613) (lf 7315693613)) (lf 3244417)) (node (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502259728) (lf 1144031961552814166) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 8191183119025716002848) (lf 7986798647) (lf 7986798647)) (lf 126450682658823)) (node (node (lf 1450033) (lf 1144026463994478636) (lf 1450033) (lf 1450033)) (node (lf 122610379350171) (lf 1044959921273897028) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 891820483728162884) (lf 3326217) (lf 3326217)) (lf 981896877879017548))))) (node (node (node (node (node (lf 286731) (lf 1117004866700378188) (lf 286731) (lf 286731)) (node (lf 1450129) (lf 119852807913516) (lf 1450129) (lf 1450129)) (node (lf 999920078253867162) (lf 5903597691702104670220) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 8191345279398627213400) (lf 3244303) (lf 3244303))) (node (node (lf 42333143965709) (lf 1144009971319816220) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548349) (lf 102261292744756) (lf 1548349) (lf 1548349)) (node (lf 123710025212121) (lf 8191237152325639897102) (lf 123710025212121) (lf 123710025212121)) (lf 3490133)) (node (node (lf 5972959257) (lf 15033172012) (lf 5972959257) (lf 5972959257)) (node (lf 15638012101) (lf 8043708259921224646714) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 104463537406014) (lf 7449927727) (lf 7449927727)) (lf 1105948)) (node (node (lf 127005875364007) (lf 819284) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704933395) (lf 1035947767908565082) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 7231979448788838760480) (lf 16712130743) (lf 16712130743)) (lf 139646903238700))) (node (node (node (lf 7158066364012550996100) (lf 136347495596037) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716799950966136882) (lf 819750793317351470) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101305051) (lf 1044916486806503436) (lf 15101305051) (lf 15101305051)) (lf 3244321)) (node (node (lf 927837190347636870) (lf 1008906378532012060) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 17114325167) (lf 1144027563506122804) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 855768601528352794) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 50031738707987) (lf 13690830900) (lf 50031738707987) (lf 50031738707987)) (node (lf 14698504331) (lf 112156897607756) (lf 14698504331) (lf 14698504331)) (node (lf 15973810352) (lf 6125012669280108625942) (lf 15973810352) (lf 15973810352)) (lf 119852807454725)) (node (node (lf 11879653543) (lf 15435874404) (lf 11879653543) (lf 11879653543)) (node (lf 52232641372183) (lf 124804099866638) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456441) (lf 8191102056431446442020) (lf 136905775456441) (lf 136905775456441)) (lf 100064484048948))) (node (node (node (lf 204817) (lf 139647037456484) (lf 204817) (lf 204817)) (node (lf 7010591510958326464662) (lf 7527109347266800336942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195735) (lf 8117288045344570212364) (lf 123710025195735) (lf 123710025195735)) (lf 3375413)) (node (node (lf 11879456909) (lf 113256409186332) (lf 11879456909) (lf 11879456909)) (node (lf 103366442483872) (lf 1035951066443415604) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500738633) (lf 1044923084413141024) (lf 66527500738633) (lf 66527500738633)) (lf 3506539)) (node (node (lf 51131384602653) (lf 136351656640566) (lf 51131384602653) (lf 51131384602653)) (node (lf 121509793849485) (lf 9371909873022863589454) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 8191075029336124031002) (lf 2007267) (lf 2007267)) (lf 1089620)) (node (node (lf 12550758539) (lf 1144009971319816236) (lf 12550758539) (lf 12550758539)) (node (lf 1777753) (lf 1022435873407041568) (lf 1777753) (lf 1777753)) (node (lf 1802428) (lf 8191183122324250886182) (lf 1802428) (lf 1802428)) (lf 927841587722567734))) (node (node (node (lf 1646761) (lf 16643981340) (lf 1646761) (lf 1646761)) (node (lf 16711622809) (lf 9371981913024715604014) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 8117540246923703418892) (lf 53332690051153) (lf 53332690051153)) (lf 3506491)) (node (node (lf 10201768068) (lf 123152013983772) (lf 10201768068) (lf 10201768068)) (node (lf 127008023109831) (lf 8265105215404137693238) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 990888684977618992) (lf 811051) (lf 811051)) (lf 3187075)) (node (node (lf 11208532131) (lf 123158993305676) (lf 11208532131) (lf 11208532131)) (node (lf 131405532684431) (lf 126450683117652) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 8560262112390119358490) (lf 7852433461) (lf 7852433461)) (lf 112159112134700)) (node (node (lf 91277957943849737030778894) (lf 927843783054671916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9150593986187843141784) (lf 1022424880303865918) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227907) (lf 8560280143281303289912) (lf 3227907) (lf 3227907)) (lf 1008908580038639674)))) (node (node (node (node (lf 1204357) (lf 113258623828046) (lf 1204357) (lf 1204357)) (node (lf 3557187619) (lf 139646433132588) (lf 3557187619) (lf 3557187619)) (node (lf 1810525) (lf 720657313635237900) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 79174300680324) (lf 5637570588) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661785629) (lf 112155823800372) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709958095064) (lf 747680011448008726) (lf 123709958095064) (lf 123709958095064)) (lf 3178841)) (node (node (lf 12416393367) (lf 11677368366) (lf 12416393367) (lf 12416393367)) (node (lf 6107537483) (lf 9371873833230728282170) (lf 6107537483) (lf 6107537483)) (node (lf 1958119) (lf 1044939577087557694) (lf 1958119) (lf 1958119)) (lf 95666571690012)) (node (node (lf 8486322024707362447494) (lf 123159664394326) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14430134419) (lf 9372063002007264231514) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7305793446681575456800) (lf 16577781975) (lf 16577781975)) (lf 918829990421299246))) (node (node (node (lf 1155205) (lf 117656670470230) (lf 1155205) (lf 1155205)) (node (lf 34638441930791) (lf 95663149187118) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 6789095450437302304780) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 3288473615) (lf 1008908577555300380) (lf 3288473615) (lf 3288473615)) (node (lf 12819341489) (lf 6711574580) (lf 12819341489) (lf 12819341489)) (node (lf 57731273252903) (lf 999883789604470810) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 119857170497674) (lf 14630469684) (lf 119857170497674) (lf 119857170497674)) (node (lf 51132727140421) (lf 9150566957436944203852) (lf 51132727140421) (lf 51132727140421)) (node (lf 974965) (lf 8191093041535610290198) (lf 974965) (lf 974965)) (lf 136347495137285)) (node (node (lf 12416524453) (lf 139653412798566) (lf 12416524453) (lf 12416524453)) (node (lf 119311441748119) (lf 103364025933884) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521933528) (lf 8191183121224739258404) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 112159112134708))) (node (node (node (lf 1253511) (lf 11677319196) (lf 1253511) (lf 1253511)) (node (lf 9076653869361651826838) (lf 837765194913890350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 8117306059743079727116) (lf 140202833862871) (lf 140202833862871)) (lf 3522869)) (node (node (lf 10134659219) (lf 123151745450012) (lf 10134659219) (lf 10134659219)) (node (lf 55531042021443) (lf 1144040757645852724) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257865) (lf 855774099086491684) (lf 15638257865) (lf 15638257865)) (lf 3359091)) (node (node (lf 10478164998020038606860) (lf 12482936890) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 120960038027404) (lf 9371927887421373104206) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023635) (lf 8191147086930162090010) (lf 2023635) (lf 2023635)) (lf 16644104312)) (node (node (lf 33538124849165) (lf 5637570604) (lf 33538124849165) (lf 33538124849165)) (node (lf 66526963769429) (lf 1022421580024102948) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523604031) (lf 8560145025396877279270) (lf 8523604031) (lf 8523604031)) (lf 100064484425782))) (node (node (node (lf 1812062219) (lf 100059182366748) (lf 1812062219) (lf 1812062219)) (node (lf 94905178124558541550665754) (lf 927841584031383604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018337) (lf 747678911533727758) (lf 53332690018337) (lf 53332690018337)) (lf 3244363)) (node (node (lf 10256777044238889312262) (lf 136347495727132) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8486466157489704943750) (lf 981884781036519478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 101165002522680) (lf 1958091) (lf 1958091)) (lf 3383707)) (node (node (lf 29140078338083) (lf 139651667968076) (lf 29140078338083) (lf 29140078338083)) (node (lf 1071978770998050958) (lf 8265123247394833252438) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147495) (lf 792721500716531744) (lf 8121147495) (lf 8121147495)) (lf 5637505029)) (node (node (lf 131403519221903) (lf 1116994970222805036) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584825608357357961290) (lf 999903577525436478) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 7969876249829001691198) (lf 3514795) (lf 3514795)) (lf 1116994970222804997)))) (node (node (node (node (lf 1204359) (lf 117653516222469) (lf 1204359) (lf 1204359)) (node (lf 12282388643) (lf 1117012562409111596) (lf 12282388643) (lf 12282388643)) (node (lf 51133398294605) (lf 828743704692326412) (lf 51133398294605) (lf 51133398294605)) (lf 3244315)) (node (node (lf 1171471) (lf 6711312412) (lf 1171471) (lf 1171471)) (node (lf 69823216705591) (lf 112156897542196) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709823844512) (lf 972859992816943126) (lf 123709823844512) (lf 123709823844512)) (lf 3359067)) (node (node (lf 14563877013) (lf 11677630510) (lf 14563877013) (lf 14563877013)) (node (lf 13893214411) (lf 981886980059775034) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 999907978860281926) (lf 17114718439) (lf 17114718439)) (lf 100064484048924)) (node (node (lf 3825541159) (lf 123159932829786) (lf 3825541159) (lf 3825541159)) (node (lf 102762974726248130400632900) (lf 9372063008604333998182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147481) (lf 972865486348484640) (lf 8121147481) (lf 8121147481)) (lf 963865986695086126))) (node (node (node (lf 122887) (lf 119853479051269) (lf 122887) (lf 122887)) (node (lf 65425170161703) (lf 1116988373152989230) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332690001999) (lf 6125039685380314759180) (lf 53332690001999) (lf 53332690001999)) (lf 3506477)) (node (node (lf 5435957261) (lf 963882476215304220) (lf 5435957261) (lf 5435957261)) (node (lf 12819243169) (lf 1008923970718318644) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563297027211302) (lf 792721505279934496) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408231)) (node (node (lf 18143888236557) (lf 17046683700) (lf 18143888236557) (lf 18143888236557)) (node (lf 59929625468941) (lf 9371954907919625748556) (lf 59929625468941) (lf 59929625468941)) (node (lf 974947) (lf 8191183113528157863958) (lf 974947) (lf 974947)) (lf 1105964)) (node (node (lf 1400875) (lf 837765192095219756) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531562716496056) (lf 882795692287361060) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 119852807651333))) (node (node (node (lf 1253509) (lf 13690830876) (lf 1253509) (lf 1253509)) (node (lf 66524279119897) (lf 8265069182209072152622) (lf 66524279119897) (lf 66524279119897)) (node (lf 140202699612367) (lf 8191147079233580695564) (lf 140202699612367) (lf 140202699612367)) (lf 3473719)) (node (node (lf 10403111059) (lf 1008923970718318620) (lf 10403111059) (lf 10403111059)) (node (lf 109964384813188) (lf 9150422830154240180278) (lf 109964384813188) (lf 109964384813188)) (node (lf 893027) (lf 990882087907852324) (lf 893027) (lf 893027)) (lf 3506547)) (node (node (lf 10625756950164750401552) (lf 12483067962) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 44535523139599) (lf 1144027563506303054) (lf 44535523139599) (lf 44535523139599)) (node (lf 1728691) (lf 8191183115727181119514) (lf 1728691) (lf 1728691)) (lf 95666571690028)) (node (node (lf 90673421238059478307651596) (lf 126450682724396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 136904298930391) (lf 1022424878693253158) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243140798) (lf 8191246178216592326704) (lf 140204243140798) (lf 140204243140798)) (lf 918836587491065914))) (node (node (node (lf 13624254603) (lf 117653515894812) (lf 13624254603) (lf 13624254603)) (node (lf 105016045559963) (lf 1008906378532012084) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321753) (lf 6124994650483552600078) (lf 6510321753) (lf 6510321753)) (lf 3490125)) (node (node (lf 963853893275631750) (lf 426028) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5436416069) (lf 9371954895824997842998) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 855787293226025020) (lf 1663147) (lf 1663147)) (lf 3506559)) (node (node (lf 92370051022980) (lf 123159127523406) (lf 92370051022980) (lf 92370051022980)) (node (lf 101553310987325458780586000) (lf 8486511197877514797142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 828750297735561248) (lf 8523800663) (lf 8523800663)) (lf 123151745122309)) (node (node (lf 8781505959783715651750) (lf 1008918473160097836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825607806998102042) (lf 1022435875822960708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227913) (lf 8191327250706466537534) (lf 3227913) (lf 3227913)) (lf 112159112200268)))) (node (node (node (node (lf 1597579) (lf 123154228576340) (lf 1597579) (lf 1597579)) (node (lf 837769598262853778) (lf 1144037459110920236) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555767837) (lf 81373256351756) (lf 53332555767837) (lf 53332555767837)) (lf 3490077)) (node (node (lf 783705509597364358) (lf 918834384642424860) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819325103) (lf 981897974504865844) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 747682210471264282) (lf 1892579) (lf 1892579)) (lf 3490139)) (node (node (lf 1269787) (lf 136351119769646) (lf 1269787) (lf 1269787)) (node (lf 13893198019) (lf 1116994970223149114) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 999917874464931928) (lf 17114718383) (lf 17114718383)) (lf 112159112134684)) (node (node (lf 3825606697) (lf 15033204832) (lf 3825606697) (lf 3825606697)) (node (lf 12544308438262711230532) (lf 1022424876948422668) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8121032761) (lf 8191327234213792120864) (lf 8121032761) (lf 8121032761)) (lf 1035923580733145134))) (node (node (node (lf 1171591) (lf 1117015861816655968) (lf 1171591) (lf 1171591)) (node (lf 135802102669463) (lf 8264961095818015064110) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451415) (lf 7231844329804901122060) (lf 69825364451415) (lf 69825364451415)) (lf 3211569)) (node (node (lf 9731956877) (lf 1144026463994478620) (lf 9731956877) (lf 9731956877)) (node (lf 12416589985) (lf 1035947767908483124) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394278) (lf 87970862989344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083)) (node (node (lf 51129237069837) (lf 12214501430) (lf 51129237069837) (lf 51129237069837)) (node (lf 100344827939107644646129676) (lf 113256409235534) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 6936696432321592819738) (lf 811059) (lf 811059)) (lf 12214919222)) (node (node (lf 11745452195) (lf 963865983540641836) (lf 11745452195) (lf 11745452195)) (node (lf 9076798002144061571270) (lf 1022424877887946778) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 999889283538616356) (lf 1007675) (lf 1007675)) (lf 8926298164))) (node (node (node (lf 1384593) (lf 14630469660) (lf 1384593) (lf 1384593)) (node (lf 12416639129) (lf 9371927869829187059758) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465621479630) (lf 8117414146134136815628) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 1008926169741606940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687948871) (lf 9371873831031705026614) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 855775198598119462) (lf 909411) (lf 909411)) (lf 3424633)) (node (node (lf 15100813465) (lf 113263388508236) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 119853479051348) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131093) (lf 972862187813601306) (lf 8121131093) (lf 8121131093)) (lf 102258474057733)) (node (node (lf 34637904994343) (lf 1008906378532012076) (lf 34637904994343) (lf 34637904994343)) (node (lf 1117015867454570696) (lf 855785090914435128) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 211114689232992) (lf 8560145035292481929272) (lf 211114689232992) (lf 211114689232992)) (lf 102263507550266))) (node (node (node (lf 11476885643) (lf 126450682658844) (lf 11476885643) (lf 11476885643)) (node (lf 855787295844221082) (lf 927843783054671924) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510288977) (lf 6493974567954688507918) (lf 6510288977) (lf 6510288977)) (lf 3342673)) (node (node (lf 2214797335) (lf 13825065004) (lf 2214797335) (lf 2214797335)) (node (lf 13490512069) (lf 9372062982216054931510) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 990895282047385660) (lf 7315497005) (lf 7315497005)) (lf 3277185)) (node (node (lf 56628540203047) (lf 139651802185806) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 846764696245076000) (lf 7986667575) (lf 7986667575)) (lf 126452897726508)) (node (node (lf 1369121227842846736) (lf 113255335444524) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510733439131) (lf 124809065988176) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 8191246189211708604484) (lf 3195149) (lf 3195149)) (lf 1008918473160097797))))) (node (node (node (node (node (lf 286739) (lf 1144026463994478597) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 123151745450028) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 6493893502061884063756) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687)) (node (node (lf 42334217805837) (lf 100059182432284) (lf 42334217805837) (lf 42334217805837)) (node (lf 33539064504365) (lf 1116994970222805044) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 8117459183229922230286) (lf 123710025212065) (lf 123710025212065)) (lf 3539285)) (node (node (lf 5973155865) (lf 819244) (lf 5973155865) (lf 5973155865)) (node (lf 15638143177) (lf 8265069188806141919290) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 972881983049498686) (lf 8523735119) (lf 8523735119)) (lf 2953019397)) (node (node (lf 6715398561535624495238) (lf 16643981396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6107619411) (lf 1117012562409193562) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 855771895499833376) (lf 17114783975) (lf 17114783975)) (lf 139647037456428))) (node (node (node (lf 106501) (lf 136348368306260) (lf 106501) (lf 106501)) (node (lf 11363716799950764785700) (lf 837765192095268910) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14832853197) (lf 6124994649384040972300) (lf 14832853197) (lf 14832853197)) (lf 3277089)) (node (node (lf 1187857) (lf 100062269456412) (lf 1187857) (lf 1187857)) (node (lf 105015911309487) (lf 117653516222516) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076773038304280612) (lf 84672328106010) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375461)) (node (node (lf 10404368996933625331722) (lf 13825065012) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8043708269824413548682) (lf 1144026463994544204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973810352) (lf 7010456384819777716246) (lf 15973810352) (lf 15973810352)) (lf 119855693643804)) (node (node (lf 12416524455) (lf 16643981412) (lf 12416524455) (lf 12416524455)) (node (lf 103367511432038939215151126) (lf 124804905730074) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 8191147092427720228900) (lf 136905641238745) (lf 136905641238745)) (lf 102258474123269))) (node (node (node (lf 598033) (lf 1144040758115811430) (lf 598033) (lf 598033)) (node (lf 9076653869361651925158) (lf 7600896323561772761134) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195727) (lf 8560009903114404757516) (lf 123710025195727) (lf 123710025195727)) (lf 3424565)) (node (node (lf 11879587985) (lf 1144027563506122780) (lf 11879587985) (lf 11879587985)) (node (lf 13356277955) (lf 1144037459110920244) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 747687708029403172) (lf 66527500738601) (lf 66527500738601)) (lf 3539307)) (node (node (lf 51131384569869) (lf 139650191573046) (lf 51131384569869) (lf 51131384569869)) (node (lf 121509793800333) (lf 8265123242996786741326) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 6936714446720102334490) (lf 2007251) (lf 2007251)) (lf 14630838362)) (node (node (lf 837765199679471754) (lf 100059182432300) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53332287348821) (lf 1022439171941974048) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 7010609516003201613862) (lf 2089087) (lf 2089087)) (lf 100064484294710))) (node (node (node (lf 7379454317793767374980) (lf 17046683676) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1116994424628641944) (lf 9372062977818008420398) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510338141) (lf 8560262104693537964044) (lf 6510338141) (lf 6510338141)) (lf 3522875)) (node (node (lf 1237015) (lf 1035951066443415580) (lf 1237015) (lf 1237015)) (node (lf 8486430125394151096454) (lf 8486466144289054965814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 999895884232376368) (lf 614443) (lf 614443)) (lf 3219847)) (node (node (lf 12013838499) (lf 13691027532) (lf 12013838499) (lf 12013838499)) (node (lf 131406606491791) (lf 139646433263700) (lf 131406606491791) (lf 131406606491791)) (node (lf 2040053) (lf 6936714450018637217824) (lf 2040053) (lf 2040053)) (lf 112155286667271)) (node (node (lf 97318524510351) (lf 963872580610506796) (lf 97318524510351) (lf 97318524510351)) (node (lf 1117015867454455960) (lf 124807321092158) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3416479) (lf 972880879511273532) (lf 3416479) (lf 3416479)) (lf 1008908577555300359)))) (node (node (node (node (lf 1335429) (lf 981897977390645326) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 981902372551442476) (lf 3959873587) (lf 3959873587)) (node (lf 53332555817045) (lf 738671712144752652) (lf 53332555817045) (lf 53332555817045)) (lf 3277079)) (node (node (lf 918813498284261508) (lf 117653515960348) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1548475) (lf 963882476215304244) (lf 1548475) (lf 1548475)) (node (lf 1013431976714764448) (lf 828744804740825110) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227993)) (node (node (lf 14563877015) (lf 100067235512366) (lf 14563877015) (lf 14563877015)) (node (lf 6107553867) (lf 1008908577555513402) (lf 6107553867) (lf 6107553867)) (node (lf 2089199) (lf 972885281584382020) (lf 2089199) (lf 2089199)) (lf 3489890309)) (node (node (lf 8486322024707295297670) (lf 14362116182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 1035951066443448416) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 882793493264105504) (lf 16577781943) (lf 16577781943)) (lf 927837189676056622))) (node (node (node (lf 1220741) (lf 1117010364258517078) (lf 1220741) (lf 1220741)) (node (lf 34638441930775) (lf 981880382318608430) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 6936669403027247153164) (lf 53332690034775) (lf 53332690034775)) (lf 3375405)) (node (node (lf 5435957263) (lf 1116994970222805020) (lf 5435957263) (lf 5435957263)) (node (lf 12819341473) (lf 126450682986548) (lf 12819341473) (lf 12819341473)) (node (lf 108203214782563847118798918) (lf 1044919785878257690) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506533)) (node (node (lf 119859250946194) (lf 15033172020) (lf 119859250946194) (lf 119859250946194)) (node (lf 44535388872717) (lf 9371927886321861476428) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 6936723451720333836310) (lf 958563) (lf 958563)) (lf 136348368306204)) (node (node (lf 15637749925) (lf 139654620758136) (lf 15637749925) (lf 15637749925)) (node (lf 122610110881991) (lf 124807321649214) (lf 122610110881991) (lf 122610110881991)) (node (lf 1121531563521933496) (lf 7969840206738331500580) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 113258623778868))) (node (node (node (lf 1384583) (lf 426012) (lf 1384583) (lf 1384583)) (node (lf 9076653868811560468630) (lf 9150422825756193669166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862863) (lf 8191093036038052151308) (lf 140202833862863) (lf 140202833862863)) (lf 3359031)) (node (node (lf 10403094675) (lf 6711574556) (lf 10403094675) (lf 10403094675)) (node (lf 55530505183301) (lf 1144050653250650164) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712016073) (lf 882795696850763812) (lf 16712016073) (lf 16712016073)) (lf 3391859)) (node (node (lf 10478164998020239958028) (lf 117660227125306) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 990904631520952460) (lf 1008919572940324942) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 6936804518712649908250) (lf 2023603) (lf 2023603)) (lf 17046741118)) (node (node (lf 59926403915789) (lf 117653515960364) (lf 59926403915789) (lf 59926403915789)) (node (lf 103971162662587912732344344) (lf 1022424878559035428) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 115457101795695841518534718) (lf 8191183127821809025072) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1144014369836744758))) (node (node (node (lf 9597722763) (lf 112155286667292) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550600218) (lf 100061195714612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510338129) (lf 855765302590816270) (lf 6510338129) (lf 6510338129)) (lf 3375437)) (node (node (lf 118207768879251) (lf 139646433263644) (lf 118207768879251) (lf 118207768879251)) (node (lf 4899528773) (lf 9371927874227233570870) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 972878684514615352) (lf 1958059) (lf 1958059)) (lf 3408255)) (node (node (lf 55528894308389) (lf 13825114190) (lf 55528894308389) (lf 55528894308389)) (node (lf 1071978770998018190) (lf 981902373222563926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 8191147090228696973344) (lf 8121147479) (lf 8121147479)) (lf 8926167084)) (node (node (lf 96218744414351) (lf 1144016568389681196) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 1044959920871243838) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 8191237178713918963774) (lf 3383707) (lf 3383707)) (lf 1116994971095728186)))) (node (node (node (node (lf 1335431) (lf 119852807913477) (lf 1335431) (lf 1335431)) (node (lf 12282388627) (lf 1144034160575987756) (lf 12282388627) (lf 12282388627)) (node (lf 51133398294557) (lf 846758103201841164) (lf 51133398294557) (lf 51133398294557)) (lf 3277083)) (node (node (lf 9961448974183116652550) (lf 126450682724380) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 69823216705583) (lf 1035940071326974004) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 990874391326457878) (lf 827491) (lf 827491)) (lf 3391835)) (node (node (lf 12416458905) (lf 119858445107246) (lf 12416458905) (lf 12416458905)) (node (lf 13758980291) (lf 9371927876426256826426) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 120956211920976) (lf 16040911055) (lf 16040911055)) (lf 102258473926661)) (node (node (lf 3288670245) (lf 14630551642) (lf 3288670245) (lf 3288670245)) (node (lf 12544200349672429731908) (lf 81373256507404) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8121147449) (lf 990879885126402080) (lf 8121147449) (lf 8121147449)) (lf 981880385204600878))) (node (node (node (lf 188423) (lf 119855693725786) (lf 188423) (lf 188423)) (node (lf 93696104730989123407855654) (lf 1144009971319865390) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701911) (lf 6493974566855176880140) (lf 69825498701911) (lf 69825498701911)) (lf 3522861)) (node (node (lf 3288604689) (lf 981896874993221660) (lf 3288604689) (lf 3288604689)) (node (lf 12685090993) (lf 1144031961552699444) (lf 12685090993) (lf 12685090993)) (node (lf 128108608413863) (lf 828750302298964000) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 33537319477275) (lf 102266795671606) (lf 33537319477275) (lf 33537319477275)) (node (lf 100344827939109294114947140) (lf 1035940071327170636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 7010609507207108591638) (lf 974931) (lf 974931)) (lf 11678048302)) (node (node (lf 3154485291) (lf 918829986595848236) (lf 3154485291) (lf 3154485291)) (node (lf 122609976631447) (lf 1022421579084578838) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121530463204868280) (lf 8117450188125295378468) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 119855693643828))) (node (node (node (lf 1384581) (lf 13825064988) (lf 1384581) (lf 1384581)) (node (lf 11511308765289750265880) (lf 1008901980485746734) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9371954918371161194702) (lf 6936804511016068513804) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277113)) (node (node (lf 12013723795) (lf 117654455762972) (lf 12013723795) (lf 12013723795)) (node (lf 112163408068740) (lf 9371783759039157452854) (lf 112163408068740) (lf 112163408068740)) (node (lf 1007725) (lf 999889287162609700) (lf 1007725) (lf 1007725)) (lf 3539315)) (node (node (lf 1297089471455658008) (lf 126456320278586) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 52232238784583) (lf 9372062995410194464846) (lf 52232238784583) (lf 52232238784583)) (node (lf 1108019663920054450) (lf 7969840201240773361690) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 3490021381)) (node (node (lf 90673421238057828838834188) (lf 139646432870444) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709622509721) (lf 1022425978204897318) (lf 123709622509721) (lf 123709622509721)) (node (lf 140203706269886) (lf 999895880608383024) (lf 140203706269886) (lf 140203706269886)) (lf 927843783054671877))) (node (node (node (lf 10403045515) (lf 119852807585820) (lf 10403045515) (lf 10403045515)) (node (lf 103916399648923) (lf 1035927976698888244) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321745) (lf 7305586271203111387150) (lf 6510321745) (lf 6510321745)) (lf 3490127)) (node (node (lf 7896026202252887867526) (lf 12214255660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 5973286981) (lf 1116992771199893558) (lf 5973286981) (lf 5973286981)) (node (lf 130857051963562) (lf 882808890990297148) (lf 130857051963562) (lf 130857051963562)) (lf 3539327)) (node (node (lf 11074289796) (lf 13825245262) (lf 11074289796) (lf 11074289796)) (node (lf 12396576851988690042896) (lf 9371954913417183887446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 7969822190140798730272) (lf 8523800631) (lf 8523800631)) (lf 123154362794028)) (node (node (lf 8781505959783715651726) (lf 1035940071326973996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610379350227) (lf 1022438074846249028) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 8560262132181328658494) (lf 3260681) (lf 3260681)) (lf 963882479369502796)))) (node (node (node (node (lf 1335443) (lf 123151745449991) (lf 1335443) (lf 1335443)) (node (lf 33538661834789) (lf 1117019159478976556) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555702301) (lf 972858892768444428) (lf 53332555702301) (lf 53332555702301)) (lf 3522845)) (node (node (lf 927820697673220230) (lf 100061195714588) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17114325179) (lf 1008919572671742004) (lf 17114325179) (lf 17114325179)) (node (lf 1859779) (lf 792718206745051162) (lf 1859779) (lf 1859779)) (lf 3539291)) (node (node (lf 50029725442067) (lf 139649654702126) (lf 50029725442067) (lf 50029725442067)) (node (lf 14698537163) (lf 1144016568390025274) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 999920073488187484) (lf 16040714415) (lf 16040714415)) (lf 113258623778844)) (node (node (lf 7046832169) (lf 126458870415456) (lf 7046832169) (lf 7046832169)) (node (lf 1761367) (lf 124803965648908) (lf 1761367) (lf 1761367)) (node (lf 8120901689) (lf 8560262115688654241824) (lf 8120901689) (lf 8120901689)) (lf 1116988374025961518))) (node (node (node (lf 1237127) (lf 136347495727109) (lf 1237127) (lf 1237127)) (node (lf 105015642841255) (lf 819750796404375598) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451407) (lf 7305631306099873546252) (lf 69825364451407) (lf 69825364451407)) (lf 3244337)) (node (node (lf 10805715087) (lf 963883575726948380) (lf 10805715087) (lf 10805715087)) (node (lf 104466222612640) (lf 1117012562409111604) (lf 104466222612640) (lf 104466222612640)) (node (lf 9076870067985174806694) (lf 972865490375082016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391851)) (node (node (lf 51131384569883) (lf 119858981978166) (lf 51131384569883) (lf 51131384569883)) (node (lf 100344827939109294114897932) (lf 1144027563506171982) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 720660608143589402) (lf 679987) (lf 679987)) (lf 12483338298)) (node (node (lf 12550791339) (lf 981880382318559276) (lf 12550791339) (lf 12550791339)) (node (lf 9076798002144061571222) (lf 1022421579755667488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443482301) (lf 8560280132286187012132) (lf 16443482301) (lf 16443482301)) (lf 136347495333893))) (node (node (node (lf 1646737) (lf 15033171996) (lf 1646737) (lf 1646737)) (node (lf 16711622839) (lf 1008901980754280494) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621446862) (lf 7231979437793722482700) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3391803)) (node (node (lf 83572884127876) (lf 119853479051292) (lf 83572884127876) (lf 83572884127876)) (node (lf 118210990497987) (lf 1008906378532257846) (lf 118210990497987) (lf 118210990497987)) (node (lf 909387) (lf 990883187419480102) (lf 909387) (lf 909387)) (lf 3449251)) (node (node (lf 15100813457) (lf 13690896460) (lf 15100813457) (lf 15100813457)) (node (lf 52232104501263) (lf 1117012562409111636) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131061) (lf 990876586591518746) (lf 8121131061) (lf 8121131061)) (lf 102263507337260)) (node (node (lf 26941189316623) (lf 1116992771199516716) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008925627905540248) (lf 1022421581366280248) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25770836064) (lf 8191237175415384080440) (lf 25770836064) (lf 25770836064)) (lf 981886979388424197))) (node (node (node (lf 13624369291) (lf 136347495268380) (lf 13624369291) (lf 13624369291)) (node (lf 855787295844155546) (lf 963872580610506804) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287299617) (lf 720654011073822734) (lf 53332287299617) (lf 53332287299617)) (lf 3375445)) (node (node (lf 3825410071) (lf 688172) (lf 3825410071) (lf 3825410071)) (node (lf 14564270279) (lf 8043699252721969889338) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 999902481302143036) (lf 1957999) (lf 1957999)) (lf 3309953)) (node (node (lf 88858040197222780681601030) (lf 14362001492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 9372062999808240975958) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 7969840204539308245024) (lf 17114800375) (lf 17114800375)) (lf 136347495268357)) (node (node (lf 1369121227708629008) (lf 981897974504865836) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 121510733373595) (lf 124809468690512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 999906875724660804) (lf 3244301) (lf 3244301)) (lf 112156897542149))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144026464464650316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 126450682986540) (lf 3691421747) (lf 3691421747)) (node (lf 990912328639266970) (lf 639588118269378572) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162391)) (node (node (lf 81000833945388945089052676) (lf 112155286732828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064504349) (lf 1144016568389681204) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025179297) (lf 720658413683736598) (lf 123710025179297) (lf 123710025179297)) (lf 3359063)) (node (node (lf 10268893333) (lf 16643981356) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 927843784531230778) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 990896381559013438) (lf 8523735087) (lf 8523735087)) (lf 9060057116)) (node (node (lf 8486285992611741450374) (lf 17046683732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698602707) (lf 1144034160576069722) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 7969849211738563002400) (lf 17114783959) (lf 17114783959)) (lf 95666437521454))) (node (node (node (lf 303109) (lf 139646903238740) (lf 303109) (lf 303109)) (node (lf 11363716799950966136868) (lf 918829986595897390) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 15101305037) (lf 7010438364923710062604) (lf 15101305037) (lf 15101305037)) (lf 3359011)) (node (node (lf 1140973581) (lf 1116992771199516700) (lf 1140973581) (lf 1140973581)) (node (lf 1144019321196298414) (lf 119852807913524) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076771388835266596) (lf 972862191840198682) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845)) (node (node (lf 120409073868939) (lf 688180) (lf 120409073868939) (lf 120409073868939)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 1949872) (lf 6125039690877872898070) (lf 1949872) (lf 1949872)) (lf 123151744991237)) (node (node (lf 15637749927) (lf 17046683748) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038389123694614) (lf 124805308383264) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238713) (lf 6936804524210208047140) (lf 136905641238713) (lf 136905641238713)) (lf 102263507337268))) (node (node (node (lf 79791760605869320014184452) (lf 1144050653720461432) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9076653869361651925142) (lf 8043618181331607306286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 6936714439023520940044) (lf 140202833862875) (lf 140202833862875)) (lf 3473717)) (node (node (lf 1204243) (lf 117653516222492) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 126450683117620) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757233557544) (lf 828752501322219556) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3285391)) (node (node (lf 10478164998020239958042) (lf 112162668904506) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 120960038027460) (lf 981897975176052814) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007219) (lf 8191093043734633545754) (lf 2007219) (lf 2007219)) (lf 1089636)) (node (node (lf 24741897609229) (lf 112155286732844) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 1022408385884373028) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523735135) (lf 7231979452087373643814) (lf 8523735135) (lf 8523735135)) (lf 1008906378532012037))) (node (node (node (lf 1138699) (lf 95660598984732) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 837769590141796404) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 720657313769455630) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 10256632912558071889926) (lf 1144037459110920220) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8486466154191170060422) (lf 9150548930943806783542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 846777894948012088) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3416479)) (node (node (lf 11476983971) (lf 126457528238156) (lf 11476983971) (lf 11476983971)) (node (lf 1071978770998051014) (lf 1144040757645852756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 8191093047033168429088) (lf 2023543) (lf 2023543)) (lf 113258623778860)) (node (node (lf 105015240155303) (lf 981886979388424236) (lf 105015240155303) (lf 105015240155303)) (node (lf 1794139) (lf 972881979761164350) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 999902477678149692) (lf 3449251) (lf 3449251)) (lf 102263507681338)))) (node (node (node (node (lf 1597573) (lf 113258623959118) (lf 1597573) (lf 1597573)) (node (lf 3959840787) (lf 1008923970718318636) (lf 3959840787) (lf 3959840787)) (node (lf 53332555817037) (lf 747678911399510028) (lf 53332555817037) (lf 53332555817037)) (lf 3293463)) (node (node (lf 112159649513604) (lf 119852807651356) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564735) (lf 981896874993221684) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 846759203250339862) (lf 123709958095008) (lf 123709958095008)) (lf 3277145)) (node (node (lf 10805780629) (lf 102266258800686) (lf 10805780629) (lf 10805780629)) (node (lf 6107521091) (lf 1144016568389894202) (lf 6107521091) (lf 6107521091)) (node (lf 1958095) (lf 990899680093896772) (lf 1958095) (lf 1958095)) (lf 8925904924)) (node (node (lf 2751782949) (lf 136353804124246) (lf 2751782949) (lf 2751782949)) (node (lf 14698569875) (lf 1144037459110953056) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 8117450185926272122912) (lf 16577650871) (lf 16577650871)) (lf 95666437783598))) (node (node (node (lf 1351813) (lf 1144031962022789206) (lf 1351813) (lf 1351813)) (node (lf 31339772698647) (lf 1008901980485484590) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034767) (lf 7969687071156861091852) (lf 53332690034767) (lf 53332690034767)) (lf 3440941)) (node (node (lf 2214731789) (lf 1144016568389681180) (lf 2214731789) (lf 2214731789)) (node (lf 12819308721) (lf 136347495596084) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798886) (lf 738678309751390240) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539301)) (node (node (lf 119859250946186) (lf 819252) (lf 119859250946186) (lf 119859250946186)) (node (lf 51132727140365) (lf 1008918473428697164) (lf 51132727140365) (lf 51132727140365)) (node (lf 958547) (lf 8191102048734865047574) (lf 958547) (lf 958547)) (lf 139646903238684)) (node (node (lf 15637815465) (lf 95661001654316) (lf 15637815465) (lf 15637815465)) (node (lf 135804653084887) (lf 124807724302404) (lf 135804653084887) (lf 135804653084887)) (node (lf 1121531563521802424) (lf 7231979450987862016036) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 5637570565))) (node (node (node (lf 1646727) (lf 12214255644) (lf 1646727) (lf 1646727)) (node (lf 1515577) (lf 8265060175009817395246) (lf 1515577) (lf 1515577)) (node (lf 122610245099727) (lf 7010510422517748121612) (lf 122610245099727) (lf 122610245099727)) (lf 3408183)) (node (node (lf 12013707411) (lf 139646433132572) (lf 12013707411) (lf 12013707411)) (node (lf 55531042086981) (lf 8264979114614571089974) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016041) (lf 90169886244900) (lf 16712016041) (lf 16712016041)) (lf 3424627)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (node (lf 120960037978252) (lf 9371954909019137376334) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859795) (lf 7969822186842263846938) (lf 1859795) (lf 1859795)) (lf 17046757502)) (node (node (lf 90671650296583557193433100) (lf 119852807651372) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 103972048137830297584074776) (lf 1044959919126413348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140204243271902) (lf 7231979457584931782704) (lf 140204243271902) (lf 140204243271902)) (lf 1144014369970962486))) (node (node (node (lf 10403029131) (lf 113254932512796) (lf 10403029131) (lf 10403029131)) (node (lf 94905178115550791936065562) (lf 963870381587218484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332689952801) (lf 882786900355088398) (lf 53332689952801) (lf 53332689952801)) (lf 3440973)) (node (node (lf 118209782145171) (lf 1144050653250650140) (lf 118209782145171) (lf 118209782145171)) (node (lf 5436416071) (lf 1008906378800791606) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 990893083024130104) (lf 1859787) (lf 1859787)) (lf 3441023)) (node (node (lf 55528894341157) (lf 117661569302606) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412365) (lf 9371927891819419615318) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 6936804522011184791584) (lf 8121147447) (lf 8121147447)) (lf 5637505031)) (node (node (lf 131403384938639) (lf 112155823800364) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 1022425980218163268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 8191246185913173721150) (lf 3178761) (lf 3178761)) (lf 927853682350473292)))) (node (node (node (node (lf 1204363) (lf 119855693643860) (lf 1204363) (lf 1204363)) (node (lf 12550824099) (lf 123152013983788) (lf 12550824099) (lf 12550824099)) (node (lf 51133398229021) (lf 855765302456598540) (lf 51133398229021) (lf 51133398229021)) (lf 3375389)) (node (node (lf 9961593089371192508422) (lf 136347495333916) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 69823216672815) (lf 1144026463994478644) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 999881590581215254) (lf 843875) (lf 843875)) (lf 3440987)) (node (node (lf 14563942553) (lf 123156980039726) (lf 14563942553) (lf 14563942553)) (node (lf 14698520779) (lf 1008908577824047162) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 122055723565136) (lf 16040911023) (lf 16040911023)) (lf 102263507337244)) (node (node (lf 3825541157) (lf 136354072559706) (lf 3825541157) (lf 3825541157)) (node (lf 12544308438262711230546) (lf 124804503011340) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440164409) (lf 999887084515360800) (lf 66528440164409) (lf 66528440164409)) (lf 1008901982968873006))) (node (node (node (lf 319495) (lf 1117012563281772634) (lf 319495) (lf 319495)) (node (lf 93696104730989123407855638) (lf 7527091332868290822190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825498701903) (lf 6789122472035066576908) (lf 69825498701903) (lf 69825498701903)) (lf 3408175)) (node (node (lf 5436088337) (lf 1008918473160097820) (lf 5436088337) (lf 5436088337)) (node (lf 12685090977) (lf 1008926169741606964) (lf 12685090977) (lf 12685090977)) (node (lf 131407143297191) (lf 846764700808478752) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)) (node (node (lf 51129505521691) (lf 112162400469046) (lf 51129505521691) (lf 51129505521691)) (node (lf 100344237589254090412032012) (lf 1144026463994675276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974899) (lf 8191246163922941165590) (lf 974899) (lf 974899)) (lf 1089588)) (node (node (lf 3959791659) (lf 927837185984806956) (lf 3959791659) (lf 3959791659)) (node (lf 135804653068487) (lf 1022424877619511318) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 8191237164420267802660) (lf 1040507) (lf 1040507)) (lf 123151745187845))) (node (node (node (lf 1646725) (lf 688156) (lf 1646725) (lf 1646725)) (node (lf 11511308765289616048152) (lf 1144009971320127534) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008928926708973774) (lf 8117396131735627300876) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3309881)) (node (node (lf 14161207443) (lf 1117010363385823260) (lf 14161207443) (lf 14161207443)) (node (lf 112163609419908) (lf 8265060179407863906358) (lf 112163609419908) (lf 112163609419908)) (node (lf 893003) (lf 828753600833847334) (lf 893003) (lf 893003)) (lf 3252619)) (node (node (lf 1297089471455658000) (lf 136351925076026) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 44535523106831) (lf 117654455763028) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 8117414153830718210074) (lf 2007157) (lf 2007157)) (lf 9060122668)) (node (node (lf 90673421238059478307602444) (lf 837769590141796396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 136904298930377) (lf 124806381568048) (lf 136904298930377) (lf 136904298930377)) (node (lf 1148553160883421374) (lf 7010609525898806263864) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 927843786745823290))) (node (node (node (lf 11476787339) (lf 123151745122332) (lf 11476787339) (lf 11476787339)) (node (lf 105015911211163) (lf 1116992771199516724) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555735073) (lf 8191029986742780477454) (lf 53332555735073) (lf 53332555735073)) (lf 3244369)) (node (node (lf 963870386017198214) (lf 12482723884) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 7047028805) (lf 1144014369366769718) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 103364025778236) (lf 7315693645) (lf 7315693645)) (lf 3178881)) (node (node (lf 11275640964) (lf 126457662455886) (lf 11275640964) (lf 11275640964)) (node (lf 12396644407632502292496) (lf 1035945568885309526) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798679) (lf 8117396142730743578656) (lf 7986798679) (lf 7986798679)) (lf 8926298156)) (node (node (lf 8781505959783715618958) (lf 1117004865827602476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610379350219) (lf 1022439174357893188) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 8560289153779092930622) (lf 3293449) (lf 3293449)) (lf 981896874993221637)))) (node (node (node (node (lf 1597587) (lf 6711574533) (lf 1597587) (lf 1597587)) (node (lf 33538930286629) (lf 1144040757645852716) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995575837) (lf 990873291277959180) (lf 51132995575837) (lf 51132995575837)) (lf 3178785)) (node (node (lf 7600842263877932630150) (lf 963870381587218460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292335) (lf 113256409186356) (lf 12819292335) (lf 12819292335)) (node (lf 1859747) (lf 828747003764080666) (lf 1859747) (lf 1859747)) (lf 3162463)) (node (node (lf 50029725442059) (lf 12214255668) (lf 50029725442059) (lf 50029725442059)) (node (lf 13893197963) (lf 9372062984415078187066) (lf 13893197963) (lf 13893197963)) (node (lf 16040927409) (lf 1044956069761974364) (lf 16040927409) (lf 16040927409)) (lf 5637373957)) (node (node (lf 7046897705) (lf 136354475212896) (lf 7046897705) (lf 7046897705)) (node (lf 52232775720983) (lf 972854491970469900) (lf 52232775720983) (lf 52232775720983)) (node (lf 113643491687329514818043960) (lf 8191345248612301635616) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 1116988374160179246))) (node (node (node (lf 1368199) (lf 136348368306276) (lf 1368199) (lf 1368199)) (node (lf 105015642841239) (lf 8486322024702932336686) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418639) (lf 720652911562194956) (lf 69825364418639) (lf 69825364418639)) (lf 3260721)) (node (node (lf 11879456911) (lf 981897974504865820) (lf 11879456911) (lf 11879456911)) (node (lf 104466222547104) (lf 1144034160575987764) (lf 104466222547104) (lf 104466222547104)) (node (lf 1908841) (lf 990879888884596768) (lf 1908841) (lf 1908841)) (lf 3441003)) (node (node (lf 33537319477261) (lf 123157516910646) (lf 33537319477261) (lf 33537319477261)) (node (lf 121509793849541) (lf 8043744299713359953998) (lf 121509793849541) (lf 121509793849541)) (node (lf 111830139851395718072385586) (lf 7969714100451206758426) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12483354682)) (node (node (lf 11745452171) (lf 1008901980485435436) (lf 11745452171) (lf 11745452171)) (node (lf 9076770979996205891734) (lf 1022424878290599968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1999068) (lf 6936804525309719674918) (lf 1999068) (lf 1999068)) (lf 136348368306228))) (node (node (node (lf 1384601) (lf 819228) (lf 1384601) (lf 1384601)) (node (lf 136901614297257) (lf 9371954891426951331886) (lf 136901614297257) (lf 136901614297257)) (node (lf 1144036915530088654) (lf 7969876222341210996748) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3440955)) (node (node (lf 83572884127876) (lf 1117012562409111580) (lf 83572884127876) (lf 83572884127876)) (node (lf 118211393167559) (lf 1116992771199762486) (lf 118211393167559) (lf 118211393167559)) (node (lf 909355) (lf 999890386674237478) (lf 909355) (lf 909355)) (lf 3506553)) (node (node (lf 123156108083344) (lf 117661435084876) (lf 123156108083344) (lf 123156108083344)) (node (lf 100949364644900102929465358) (lf 123152013983828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852564565) (lf 999883785980477466) (lf 7852564565) (lf 7852564565)) (lf 102263641554988)) (node (node (lf 34637904994319) (lf 1144014369366392876) (lf 34637904994319) (lf 34637904994319)) (node (lf 1117015867454570648) (lf 1022424879901212728) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 25770786912) (lf 8191246182614638837816) (lf 25770786912) (lf 25770786912)) (lf 981886982274367546))) (node (node (node (lf 1155085) (lf 819750793317302300) (lf 1155085) (lf 1155085)) (node (lf 846779546229620890) (lf 981886979388424244) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288929) (lf 7305793436785970806798) (lf 6510288929) (lf 6510288929)) (lf 3424597)) (node (node (lf 5972893719) (lf 14362001452) (lf 5972893719) (lf 5972893719)) (node (lf 15638012103) (lf 8265060181606887161914) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 882809990501924926) (lf 8523735143) (lf 8523735143)) (lf 3342721)) (node (node (lf 88859811120685952419553286) (lf 14630469716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 1008926170010091610) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 8117414157129253093408) (lf 16712130791) (lf 16712130791)) (lf 136348368306220)) (node (node (lf 1450159) (lf 1008919572671741996) (lf 1450159) (lf 1450159)) (node (lf 122610245001371) (lf 990910671921840216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 990910671452045392) (lf 3326221) (lf 3326221)) (lf 112159112331340))))))
set_option maxRecDepth 524288 in
private def p20159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b942f0469f8dc61a7a29fc6d50a7d1afe369853e8cd71b4429f46278d9614fa273c6c509cd17e636184e68bef1afc27343118cd60c420b0c62702c1011e2fc80468be317dc02345ef8be2011a2f1c5ef008d001e2f180068bc317840034e27852a141c2db81210372389a770c6f50b9909a62dd826884e316ec138426b8b7609aa137c5bb04dd17362db85cc87df16e41f743eb8b720faa1f6c5b907d90fc62dc83f0894b125425244a7892a129a71fc4fb1c7d0b1e02082c69dab00ec76a4e61807a398274fc49b1d3d396601e8e589dbf030c04540dd805a0372726c02d1c993b76037808a830b00fc0c24187807e061a0c4c03f0311063601f818c85cf010417342eb80820baa172c04105c90ba602082e8831700fc0c5408f8056023a070c02d01c1027e01d809e814700ec05144bd893612f271bc02d1c6d03ce01e80f281eb00f407a40f7807a03da050c03b0141026e01d809a813b00ec04e408d80560232048c02b0121037e01680de81e300f407844bb893612ea25cc49b097105de017817682e700bc0b94175805e05d2168c03105a10b5601882d485a700c416942d780620b5a766c02f1d9939b601f8e6c9c1300c47044edb85de0de276cc09b00ee381e03c84f49bcb0fe4096438987120e2c01146758cea35ec23d8d7c8ceb120423f8de486bf16dc282835f0b9a381c33a42c7858e0b9276bc5430a9216aa76ac079013916d627c816f03a116ce2d985410b690f661eb83d89da7043408585ae9da3143c189836a9d9f34740a08c2084bf160c267825f0b593b36026801502e53b2e6368d0306ae3402764c03d007e0932763c41f1d8b0b3c6874ec38022004c0954ec18a1e3a4a75fc51103fe149a32dc4970a0615e432d4ebd8c5e1b7432282248cb705ec25745ed8bda196a1d5c545075616ba75dc64304493ae62648eb78a16148275ac57d1d413ace0fc85228c631b243184eb1805600c41a7436d8a1e0db22f2c5030af205ec2f24e0f8372383a757c50f0a4d3ab6264850b0a453aae1c2843b07d93aa62dd81b9052209a2753c2210d571aac36486469d4b1aa436e862e9d4713b42934e399c7214fa750c50d0ba13a7e28584ba9d3714440ff852296df09742c185ac969f1b2435545f38dae17cc023437986f219de33b804683cf079c0c3468b8d16181e371860687b30f6403246cd8dce1b3429f4b459d36182a5a1cb45085a10bc2188b42968b2d145a7843916e92d1621d843d16812cfe5a2843f16d510ce5b784331695188621a8437167d17ee31085fa8ca31b743284e9d8ac21b3e36e86cf0a7d1a3636b868c8c031b8c3004e9b8dae188a74cc6b70cc13a5e37285fa9d2b045c06280649d2713342904e919d1e149a5b6c43116d9210e33e83968d1f0ad429345f5808e17d434746778be61b5c33b4841856a148a34dc84110860192097c57308760e141f6869b0d46198c379826d09be1732096c12f002e04b2747c20304020192746c51103e90fce136866507e53a2e126824501a6042c07946658cca19a434e4e898b0a144c2e84e418b76048420b8e409d0f19a433246538ca61ade36486b69ccb16ec1498e649cd3125c73444ad85b612b2742c2791d07151c2e04e2b883a13ec0428e2a9d0304dc6514e7f810a0b3c19d46258c4a39f62fa80468caf1a8432b43a5870a0e9273dc4b509a117b62f6862c8d831b042734e798a1a173a73bc1bd053609f2349c6eb0d25049e0e1812704fd39d602e806102bd39ce287852087bf14342ea43db87b601841ef4e718a1e13d218dc31f0636008a259c497096539be2c385ce9cdb126c24f81868d7717b435d84e68bd717ac34d46958dce1a52716ce2d0d2939ae00f812a8d6b1ad43774671893a127c011465d8d9219c231bc4270b8517a61bf841307d5179624b865d0cc217942f486370d661b040f184b306b6139a35ac6dd0d691af635e84e69cd30b6c2594e6789ce1a6436486c09c4f389c2e64e65841a09a2731c1b9041a09c2730c10d01e118e636486389cbf028c050801700b203ca72ec255008e19542fac6c70be9068610a855501ae091a0b1c02f0342058a310c6e50c41396e1c38402819f034406785549cb303c42c780f281c700b40714e5788f60de26c8c02d022201920b8c49b096e13d20b1c16302e1362e6c582ef05da36326c5cd9105e6362a72ac5151ca70c4c27a40dd819a044406e4e51862e13d2727c04105fe0192726c0cd01b9392e1398128811700ac0454e49834200fc0b181889c8f00fc0d1818a9c8b15f4721c51b05461742712c5bb0616048471285ed0cb61a4c720c26f0a7a0fc2712c6170cda38940a44e3f82de0a2c2f34e3d84c2098c03244d389a6136471dc53f04d238e636786dd0cbd38de06580e08bcf107c167855f010a125425386a90bce38d6317866f1c22139419d4e3380b20f72718c67309ce17ac3614e2f8dd6196a716c5e50dd938ae1b78309067138a62c085ae9c0b38142044e1189f63842713ce1504d9383624a856109f23832712c4810671388e2c785549c430c5c2034e1f8a8a101a70ec28b02de332270dc3010b5538661c3844f063a100270bc387089e0c742044e158dda384e373865c9c2302140ea4e0f841209a2706c16f094d1af637386bc9c1708341374e09858a0bec16946e98dd61ba2703c5eb0de538161c6838f0045) (ReplayFast.packedGroup 6 0x7ac27a4089839202220e7c1cf09b2075a163c2ff096a0b1a1dac10d076203ca06bc3b501ae03ca730c0d31cc139f608980de9c67017471942f580520bd473e4c01981204d460a4bfd90ca214414a884a86ef02a41bb4bc197823e6a5d1c0a9174505ce24f817297f7044c1f24bc586020b4a5e1c029004e2f325cec0af016e2e725e0c01100920232388c2fd0e2111ae2358bc3178a119c5e0446b98022fec2358bfc980311f42378c009f77046417e83e49f731b04330826e9f6f043c0714fb58c36198a2fdc0cd01c1054e2fd81529f67127c3504fb19c5e190a7d1c2f91f453ebe07d80e89f4702d4712470f8e1e3e8a7d6c26f1f5713941f84e419c820e5a774c4f7059e3ba27d4cbbf1f4f12045f84fa5893a0b4a7d1cbc108f62f0a388c49b093a0eb4173470f88fe12045fd470b8e1e1c4403247098e121c2c0324f9d805a3e72088c11101c53e862a485510936127c02f8119030e09227cfc5610942088259fc5c516862cfa7cec0cd1f3701bc3384f998a8616fa7cbc69d1d0e09aa7cac30d07dd3e4e21d8431162139ee17f8e7a8beb17d41e640f5821a0ecc07a4f91821a0ecc17e83e09cf7069c73d4f8f8c46056277bc1a50311085e10b81c104f112e625e8ef709713e3606183489f1714a415d85b29c7b38f403284cf0b6506ae0d581769f1313242904f879d1e14a2256c49709593e162b285c09f030b8c79a8f81078212f473081a7003a06127c1c5651dc93e06171858b077509f6037827c9e6f0a3479b4e558936395272dc4431cb53dfe0c382449ec73d8c2524eab88863aaa7bec50d1cdd3dee0b7866b169e12927bcc59907253dde360866a9e57160c7954f75969e1a627b9c4a3066a3dc633986ac9c370b5c1818e1a9edf111c2e741ad835a05da7b6c30305ad3dae10386269ed306dc1344867836e219a7b3c58d0aa93d96164834c9ec71a8c36c45a58b4a16842aa40ed803a005c0768f529ec3035c06a85549ebf01b405d808a9ebb145c0f94343868613d27adc217038209fa7acc10f01bd34de01c80351a6d153602f83e2800b039c002817c897713ac1a5424b8b1a145c0c184ba8487092c2a6824284771adc3354239847608e42aa4f5780f604aa309c0c9024a03a43058612955f01b405d809c82e706a40b946a1835605ca1bbc0fb06ee0324301860b01d10de617c847d016e0de22f8c55f0ac21564557437780d6025a1b8c029004e3332022c371008a0dda263c5f10d42131a7aacf55159a158c5b44f558ab615745584f5387120ef20f0c1b903c11b8e17d86e296db2de45b68b709ea3044c0714f4f810a05320b5c20b02d608927a6c21904fd3d2e1e2837d072d3d2606080909e8f042407b4f458a2a060425e4f438a0e17327a0c28d1e7f084414c827a9e4313dc7904f3d86160cea79dc6930c2d3ce606980f29e6f084414c82789e6b14542c582e309713cce0b7856109493cc610386ce9e5f14dc2e64f15853a0a3478a85c09e5b093c1234f2b84ba15942d74f298ad61b3a793c213030d3c960b782209e470dfc1f64f21859e129a78fc31b09e93c2e28a8f0a825f048409746538ca608d2372c4970af21b3a312c5090dc9054631281509e3b018c02f83e49deb138c77a4f1b841a09aa78cc0c106913c5e02d805f02bd3c562a085470ba213b413c4f13836e09b2788c51d09e919de354865e86eb19dc1ba4f0f80e2022a755c3171d553c3630d81489e170b8c1b34f098b0a144c2e74f0785363bca782c5630d9d3c0e5a784a29e0317ac1f64eff82ca05ca77ec4f7078a157c1be8419059e0e4c19a865d0d013bee2ac8385078e392a77cc4270b7d3bde0d381849cb3034c72c4ef58bd61afa725c2cf1c9507d603a809a837707d40fb81bb03113bce0de82788c8317c432081fa9de31304705c4f71c15392e2098e4b0bd1358e213848e9a9f353c2cd8d628bc7181c2f14eef80ea0272776c4bf078616ca775c2a30a361752774c4a31dcf0e4c34186ac9dcb10942df4ee3863a108c2004edb879605bc6684ed986160faa755c42108013a2e0d481769cc715942d64e5f86fe395e18683ea9c970e4c720c67f0d2d38962f8864103f9383e22183870801382e16784a28dff03140af46fd837209c2375c5190b9d1b9e05f80a08dcb06d436046e3858a0b9a36ec69707d917a618585e88db7105c71246d780723b6a1f9c5bb07e51b5601d8ed88da70c2c72044d59d923a2a097c5bb025d134e26a84d2895b15dc25646d185f2395a2f3c4fb0bcd0eae2a583aa8d9716ec70741e7807e079a364c5b71d551b1e01e8e5e8d8b0a4473145e98b7217a2358c06f1c9512c624b84b084db16ec13644a3892a128a044c0250111021e012808681d300d407440eb806a03aa073c03501cd02560198094812f00cc04b417d806e05f20bfc03702fd1a9e2dd8e0a895f125c25746a38dce1a9a313c6eb0c4d058637581608d0f1bac35846798dd61a1a326c6eb0c9918ae363862a8c7f1b1c31f46058d8e1812334c6c70cf1001e36b80068c531b5c314460b8dae182a325c6690c9518d633486348c3b19a430e46898d461a22341c6a30d0519ce35186728c371a8c30d46c18d921b02354c6dd0db5191636e86448cff1b7433f46918dba1aa2333c6670d2119ee333867a8d73199c37f46a18d421ae2320c6a10c811b0e35086fc8bc3)) (q (ReplayFast.packedGroup 6 0x21744968903084a426671f8962a00f2d3c3188e0b200e074a84bc1751c3942562e1842520f341e450d4fb59f6a052a849c56d1087156c1be83c70c4e210a1c9c4f7061612542db855b0a0e06e41c986bb0b321a94705509189f23de610482851ed205bc25244c5859e3de470544c3841206dc2b485b7092a13e40b7866b0a7e2d3c318864b1d0e3ccc2da81d5044209a426284c30162094c14a8640a11f38bc352508d8a0a173271dc2851c75142628483090d7538ee5f38e3a8c570c34315459386fe156c10490830b2616541cb90390445420e1bf855b04120484143908307e213942708e3904dd0c460038310a117154c10a8321081140be24b902ea113130479944b389fe12ca843c43b131542161528217030d3eee1de8fbb0781420e104855b0d2e1a742f5867f0c8a3a1c1cb822304de165c27186be9fc70c5c7f14503892e140a840c0bd01390a862c482a11d4108561098214a0ff0b3c6c7507ba0f62bca83ed00f0a4d41ee2288f7c916f22dc16788e2a0f32ccc5c788e71c7e2b1283bc1c509e9385e08d8e16a0eb14f4134507385c6162c28a84b89df710ec77d50718a1a39e421585e90d322d3c8368e0aa0df3db4290506d897e1482835c4951c7141a621285c29cbf10f472f50558b76384c82a5067a092405a529c50714a5087610e86ce9caf07e47574e2d9c5a395a529c50514a5419655b8ac520c710f454e50619342264c21e8972a0bf114c375505d878e283a1f9c12107e5416e25f8e9ea0b3150c2e04e6f88a239ba82bc42b1e45415682286cca0a70c4c1a44f3d859e3cf27b2c07f1ec93dae2b78f6aa09f103482743938616104c1bf849509ee0b3c1c985f6a0a302f436a504f885e397a5e0c37f178141361849032a03f0df480f504b862e0d2a1c9c67f07253ca624b8f28a0933d7c1b4504789de1552822c4e30a7609a2821c3c3072d410621c8e5e8c571424360460d807e010425e417d82fa18ac306503f80c6061a0a9c069015e04cc0a9503d80520e62811c4972045033e06780e0a0770c742228404a0731a0c32450379ee23cf281ac3930d061afa819c4970a021b02332c121205a19941365031870e1552817c5010d753cf62098f3c842b085401150218ab64082816c1211aa13eb63498e2f1f593cee6a88f3b02953fd67fa8d50a0574074814c65f07e21384367502586fe0484812502782422662812d01d1aa1408e2bb86cea043125c2b58688a03f0f1c1cb501d8b761a5c34e86cf1d0e138c1384d518826354280dc37f082a0c341f84e6788260c2c73350198036007c094501786260d2a098c01f026135de2098d769e6315bc7985011892e40420e9c08509f6074a733ce671aa1405627d86c086830d0427a501182f6193a6bbc55f059e40446a8c37f2025315e6a88d770266315a809c30b07e140467ba84a6a01f030c0484ef389d60d1a152c2a51de539ae00d8e6aa01b3e6c76f4373808e19ec1b94f5d9a0e32e40a08c1685c301041708022834b06940c3418383063d72596c41f082a2cb259cc8ef1c7e2ce27b3c18704851a262dc837f0d990e9e2bd849705b63d9c35f82310d120e9a1b3c50f06263b441b38f5f1c120d22273c30b09ce1b0474386990da5402e2f583eea01301bc0475007897e07e42944fb99ffa3d6a281c1b90a063ee2802cea1200715042e04fb98b763ee2800c4f7092a05bc0da828b0d7618b4708465382f6194c7ffc4c10cb53aae1c38eaa9ffb006400e812a9ff715042e84ff989ee13e44f74fbf8b6e141c0dc82950d82198434c82710a7a0fc213ec0850516311a038c08f00e209f27d0caa706162a2a7b4c209050a3da2252c5610cc2197c5a78645094a166c1104f67892e3efa16bc30105ad0de608183789c9739b47b340ed80a603b25e0c55f1c951d3e1068ff8812f02b404b4089816202221c6c321071912660158bc082c312640b046d181721b42083c1070e9d16a60d885a89e8b04347d044ad8a0212b2771c58d1e891b162228ee283cf068c0f3451d8b761b1205dc0bb0a3939360878e4c9ff306dc14982689fef15f473c4ff58cca09ba7f9c58d0979381e18283e48c9f1b3432782348a3b01b4557851d013506fe0df81ef1c0d3fc60618edc83eb02fc0fa4fef822e057a03ec07d00f613d2729c50f1ca53fb67d882229fd7161c75041d783ae3fa605f86d4866b0c2419a4fe78aca3be20fbc99112f610e44cc41f183ee13b40f84ef384223bca7f2c0d71e72101a7f1c38708a21002746c1ff1d19034608780df1c9a0344203438d8036007c1c68129080d3f862a382469fbf0a1c1354fdd81823b727edc06300be0f7204bc06b012d054607d81509fb30c14294415382a6021a7ebc50b0a4d3d9e00e8185030e08547b34fd5802e022a2d4c1190b5209925a2cb4502b13f4e17f82e69fa3030404542c5858a0bec1684fcf80d2021a7e6c2550a33195c307424188ae116428c85890ba108fe11f82410aa9023603680bb01191d3e06580f28e9b1d3c3a680649f9714642ea4fc9819a39f27e3c00b002601927e2c009002201927e1c2ef06aa0dca7e0c05900ba0f920a8c03502a13efe36686b309653ef60d884d08daf065c0138101016e1b5a7cdc07100e613d21b0c3b106c1136618182d2812f0d5c04b4361821a3ce20f5c85510b610f443241e586c20d8c27a41d783ca) (ReplayFast.packedGroup 6 0x399a08ac11502bd130e1f283be874f1514200415785121d3a08fc9510b7604740ab811f074e130c5798a7315e22ba4750856b0a82193c2df44c392a208342b783a702ae16ec2ad84c30a7e3a847f589930a821b642df840b210623944718877092e130427c8f7a8a7f0e9c08f89510b76258a261c20d0b762b0c55b837f0dca224434b901a874f047c0ab89510b7604742ad84c3074e2b5c5398af120f6228c20f8209092e15ac4218ae2874f2544106856f0ab6047c26185bb20f23fac1d38a5289873b9429f820b8a823a8208fc11d12a216ec2ad8569023e082c2618a7284172544149811f0ad2055c329820d0ad217142ad8ac3156e082c56090211d5e1acc0ff8fff145d047e08e815712a2156c08f8a7315e2276c104828515de2ace260821d89f21aaa08fc56912a20a4c08f821d14a725440ab86530b220f6c5598ac315822db41e384c11eda37d210ec591023e0f6c4a88293041a15a40ab85bb062e109477285c30a8a0a0c2038401023610ac135865f1d0e087437a8b7309fe173208fc9510ad20a4c0ab811f0ca73afc128820d0ca62e3450b8a5d1ed21a1e0bd865f0ca208d2329c251041a424425eca190ca626fa08fc9510ad212f40ab8ac315822a44260811f0d4a1a1c32d8ebf145d12f61c38293041a0c5c21285c31c32101c2008283023610ac1358ebf1d0e294c770415792a216ec08e8e89097a2bcc562856f02ae258e5c088e70f9310548414157823a3a2425e8af30ade142c4a8855b0b22055c1ed8b7506fa0f1c29f8b33041a16ec5c7906f092a0b3c3138deb0d4a0a447058a5f0f8f12fc74d453f958a0c5c2128ee50b8615141418b8f080e286c08d8fb082af3a240ab853f20f1130e574837f0986193e2059083114512f64a8811d097a193a261ca730f8e1f242e1828315de130c4ed464f94e6055c51d829513b64244577453f870e2c4225ec4bd0a7e3a244b189510526083428585bb16821b6429084bf0c9d2d068528b408db30dfc1be8b6a8c9f25441498bb104a208342b486d90c9d2ec62c883db092a2f9c1e38b708db316ec2ad86890d9e1b6432f859f1ed241725a0c59107b615a45598ab7145e087421d85070dde17324b1c59107b6254414985690ab6115459f8df3078e2dac3f28b408a7f12f4285849b0a7e0c7427a81b312c616441ed8951052608342b485bb0ab641bc5b68bb10cc2197c5a7821d164e2dc41678e0b0b3237aa5d8c9511cca0a1c42e4b6d8b220f6c5598a9115820f1c1678dea92c71094757901704063c3a29fc4bd12a2258c7eb81ff14a60a4c10685690ab62db429f837d164e2dc450784f71ef114fe2c883db041a16ec2ad853f16e2297450b83c7037238ea29fc20d0a1641b429f4b6d95662a741be8b6c92c7164425e83db12a20a4c10685690a16126c2dd8317084a3b9472885c30a8a06cc14184011cca10ac32f8e87043a1bd48468b4084170a4c1069065153a082c55b44bd92c6162c4a88293041a15a42858e89097914fe2dd84950c4e14fc3528e871c163da44f94b6d8b7628bc4e88ac1152206e427c849506123dda4b1c38702ae25445888293125a258c48184fb1ef2266a588c50b09360c5c2128b059ca2101c03d81c511a7007409447e58526083421e820a8c9f254410685690b76156c55b8b7f11b6094424a8287074b189c1d244bd8b76156c3f282e3097a05e44c9892d1336094424a837f0c9d1f96149845b20c22fac3f2837f13251f96149820d0b761b3c37785cd0a0a25ca0abc1ff1fad055608e893e808705540218156874f0f7c744842b08a626744c5897306fa14041d346df8ade05ec32d859b046907c674c865a837707c40d381ba8cf30ad45ed421d8ab60872284c1b90a1118260908fab04e117862fd80e1043209ea2c9c4bf1ce50e963218222861f16ec0db82598612405210ec37d078e2f9c367420b86fe14142e686ed0d2a415472f82830816170a08fc55b1de104762c9811d0532254208ec11d051a400c08e8f410bf6046c108828d04b242ac2b485c52132217420a859306fe0f9c2ad84d508b2058c496811f0876234c5b6411f8b720fb45d88cd519fa087434b411d84b242ac2b4909910ba10542c9837f0b7208a42ad87e10fca2c447c983c715020e5c33e86830d2619e436f90410d920fac1d28b05023e0474270830f1086143c10585210bc212fc304859f04a6039a12cd0ab0b8a42641f38591215a3cdc7a0828d0422163c7ab80ef0716091c126825904b63eec842845b1e6a0b8c70383be838f071c0e686c0a15721742c990ab215a3c54108828d143642a45c750ad8b262542855ca811e2a2b12854c27b042e17ec84b50a789f217e2852c1ff1d5d164e84c885d082a16e415085930ad2420c496501b882a04841bf901b205a0fb454e909f1521164e20a85b9158a0a1c2c950a38d9e17ac27083f0a143043c0af509f88560d9a469c8d316222acc79b8f41051a07042fd9097141d3a9675285b4a13b07e412782c0a1370824355c16f1e661aac11250999336264c84c909b213a0a344558aff1501427642e892d15fe3cdc7a081c10bf605d470e890295ff27a471f8afea137426421285c3051a2542833c50f20ce38241a35099a136217484e892d2132240a84ec5bf0a8a170c141855b062e101c08d892d12063ec610481b702de09bc7d88224a137))) (q (q (ReplayFast.packedGroup 6 0xde478d8869024224aa1bcc65f0d9e0dfc4e741e1892a1b7c449411f8bb208343a784d30e9e198c2f585c702ae083431b811f094a0de459188cd03c22d6a1bcc20d0e9e197c32284a50476217a08fc74f0cc617ac08f8aab11162a2c553849506f1047e3a7865f0cfe19845a7811f1126223c443837f0826131208fc74f023e197a2e3c5d90b8e03944c045c782ae08d2269c4d3094a039455444d381ca2d7a11ac4230b85078620b8121061608d429c83f082af07840ab85590aba2aaa1bdc42315510de620b8235824206dc2dd830b09f608d20abc1e10bb20dec0ab8980846b139c2e383ee82af134c0f08283052615bc10686ab04a2055c50188710ed61dbc090826b0cbe3a1c32286510d521bd411082350546063c4fd8eaf1ce60aac15a82b9097e37646b883790b3d055e2b781e109a61aac1418293041a1d3c74384a50dea2d6c1c282a3041a0a0c3a784a503c21b644668b571d5e11240fc82b91ac6055c59146ab85060a4c44589cb154e1d3c1c28e87154a1bd43628eaf089207e415c8d6302ae2a2a33cc121082e404a269c1e105060a4c2b7820d0b76134c7578ebf0d56094433c86cf0cbe1d3c3f2887089a70a0c10682930ade415437681e10d8a134c15186d889a715bc141820d0526134c0f08a031ef22d6a362ca9905462a9a1bdc84306f614e42ec81e10506083445181e10d8a249c36c88fd0a0a078414182930ade08343a784a50cc23a1c18786f51646196c7558b56908717640f08283041a210c451caa9140a1d3c2528b5e90870a0c10682930ade415437681e10b76108c2df85450d8a1aac36c85050b9a10ac201811b04d6197c3678495130519e615586788db30784141820d13f62cec252874e8d5708342dd89cb155641ac3a7464f8cd6166478143c185c60f02252c16f09f212920f0c1e10bb20392151c505087a17320f0c64f05060a4c2b786d91d5e39cc75f81f905560ae425f82a31096141c0dc8e650cc2197c7438b4f0c721aa437a81e10b9a024c2158ed109220f0c35542a38fca197c14982a3084e047a3f2c2931e361d3c7328121037226f2151c50f09260a8c7a8907d1eb91b66327855b050615bc10688430db21d3c32f864511460944110816f11861f9446e48a391121f9444748438506193c421411f8ab615bc322823b023d210e14988431e361d3c437c1211201210e2ad856f041a16ec32f86450476210c24a86cf06fe24aa421cab90fca2a7a08fc293041a16ec36f86cf06fe273c55c811f151d1b7e24a84e31572199454946d990ea1f944374403880615142df464f84ce108c14185bf0a82193c2218e5b1c1e13ac1918129003a002c00980d31ea60f441ea8e908d57156c2b7859f04a2221c70588928c9f108c2df85450d8a156c149856f041a16ec3278f1b0e9e3994822811b09be100c21585cd0dde1914367837d0d5621ca327c65f0c8a193c42c86ab847624a2327ce870dea197c322855b052615bc10685bb06fa193c367823b092a217a327c37d0d9e125426d864f153d196e282864f887e173211dc55b041a1b620abc1b70476055a326c3bd0585147662a8d6f0266353225ecf0d0cc50ef602d805904c908ee2f681d28447125c11d865a82f312541679034823b0474072893e823f055c0db90070cc1039608f80e502f2088a151c31320cd088e08f855b051e15bc0728223077a0a8c42e8951041a16ec2b7811f051e156c48b851d04a20a1c7f686ca877b2c644738b810b7608341bf8121046f105480e90290c11088e072811f04460a74146909484472174111811d023e0a9c2868e6f046e12544cd4237823e0a3c48b89510b76194c4c5422381ca047c15189a082f30a744d040e590860a340728fb910ba24b44cd825102ea240c1458e1d02de04446d340e590860a3408f829b0b82170c2a085450816109442e88b7097a24b448182510ade047c147855b0516088c32386430c921adc3268683046a08dc2b5817901ca193c28385cd08560ef436f84bf0b323a7c1cd8b8d059e2cc21dec2230c961b842cf83c3077a2dc459384f70d55193e5278e3f14b912f6421828d0b82150408f829b0ade0a3c2ad86f10dde2d3c32286510c9e094411a822302f20a2c08f828f0ab627cc50b84bd20b6382a327c6ef0ca21bc435b8b4f0ade047c147855b145e2b0454888a30dbe382c561859b0c9e3a7a25ec56f097a285a45bc207125914761068ab7145e0dfc090841520561472455c1211325228e25f855b0d22382c56048438b8a047c08e8ebf054d1b964558aff162d0e9e1d385be8db3094434ac2870445194e0dc820d0ade156c1be86cf0cbe1474134813d108513162ad84c48c9f05e411a41558c8a088208fc11f02a915ae2ad901e823f047c78a89a1023e0a3410b856f0ab617842e181750b823a142a381b309da06f413d864f052e15ac804906f0d2a194c50b89f3059e33fa329c653116e238c0b78dae8d2b22444e88ac115220b3c0428c5c8ad7141c14b828d0bc2085c0ba85c10a8e09ec08d840b084a15ac1bf86950db21bb42e6842b087a0d9c46089ff169a387454e46958a0e0a5c2db853b040e1a542e6842b06ce419234ac9d1158213e437886ed0c561a5454e909f07d91b6634a837f07e213843444653851633ca327ca2f137e2974854884a8ad70a3455b8b7f11b642a4508453f89f6) (ReplayFast.packedGroup 6 0x37fa578cd9908f63652577c4ed0a452ba608e8b6095c704744cf4add804206041724ad78bb2206e08e881a90cf106c4334215842a388a553c4cd099e019254fc04f00960f72527c50f008200ec52745138a2616143064a8b851a08d2109c58f04261552261c0f10985250e4a18297123512f61448085097a297211bc209046d29761448f1294a7042c79c4a4f86260da21d2c5b906fe158c1d245d38896174a522c4df0b99285e1048fb504dd15de2bb8a16945f411c20445c78ae2173226bc5790b8d0cf61bf8f04866f0cf426b83369457126c2684a278362099229ac6930dd20fbc1f684dd0a6a173250bc5011cd127ce042816f189510ce5a18432929f253c072893c8973142c25c492d85fe0b9220cc49512590cd627b834b08320cd2284c5bb0a11108618b8421068d276e33486fa937b13ac29049a3961a047c56e499b83aa02c40e8498d879604724b3c5e917821a642cc8963969e0d2a496c4f90c49245e282850714890cd67b8833491ff29041498a4c87830f041718f0b1dc603bc18d48e789a214a2472c37f059e104c1cc48e38b6e141418486c10cc21bc4797826891bb104c1bf82cf0bd21a5c33f839891b70b3c81b84b28d4310ac35048c38a2a3e0245bc039006e103a1d8c3b107b5228e1b783091df921e617e82e690cf413c1bf8e408d9b05bc112460b840e158c36642df85be0db2002c60b0c52001242ccdef1c1237b2370c5650b7d1b7e1a582cf206d1b1604284fb1c691a861e184908cef023c80481c304fd196e14581e0847706f47884149883a0484185823b07de11bc0a44653824210442178f948c9f0c2c360456b89f24222076c04b01d9156e2b9865a8967157c790440f8ae212ca1a5c55f1c150ce627c8f3282cb0594350423b8616103c19c41e189f23ccc0b78ea681cb16440f08653069e143473783db01ca0d2c2ad906f0cee106c32781b7051241f4362823b0ad6191c4af900713191b161e586c5010a24bc1678c5e8c9f0784329834f01ca19dc20d850d1cde193c2b588fe8c9f15bc10685bb0d8a27341be864f125d1b161a589228cef0784329834f0a1a39bc072856f041a16ec33b841910b20df436f46a7934e38fc499456b847640e42b54653823e228c32988c3134e38fc48446879d9e3302329c34b0ca5171e10686870b8d0d3e22384230b7e0e9c2a084eb1edd07861a781e1069624ac2eac9610a37265471f8900869f216c0f0c20d0ade1b842ad86a70d8a0d3c1a5856f0ab60dfc20a820d03c20a441478e89024216ec3e4851b0baa10ac79186971e52259a28dc51b144d1b862b7837f0cee104c2dd820d0dbf193c42f46a786fe0d3c2ad856f041a16ec35384130c9e217c0f0902d051e1a5c7948e8913451a9e1a58677051223e233bc34b10a50d3e1a7855b023e15bc10686a706fe0d2c08f856f041a16ec33b84130c9e23b4143828913a91a9e35388650d8b0dfc2dd8121205a3bd47fa46a786fe0d2c2ad811f0ade08342dd89f9117606dc59681210d4d19de4fc82891175194e08f896a8c9f156c24a8179059e13dc327434b869614341338653062e3b942128ebf0a86151458246538696194c12886770dbe03941e5855b0ade216c143823b0c86192c71786e10b8e167c3e389148cef0d2c36f834b0a1a16ec329856f0f920dfc1f382510ab603941e586c510ce212c1488521109212fc33b48679c8607fc2c388dc8d8b08342dd8f091dd60f7c43086c510951b7e28686371df2149c1558ffa8cef3da433b859e8d8b0a3c80844bb8372219a1a7c11f13310d2e43c811f069610944cc434b8ca6047c2e18283114608ec3218e2f0b8e3afc48e431586960d3c25d831509b21482329c6c5118622dc072892b0796164436f8ee5084a0f6c2a08e43109a106c5ff85bb1216194c49448b791861b1477c85411cf2111c49546c587ce230c46d81d9116e1b1477581ff11bb3abc22b48b791b6230c45b8e4291b715bc106884d03c20a4448548c3823e24ca460c317084a0e9a45bc5411df1228e08f886490f3047c2b7820d10ca078475f884385222472271c6970d3a1b3c74384e304dd1a9e353865f2146198a329c2910ca51f960fc81d28dbf10947f146d9897e14a219ac2cf066917b62f68e10866b0dbc19a46c58b0e390c48546ab85220552354c2911469194632f826e8c131a4c82745c7841a3aa2269c44b1ef90f062c583c0898b143c1b443938a0a09621bcc44f01390a8e2878f1e846f04847ef41558ab20834128816f1ed20a140aa865e83c304842dd855b06fe08da0abc2a3087a38b208fc11f0bb2055c0728aa9050e232a0abc157023e07841bc8393050e21c21c9c5c30846102c31b888b154e3e845458aab024213dc24a8fbf1d7e28aa1bcc2850512222a0f0c1570b86102c2e085570c6e047c149856f041a16ec0f08379050e21e424a839306fe3dac352867d098a21b21c9c5c3084621d21bcc5c30846102c2e085570c6e16ec1c9849506f2134c1bf86cf0cd61afc34b8b4f0d061824262888689a7170c21189ce8727224c55c9025152507860ab85c3084618dc08f82850512221c449888f07261aa208fc5d9023e07840728a0483c3078408f85c70526134c36586510d533afc4254651852621bc78d44d38aba09441068fec83c3047c4e581570c6e047c2e382930ade08342dd855b03c2)) (q (ReplayFast.packedGroup 6 0x19c5db806d17ee121c5df80fb011a2e6c5b38152811b01ac277846280db01b403584ef068e00ec5d7807517762fd409d83a280db01ac5fa803b175e01d45dd83e909de0d1c2a78407011a2d9c45a406797e200ec5d78075177603040358bf5008e118401680cb076a19c45fb806700da2e6c5b3813b0166021c2ff867b1f862fbc17e8b2c8087187c02140c180d6119c249804680d72ebc71b80c11776011c0358bbf09122fcc2428bf7031a2edc07f839f0c22199c06682b117bd03060358bbf1c9a2eba035c06b008e03042418bf1016e031c0668bdf02222eba066cbf317e20be40238461175e13a42ce83cf1c6e2edc0d38520818f011c230868d1f1d03065fb80c1029e124402340c180d6011c2308baf1cfa2fc41ec80b7168901ae2d88bae808f2ebc0358bbf021e056402380c109d213bc0af8e75017a2f9c5f8836917422fbc1ab885480d701ac5f980c117e211f442e406b82b2011c06683f9177603045d781131c6e2edc07d806b1742034406383dc81a30f9c1ce844f0c262abc0348b9a818f041c2748e9280d72ebc0668e7d018e05643888bef008e0fe45dd80c107ce01ac09286150c0a025c5f840cd97ea03345df847901822172066c0d1175d03065d780cd177e043c0f480c102bd07a60ac804703d20fe45dd8baf019a2efc0838b9b02722f847a882b7166107a65d780cd177e034602384ef01a103360238baf09de153c0f48bf5080e0d1c0a080cd09322e6a0f4cbf1008e05645d783f917763e9c0f48f5117e507a60838baf07860be476b81e9020603240d383cd0d163eba0d3c49b093a0e741d08fd317dd041e0d38bbf020e3e9c4cf410785b22fbc0238159175e041c1758bfb1cfa01741ed801706f10bae5f984e90a4e16745ed8bde85b3011c0ac84e917ce0bfc2904107974213a427782d906d22fc4083815908ba0e740d38bbf008e0d5c4b98baf08ee2fd471b83f9176e0ddc5dd41a7975e13a424d810f02be39d478b80c50347134429241078a9213a42e88107177e0acc293410782b2011c22884530346041c7d3898a8347126c7d3899c820f126c24e82eb17de068c5d78107176e0e8416d8bf312ea044c1f184c1060a2fe20d1c9a9131e0b6c4bc4047975e13a42a1804717e6044c2df85210a4e0c140d78bb50851011e5f882f90786181c0d385c50a9213a424d849f0a861744293847b0346079c4cf8bd30b5e3ecc1588bcd17862efc0c78103016e011c35c85da8c0f069c27485210a9213a42e885910c0e2fcc2ce8bdf055e149a303cbaf060a2fea0d3c1a70312175e2ec846f823a26020d3cf99085211bc5d7854909d213bc2a785430c0e2c4449685d7133e133c26685271f1a069c1df85af007a36422ebcf99175e175c7d44607975e13bc7578e73149e06bc7c68607133e28ac73a8fa88c0f00b47608d910f9d11be7cc815909d213bc24d849d08aa10a473990531fa641221dac0cb0769119e7db8bae88c70d1c046415988ce2eec5fb815917ea0fa4277854f0802264c2318bf088cf13bc2a7815908022ebc2338b9b1d863e72233cbaf08ce01fc2778159069a2e845fa8bf709d22fc41b58b6708c60d645904467807601d20acc15917e22fdc5d785490a9e15442a1846f08ce2efc5f98fc90c0d05665d78159177e188c7268bba8c472ebc2a4854f0aa2150c08d8607945e175a1cfc0c9073e03a22ebc4ef1eb210a400b83491e32022a0accbaf02b216c607d81e99c6e2eda0accbf717e202dc5d781590c3e188c303868d03d22fcc73e83d9975e031c0658bb7073e3eba0f4cbf105f207a41e6c3cd131a0f3a0f4cbf7175e0e741cf8107176d068e01b803317422f4c0d181e91cd90e8e0468b9a831b12140c641fb817207ea0c6cbf717c61524274818c873f0e7424d849d073e0e8c5f9887917dd07ce0368ede831b175c2e58189831a0f642d889a7051e1a3c5d8893312b2210c0f9890902de1f1c0c445b1893e15440c6828f09e205d414083d90d1e2ec42a485431266269c484816f179206241168251097e2ecc4d68e610b6107ce27484f1093639240b981f283132f245e7822b03122f1a3e7c5490a8616b42d78113154d0f665d88944831b2ccc0c6868f1762416415583d917a22bea1ecc18d20b20ae41558bbd17621f343e7868f0a92150c2d685af035e080c5f283d909022bca5e8cbdd0b362fa25dac4ef1f1a0d247e28ede80eb00b424f849d00ea03340114bada04e21920d3c1131f8e39f20c6c18d0d1e41640d38bdc831b127c5f68bb109362eb471b8bb5045e2f440c681891d352fb682c81a7851a4164499820705062ec41538e9b097e24240d38b1d17d7158410e41a7974a269a0c4c49b093e069c0c44be997ba2fb42ce8b6b060a2fa25f3c49b093a0b9c22782e48d531aa4543468f8a861a3c2e04bdb8a862f0615a85c09763150c2e0868f0a8617042748b410a4d2e9e211812c8c6b18d40ea4ba58672423c7b44b758f061e145534b73860a2daa5b8cba716db04cc5d24b6b835e28aa5b3cb9b065e2fc2347c4e90d1d2d860d38186969b068c7364b418a92154415582450936127c10081ff030d2cce2748526966315242a185ae965b126c24e83b305cd2c9e5b384c116d12c462748520960b02d472e46b181a61ac2496c49b093a24b257fc51505c63fca574cae9133d2bc6578848108fe) (q (ReplayFast.packedGroup 6 0x3a8414782ab0a4612fc0df81550e0106fe41f87ed174a1dfa0aac00f005a206c0c681bf0f8a1db40aa87da837f106c1e58d1882fb003478a87bf0f621e9c04ec0e505421e8a006c00d037d003e006809d0aca3f9c3a386e108461d0c13e880702fa20e41838e731d72003a183c747013a3f9c006827d100e13dc370842310721cbc3a1805300a212fc36f808516e9003e00688451d7e1e840288009001e00c402b809f10220b94068842b060e17a42c085830d3220bc3e686b702f615da068c0d11902320c1aa8c7e860f10ac24185e90b561a6425f896284fb027437085650afa3ad47fb850d0906149c15785ae813b0034029805100aa015c04e869b107e1ca41ec84d30ffe208441583e1078e09f4042877684fb00b40158c1c813b3afc029805100aa015c04e879d0e123afc00687a1069e1e542ac83d909a61e2c3c78793083e41c41bf83c70b0a3ba4260879a813b003402a8057013a211c1a7883707b2143440188250abe0ca204ec09d001a0f6441387210fe63c5415087db0eda1f140dc829106b10276006827d0e5e0f643e0809d100d09f62ac805500ae0c1c167850d04fa0ca6838858509a21482183c34f07b2134c38d87ab0ff21fd478a85b90ada1f243e9427d84fa014c016803100ae0d3c26983e110520f1c686427d801a209c1a78816839b16e427341858a1a148a0bec00d100e0b3c413400d8e620f8c0da85b7005a00ac018827d065200343ff8821069a414c3dd8835101e0a2c1bf830d087a0e7c34c81850fce05f41468bab0c49061614a83f282fb1eec145802d005e1f9c225828d039a3322006c3e304fa0ca40da85070b6e00ac018849509f200343f9834d20a61ec440b880b05160c342fb817d0d2207e436c8338801b0f8c13e83290abe3afc016802b001200340178031030a143c82987ab074605bc1468ba90fa607140f284f5063a1fe20c2c55f005a00bc0c287ad0fde0d3470e880d051a07943eb41858abe141c2db830715ae06143238699073e0d4c1a687ab074605bc145828d07d10e7e20a8e5e86a7157c3da883702de0a2c7c28225051a08243ef41858012014475f809f09f212540da802d001a00bc02a8b4f0c621b043158353069a1ed441b816f05160ce42b28c690b6a12fc0ee8b6f030a33121a9c00900a23afc04f802d005e1eac1cf816f199e0d4c1e6430789f212540da85070b6e014c016802f00ae113c5a786c10c560c1c23186e11d62200c3d5839f0ff205bc2cc8e0f07c23342231c42708461fe2227c6470d32113c20584270846397c3fc444f8abe3ac42e187ab05060a340b783e9844a08243e94329836a16dc01580310e521c6c390849509f20d3482987250e3a18ac34c8e5f08163ac213ec3e3036a141c2db805300a200ac017803100aa015c27d827d0e521c8424a82cf0e1638340b786a518921aec1948db284fb13ec1f181b50a0e16dc75f802d00560024006808504fa099c14a81c506b21eec7b48661172e2e541c986c1101e0c1c738435986b20a240b785ed1ed10d66042802d005600c43d882cf183109f604283e307d2112c13e87b50f621e9c20f8359051a108c7c28ad70f7d09f6015802f02de38fc13e828d0fb5112e016802b0fce1eec146844e87d3021428385b7005a00ac18583e9051a112c3dd844f85163052225c30b010a13ec0da8495200217e43d886731e790fa628385b70fce40043d343e39d7e014c028805500ae1e1c3a883e30f2e17643ce8f85051a1c243c4878f1d7e1e642b08e3f03ca1e2c1a6879487c73afc3a887870f32212c3c78e3f0f160f662138eb0879b00b4017803118d2128463743b5840e088a1d1c02d005e1eac3b18e1d0e350e862af84f9213508762b1821c873f0ce41a587aa86f30dfc0ab437789f639fa0c6c18d10410d360158031062e10941a643639d063c1a1aec55f11b90d6601680311d8a00b401587770e52021460f42eb859e05bc6da42d9805a00bc66a42c79f3e3832111c4951d3907ce0b7827c83df120c2e741e99f2e0fb20f2c28b02423ec20dfc05700aa014c028874c834f305465b8133194106363e580e50fcd05f624a86bb0c5a16d20b8c55f1dd102fe19c82851d49028e1678e0c813b38fc3c1409988461b8203cc741087a1d1203bc03318ee00dc6978d37177201dc05f807903da07bc04c84f5058e149203cc03318ee01dc05f805b006e34bc69b8079031612dc04e407982fa00cc63b807700b6017401b8d2f1a6e2ee40f28add030e05c403c80a282fb00cc63b8077017e016c01b8d2f1a6e13b40b38187013b12d42924077806631dc01b8d2f1a6e2ee404e807706c61b5203bc09f0036006403b807902e240fc172409d806631dc01b8d2f1a6e2ee40f681bf03ca02720accae31195054e2bc8222824b10f44b340d181a237f41ab8dfa81a30d741ac8df8818f2e7406881f3018d041e0be80e681a302d405b8bd680d715242a1806a819b17bc74b81331f9d032e01c803717a9031e05b8ba281830474554409788f6267a046c10902bd01d61a8843720c101b6225815e80d716bc033c4e916d6149a023c621167d010e0218fa506062c42021c0c100862eec7e48bae8087019c5d080c100d62fd4023846100da121c3888bbf17e22fbc09b80970c02010a036c06b08ce123c0234067818201ac5fa804708c22ebc01d80751776) (ReplayFast.packedGroup 6 0x1bcc4d4827189fe171a0c1c43108160dfc379866304da0a0c0c184df0a0e09c410485d91f0a3afc519418388160dfc21886f30cc609b414185cd0a6e15c42b4857504e21bf40d981b708ce3e144e089dd03fe0a7c0c144679f0a2872136c1e904da14dc5224463851a18da0c0c42b03023c2421581810b1210bc3758976830310c44d5818108c50e2628584f4830310ac21684310302264218fc3e90a4d06062c685150c1a2bfc0c083c107120c7c78543c18b1a145430683c088c710bc218897a889f15647b1859e87333edc7a48c1c86770a340e24337866e2dec5a78b790a162ad48368338866f0a345a78f85156a2df42b58b78844f16e43274027804a009c0148cd3181a0d1466641cf8e920cec141828d039e089c141802700521fc438f876b0f5e1b1427d869108ee207a113c0270052089c3e887150f4a1d6c2b1844f0d89089e012802700520cdc2b18209089e089431786490d0600b411387190e0a13ec0db81d4844f19bc30c8025005205341cc8773044e1d821ccc0250c32053401380290d8a11fc3fd4337804a009c01487a90e1a1d543db86c5036e19fc708802d0c66186c339814d044f11f419b41cf8aca3b940e787b30f5e1c3423187a4839f127411384990b72073c38f87d9102604842338209085a0e1481186dc839f0094013802906fe158c1cc844f0d0a18bc34b864b209e089410487d5039e1d6a24ec7e10e4e20642318830844f126411387e10e4e118c40c4499804e00a43b887dd102a08242b182250c8e2d3c7068832844f0094113871f0ed61f640db8121142d089e2c080290086009c1bf8563089e0e6434b8685209e192c1128227040a082412785550faa16bc1d4836688df01bc094444f804e113a231c0250242119c237814a879b093c2d9439b852e0f3219dc025004e00a419d883d0736200431b87bd05060a343be8e0d0fd613e435781b70c690e6e19d883d0f7a1df44118e3f0e550cee04c839b10660e6c24c85650f72207c18580250052104c2b184630d0219f432e8693067613ec2e08705051a40b43ad44999fce1ff21cdcfe7073613dc27c8760873702640128027093212743b8839b0ed5127624c8099004e3e14141828d093a179c40a80270052105c362869108ee129c23387a4893b0094013872307361c7a24cc0991fce1c643fb87611f0a0a343d481e50fa111de01380290ac2129a237c61906fe19fc81e44678a6214bc012812102963eb430b446386fe40f2227c67f0c8a40f429e8224839f395c0e7444b81fe3252004c009154d08560048214878300241e0443380123e1a151c0090545106e004908a85c3002417043f3801238f21c4c00907110fa60048e8e8637002418d43e5801238121f1c0091c9d008e004802280cb002403243cd82f60f321ecc8ff052e0a5456943cd8aee1ad42ad43cb81fa039a19ec5b9067907962b081e48793118421943b9823a268a1d9c5610cb505f620d817c817f06dc05f43a3856a2d0203ac5c500e9084e24f8212873f157c472439b89ee236a1cac29109ad0c1e2b1830685cf0a1417342fd89ee35da007c2fd001d0e4e2c385d280ef00d403b43658abe401a0bcc55f02f10d662ae8ab286ab16e47334353882e3cea1a6c58b11850ca62db839283c315840f0430784121a52173c5611f610b662dc87c884fb16e431542398aba3daa0f3c55d1e61072e0048305035e3a520dfcacd144223bc70e8b90831b11bc4cf417d8ac63d2a0aac5410a8a0efa098cc431b2a0cb46c7410b8bd23dd41a540f581ea26344cf83c5131d03d64c0897d0792261206bc10b01ae08e407880f707723d82075c6e706ca3fa2066c35100ea41842178998813b0094066406d89f604840db8e6680af090c793824680ab15945e085b280a710fc4c440519a02336c7658d0b095625da018c193045e095428c80ea8017081c128800a805f006c098402d873614bc1ca402b848e079c124400f876603d400f82e6801b142c265852080130034004800f1e2a1e9c7c2809c801f00247c2800f001a014c02a817c801f003c029805707ca00c40df802d005600bc6768cc71826072c0aa898d0ed900c60df800d001e014c028802d005e015c10f818d07ca00c4668859d08d211fc41282d9195e0f14036882c837f06340df8009001e014c016802f00ae33241f28cf90b3a05520dfc009001a014c016805519ce05f40c6c0091f0905f6150826482ab20fc0b7877e8063206c41d400b8ac23c92004c00d1e2a00242b2857d00160a3c15485ad097e1cdc39e8747174a1cc2005ceb5001900260068f1500121cb4390871701ca0a843894009801e014c02b83e5001a3c54016802f00121f9c3f187db0fda1e9c76d875c8013003404e8031001e014c02b815508160f940068f15001600240c681bf025205f20dfc00f10361d0c007805300a200b401583cb183a04cc0af8cbc831b20fc412877f106e38fc1a6880282fb08240be800f00a6015c1f28283005a09bc331861b031a051c653898d08fe267a0c6c821104a12943b6403182fa0a0c0aa800f07ce048421481bf041209bc33185eb031a206c3298030831b20fc3bf85f103c900c60068f151d7e00ac01882a120a606343e1878d0d561d9a0dfc00d013b1efc04e87b082fb3afc0dc81b70ea105560068f15001e014c02b83e50b7e15040be82a10a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x242a17ec933121208744d34221851e3ad44c38ebf052a244a0f3c1e704420a4c49d81e704420a4c14a894105fa24f419b8ebf10fe07945114337852623d217ec1e704420a5414982fd12823e1414185651dca23d425f8337074229a219bc84f1c7e3afc51142fd9f0a0a0c75c85651d3621fc4d88a3f144606dc24b85710412074451c8ee5146e38fc51e4221844209f67c2828d126908867c2828d047609f417e822111ed0bf67c2828d10a109f67c2828d124108ee7c2828d1295088610381e7052e3e141468eb912aa13fc2b885b70dc2102c14182211f0a0a34141856504763b9413e8e9b148638fc525427d897e2fac4a9423b948e2c4c74d84bf17d508862b18207092e0dfc1d286890c4e093c11586b30cfa12bc776839683cf0a3c75a8f85051a0a0c37081e713da2a1c4578ad5161e081c2b18b1d1c7e2fac0b78b01097e08947f384251ce6190c58c8b150c122c2a0f3c28f1d6a1b840f389df14f222a45708af71c7e079456c842515d9079e1478eb51f0a0a0c10681e7097e269c4848987043a24ca0f3c291041a0a3c75a8f85051a0a0c75c85651d36295c4e18883012a298c0db84970af2074452d8ee514a238fc53041d182420cf432841c193be0a444e14189852a0a4c4d841818ac6219a0a3c15d02b6051c00483d70865051e0ae815b00123e2a005cf15001624ca077c28d00e310a42e1400b851a3e140a38f15051a10340388b87171605bc27c88e1051617042a38f0714b606d40778aed040e094400581e106b2191c25f8b890c62142c75981d081df0a3479b82990382178484b4071881a3c54038820701de2e44128856f1e2a0a34476828b16ca0e945d5811117b103be20684f902de125403885b91e2a03bc1bf818115d206244c682510ade079c11c844f0d2e190c25f904f00160a2c23b4189881a03bc78a85b900e20dfc0c08ae906fe05bc2b08495040e16e478a88ef051608945f586470c8612fc3498627209e15ec2bc8b55066e3cd45c941819e2a118c59c816f092a08e435286430966002c14588ba81df0a341b180711e2a2da42b7840d09f2158424a82070b72295c0da80ef047219ac352827d0672164c59e40ef881a3c5452b81b500e22da424a838516b20604323800b0516233a038c40d028e3c5414680710a5e14e429e838506fe2d940b78ae116b23cdc14c8f4104220a942c781b314ae060432388cf1eae0a2c0778f2d0441060627c8b4f04fa0ce459e84bf1e6a2c9a038cf1503022d940c0840d1e2a05bc0388ae1081a13e40b7849507d6102c78a828d1e6e3d0415281b30236062452b88cf051608ec34c863104fa074472b8b3c84770fc41f6830d08560d9c59e418987d6051c21440719e2a0a342318b2515c2233c79b8299051602140e0807102ea311a0c0c40d07d63c54146818115ee06242318ad91c7e22a20c4caf702de2bec2b1840b03122bcc4c6846715f206fc56c88a90516219c56d83131caa08ec0e0907302ea0f6c6d641bf859e3b9c2594181881a0a3478a83eb05323d0479b81c102ea046c17e89a715d2158c20585e1037e263423381811c820fb223bce731189119e2b1856b08231ab4341839685fb3c5414684630bc20bf459b88ed06a70a2c042835285fb05bc17e8e1d11750fae14685c2828f0a342e183eb1e2a10942088b25119e2d940a38a0a8823104478a89a68823104478a88648823109478a896b07d638fc206cf1512110fae78a8932853f0a3483441479c7e261a083c085083e307a04ac6a905260a5c512400584fe3d6c2a882190545000e0a384311e0100060c880050c0602540008003020d09b614a8f42830715d40a385eb086216dc206837f07d6137427085cd0c161bb20a3c1470b7e155c2e182830dc210c437985d90c92198c356828d093e104413589eb150a2c6c0c1816f097e089474d85371ce6245c2e6426b824209aa125c12114b9051e0a3840b0862092a135c6f30cc609aa125c6f304e2198c7c28283051a3ae44aa824b04d709ac29e826c828f051c133c5d91309051e24c85c10aae3e140a3811b081617641338467053e046c24e446786fe10c42ec857508ee055c73b8466853f12647c285d915a60d8c14f449d9f0a3d044ab426789323e140a385d90cc6099c090849e8933051c21886f30bb209c4331828d093204841258eb9093d126625284310de6176413886ad12aa39cc24e8498894b051c21886f30bb209c41468ebf0cc616dc125849d093e04845268b1b161227ac48b81b5092a0c34853449f90fa225c7b488ac8497255409088951ed221ea0c1cb1b150a0ce44f54147828e10c40c1828d05061bcc13889550bb21924356824b093e293428385cd150a27ac58d852b0a6e1b3224fc27112aa12762bf84c91d5a0ad4731424b84963a6c24cca8513d612fc19c8b1a8497145c7c441478496060c21885d9081614d433e861706fe3e1458d855f150a22b41cb847f028e0a2c4f5424b8496102c14f8431053214d433e85e10b82155c1bf839708f6340a14fc4310de617641bf8f850b82155c23b8649053d11de37985b70aea173426d85070d7e081c519429f94822bd453b88a713ba141c0b7828b0b9a14dc112424b8306176414f837f08161ab423b81570aea0d8c7c28ad31636092c4f584bf06722a1223bc1830bb20d8c233cf85214a2c2214fcf850862) (ReplayFast.packedGroup 6 0x206141818b00ee02040238054810333c4018c283032e325c66f822f1f9a08bc01880e7070a083c09181e880ef01dc6d88dab1b6e359c6dc8da31a560aac1768193045e2c146d240518dc210947f3800303ce3e14146856516de3a6c147805101020bf473185b30b0211545a18fdb02ee0a9c6f68df7094236c2040c28f1d3615945b786e1084a3f9c001802d03ce3e141418eb900aa011c2c082fd1cc5011e023814904e202045a441498dde1bb433f8e13013e284450189cf10ea05f4506409f836e3da47328a70810314142e6855b04e215d457240558b76285452d8abf17122bb45a581b709f217947b44047808e0f245c040519d3615945b781e71f0a3ae4704852904060aac72380551ea22f1400d809f00a1000e01681e71d722414001814911da23a444982a11c8a0a3c7b488a5010222020a4c905005a079c370840b1f0a054c0a681210496198c2f581491fee3ad421582ab1e460fbc1868eaf16750526482802d03ce054c0a6824b0cc6186c2f586610cba000c0db8f8505061b842b28149171e3be459b866516c90526090840b0ca62d4c0a48b3706ce415c5b24149810a13ec0a441538006241401681e70dc2102c7c282830aca3b944b28423010a054c5648b8f16ca3da4330865f0cc6197433f861b1c5605f40a58b531c2e2de20a9cf851d6a14341558526829b000c482802d03ce3ae45c38b8315720a84722828f1ed22bac52c8081897e07c2001c905005a079c3708eb9000623340408153029a2c8c2128b5a82a71b842118b5a829b3ae40f3802d120a000c46680810dc2102c5b18b5b1556125c27f8f690cc23a1c18786f5167609c45af843508e22d5c70b84bc81032d8c1258e870dea3e14141849709fe09c4218806d16463f9c5af406d836e13ec0e6400390be00b448281b703ce1b842058f8505063ae42b2806d000602045c18ac7171a3b947b48b350cc2197c33180850cba19fc30d8e2b02fa052c5a88e1716ed020675c8f8505061b8420581e7005a24140db856500da000c2c881cf125e13fc2b884970b7608247b485630cc2197c3318e870d6e1914367861b0dea22dc112816b07020e0c1be827102a611c421b8f4f029a020418881c682a713fc24b8b7f0bbe3b9437b8b2f0d3e0c3c220400386fe04840018b8d1582125c2b8820903a101b60db8ef9084601b45c18665166901b62dd84970ae213fc0a98ab900da2a4a0a9c1b704123da40a981d10cc23abc59486310fc9054e0db85bb04123da40e88661165209645a3402d9f0a0a344a98f85051a24847c2828d02a624d40bd84bf1f0a0a340a9802d03c60ce435686830476157c370840b0506081479541e393ae0a844f6402d82a605ec25f823b1f0a0a34370840b0506159413e8f2b0786078c10e89e71dca27841a582cf0d5a1a0c016421d8abe12fc19c86ad0d060816821853d17d5078e0a9817b047609f479583c31f0a0a342af84bf03ce1b84205837f02e2078c208833883c70dfc20589e11fce0e5c4f486830931054e11d855f02f612fc7c2828d1d72255424b81e70dc2102c2bc820703c616dc10e837f02ae189c0a986a50672081485289b2843b3e141468eb912aa078c27f857902f612fc11d81e70dc2102c2b2821d13ce108c77289e913c20d2c16786a50d5a1ba434185cd08d200b210ecf85040e05ec25f828317d5078e103817b097e08ec7c2828d1d72255414181e317d627b44f3857d1fee111c7c1845120be27a44f089e51146278a0f1c2070af2157c24b85b906fe189c0a986a5067226cc72289ec82f708ec7c2828d1d72255424b82830aca2dbc147821d02f62c541108ad513da2a1c2dc837f0af2158c58e862702de3aea0bdc21d1d3615945b7823b1f0a0a3475c8955092e079c370840b050616dc2b884ff04fa0bdc1b1855f066e081c1ac8a4713ce05ec0da84f9044a39cc3238b030c721adc36081e306b6103a19bca7f06fe055c19b4363950615c424b8f850506081c589856306b316dc1bf86271d750bde11d821d1f0a0a3475c89550ae2079c370840b05ee2c4c1bf81571ce62c1a17bc56516de08ec10e827d1f0a0a3475c89550ae23a6c24b81e70dc2102c17b8e630b020d64103816f13ce279419e843b0dde09c21acca2514fa0e6c19bce7314f50bde141824f056a148c28782f714fe0de453d42f7840e05bc1d289e6843b3a6c2b28b6f1f0a0a3475c895503ce0d6417b821d06c60cdc08882a9199605bc4eb817b13650cde7c2828d1d7225542b28b6f1d360cdc1ac82f706c6079c2d98f510a520aac1d0cccb1a16128467f436395a205ec52543598dc2108c766817700c6016c02f826107e60f742c08e6285ef159419b8ee51d362dbc0f385911f0a3ae4370840b039e0a34294900f056a0ae41558e471b8236846b48dcb189e371c0cf80af0202128417b87e9098d0cde2b28ee51f0a0b5c2d982fd856a14a2147cf85030a097e1558eb484432b541038a86843b28940bd8a66840b278c53d8339160d079e7c2828d05063ae42b2828f03ce3cac2c1825d16de097c18284bf1d7e015c01e8ed307d2149c27481a1044203cc1d585a5040a252c49088f7043a254a110c1e70b06159412f8eb9051e09747958b6f1d7e015c01e83051da60fa400482c10a4e13a40a384bf1d6a3e1414182211c660eac2d2820505fa0a5448c88f1043a)) (q (ReplayFast.packedGroup 6 0x17343788b4f0696272a004c0450006125401685bb03ce3e14141856504121584044806b013a002415485b30b5e12fc2b3834b0d4a38bc3138ebf0d960df44dd4009813a000c03582cf00861b847c28051001e10a414181e7005a011404482090012143c18e906f09ea37ac0d982691c5e031c43b83c510e5002604e800300d60b3c7c2828303ce00b4022808900a2003c370840b1d7200242d984bf099a3db402a82e91bd611ec6f48a19141e0b6c4ff4009800601ac1678f850506079c01680450112014400786e108160adc03b84bf1eda002402a8d831bd611f43ba407785fa3e12004c00304c205dc7c282b5056e098c03582cf0506079c01680450112003c2c88eb90dc2102c0e784bf1eda002402a80771b0637ac6e78daf014a0be408181951c490276001806b059e010c3708f8500a2003c214828303ce00b402280890b223ae420581cf0aca160481885ab0b5e386c0b284bf056e0aa415a80811b0637ac6d7805500ee373c081816d1f45020615a8eae80d73e1414181e7005a000c022808911f901460228f2b000600b40f386e108163e141418eb90846014427b806b013a08240408871140e280c18581210a063afc4dc4081841212542dd808110f621d4383886b0af20dfc0a3833d02f21a5c35085e88103031c7178080818f1a94321834b060e12fc1e6409d9396273c43489d3138a157c1bf902d024208342bc901c80d716ec0db808900d6198434c8269041a29b4442902d14e101ae31880cb00d62a6444587e51d5d01ae5a7834b06ca12fc739888880a31b8421180451e56003c001802d03ce3e141418eb900d60144044c209174a3da425f86610cbe16cc5a78645049e0b1a035c4950b76271c4ec886d13ea27bc4f882090ac215e41bf8e39046d01160358003097e3ae40f38045005a022404e80c700a1032e27c849506120ca481984191596391451840c7836e0f0c370840b1f0a0a0c063888915320d940b8866120e9031e2058309018e2ab444a834b1ee20dda063c30909f206dc24a85bb0a0240cc81786bd0cc21a64352866d0d6609a41a584ad0a7a222c55286791c560f4c04fc37b156d027603584bf0006003c0228495005a271c4e484f713960d2c75f86a50a1226ba044cebf0112198475c81e7005a000c007804500d612fc5d288f9169e16ec27b834b13f626e45038309037240ca044c06b097e000c0f3802d174a0824022800f0dc23e1414186cb04d202242118ebf136a26dc4df8335137102260408ebf0975020611b890080ef2e9401c80370ed21de43b2850109621acc351834b0edd01ae0078529000608040bb8f850556079c16b8f51074101167c2850f008a09742d48840808b011473940558ac2082427b834b059e1a947b98e2f09ca09a2028c00f1245011e4458085139501167c2800f0a1e41f41a88f5103ce149c15c82ab197206b40228ce91996305c6818481065a1b5c67f82c51a0101162c88d03090201144ed85de801f079c2c88f851d721b8420581cf051a0c9c00783511d82293c7578e7306ce429415a82b905560fa40d680f9008e010c5ee8bcb177a2d340358be5018e1c44065819705e60dd2023c50f1ca6403482984d9003600840e2402f805e11fc2408df0805f361c23d8d84801f3ae47c28051001e09742c886e10816073c0f38003035a16a415b82a9056a3f9c0238283005a109425f8ebf1d6a015422d8df31b1236c46e88dc9020602d423f8195006e177c37c86fb0be60bd41788858801f079c01680031fce1b842128051097e003c2158ff7005d015603b80550102284421b89fc810310c421e89fe80ab0154500842f143501de27c8ba500ee0154562842f154501de03b843120c501de0db85bb145a2aec54d809f0bca29c2017d061005e2e94499807580ea10c44b8402fa0c2242403a843113f9003e017800e80631434293402f8dc210947f38f85005e097c22d402f8dc210947f385270a1a116a007c051035a13343708425064e079c7c28eb9051a003c26c8e09068a0cfc7d2801b003e00840178ebf038a03845b084f500ee147c67880311b6236e46dd8c4d1a8e368c156803905de02cc0c9809d1acd00c60cb80311ba2374c6298d4b1baa0ab401c82ef016602746b640319842065c0e480b103fa18ec74b808900d232aa007c565006216042d78f5119e23e140f38565006216042d78f5100ee01443708f851ea2000c0d684bf005a079c2c88eb90816073c66a8d091a22065c15582ad19ca330405a808104aa095c1148ba5008e07f466f863d006e08bc2f98c9705da003c68940818cb21ae42ef84811a2d01de67881011a120ab46604047899e3afc0c540319d723e1414181e7005a000c7f386e1084a014425f8ff700623cac023840b00ee2e9448488f511fa060c4814077909a24cc0978928806301442668eb905d2000c0d684cf097e1b842128fe7005a079c2c88f850816073c2d08f5107ba03e4086811701023afc7a280570556039c03b803112562e9448040318dc210947c2828d025a00b40f385911f0a3ae4370840b039e00c2073c187047a008400e83910b4900c60188dc31bba35e46ef8d331b9a354c0c782ed016a04840a840819fce1b8402884cd07ba045c08680f91f0a3d4475c82e91fee000c0d684cf084a00b40f385910816073c75f8080808f011c50a8ba5157d) (q (ReplayFast.packedGroup 6 0xa4e23d8d3c851f08b41e5427d8902356a13acc39027634ea04acc3304ea3112004c91d0012256202ac055012a29e213ac4ab187906f60de829b1d1909c613a8af084db09b4138846908e2366213ac47508f211cc6c9426d88ca09b2138ce0308fe367a136c47308f2366a135c5d910c509a642f886309822182131c9ad12b22514072898684c3244c48680e5121d075e28781d71d5d023e7af808f00e60daa0b4c6871dba05a2073ca8113d22c5c56780e704a20eca0eec261198107260e48cdb03ba31b2130ccab0266308212fc50b1fb2239a12ec4e900ce14820ebc1d706d10966275852684af3854136424f8032234a074c5e301d2032464c40cd8646106a03ac0cd20c201d44bd423b883e0dda107c3c10699014e21e805281b303641074189831208ea125c49b0711090e2dc853e807300e40198c84847b267c1dc8ae8847713bc274836a844340ec76a840482fb0f640be8b1f05222bea0bec3d914c902760be809d117e10fc468417d91b2238421c88c4826304c40a1c22102f904f611d813d197e04d4654413d828604f464c423b996e050c67d4169998205a465541cd9fe203ea0d3c1a7039a326409d8c0a83a3074466140b591f20a244a340a7816a029a11bcc9f0266304a113cca5197604cc60d4221865e0cac61d421d978a3bca10dcff10581083e03782750251079e4318857109e039442841b9837232ca0e6c1a7026e050460440b5816a07320f0c1e303c235fa0d3c1a7197d050e0a181371941066607e819883c7078c0f38c5b0266355a0a2c13d028a30a20f1c1350286078a0e8c1d11a3d08366598ce302823042102c12d02f506e664e8133182106661178000806b00d40cc406380c606e20fec05d00b20f820dcc05f07c1069e6548133183d046608c826482f706e40d3817b193107c6031854c83d32dc45cc8b6d172d079e0a081371859078e09f8c3083c3310c09c8d4083131c440c440fb81f632dc6058145197d03ee07d813f0286307a07dccfb0282305205cc0fb017107460a08c22839f34c46eb82311b7d06a64988957050a241a0cfccaf196a087c65b417399ee33ac10f8cce816305cc0d48eff0aa900a60148025183102be05780b0833300e40e740b9990e03f465a40af816a02ba058c0af017202c461f40b7816e065c0cf8dbc806f00d401b803318e502de6d481991bc5024e2388092815f074405780b718a1074661a80b31ad5029e0e88c7b014e30d2056c1e103c602cc0568c0283c730fc0538c7c83c302bc05b80a9180d03ee08080fb1919074605780a9180905960b285cc839f00cc63a41cd815602c4601410381f6040c64941c983b6077c63541c789de0d220e0cc41027234fa0ddc863010a241a0dcc1a7027e30020cac58b077d064e1048285017e42740f0417b8272302a000c1dd000105b60b6817a831711347e5418989de13a41b4412f8aaa04bc27a41838846100a028c55f0ac6224a022c04500a105f66c68331187d05ee6a184811abd05b623684711a7905ae5d6895882d304dc68e41658aea15c42b98ae481cf0824073405180a227b20a9c1331971027e42e88ab12a101ae035809f134105460a88d7508f635ca0a8c48108fe37820a6cc21195604ec68e4149807a00fc121412f82d2071400b821a822f089c34c410d9c7e254a073c207159d032e0908287201609aa03ac46100e9031e71f8994814b04fc660409fa10e264a04ec43b087a22f2049c48108fe3802044c05312e102063728b0c80ef0254533406d851201b2035c06b133210b44c8406b886a10c44c44055923e0a5c485405193660a5c4eb404583120702016c02d16322bcc1488a5e805b00b45248297159d00b614a82931475003e0078de708e235ea007c46d09023602004c29505222512001ceb90012003c7c2828303ce00b400180450aca3cac0288055011223e202ac06b0506271c54a8a6915222a5c3a78e1500a901ae2be8eb5055216ba02ac271086e10d45448a8d010238a2004c051008a3cac001802d03ce1b847c282831d721594004805500ee0aa42d985af097e159c2be8581012602745398a7514de13fc21a806b0b99027624a82830e9e19847438b4f0dea0d2c04e8ac311220dec27f806d156d027604e8aac80ef00b402a81b7001201440228f2b0006079c3708f8505063ae42b28eb500ee16cc2d785810126027c44a8a750e9e19841b28aac813f12fc141806b04e2027c539843514dd027e27f84bf036e13dc24a82830e9e19845a782270696027c25f828300d6027613884351251024e0db8a7911320834134866106ca2ac203bceb500aa002400184f700a201147958495005a079c7c282831d72093c15a8093013a01dc74d85230a1e029453c8395146902960db80a514d610dc47140a5836e16ec1ca874f14524134330409d850629cc562874f09fe0204330830f1539024e0db85bb050629d456580810e9e2a84065866080ef12fc7c282b71d6a015400480451e56000c01681e7050624cc035827108e211a46c3406b8de21bb45a78e1306961d3c5364055801201440228f2b005a079c7c282831d72274c4e289d10af2015412782a9056a02041ca8eb5139226bc4ea830906de10dc2888e9b0376024c1af40558012011479589c51d72274c2bc805113a2000c0f385650b6616bc25f857d0b0227544e684ff086a) (ReplayFast.packedGroup 6 0x3040be851f069901be000802f07f2093c1ff82ab056a08040ff80c10b7e142c2a085471efd0006000806f005e030c05383bd01220c5c0e040af9c3e16fa053c2a10002030c0178eaf032900b64a3829512210006037811100de00b415083bd022a00bc228811903e20454150845308a20fe41278a531dde029c7448ef7031a0ca4000402d80de00b473a82591d4614a41258fbc805b01bc08880c300de00bc0d381e9037205ec1fb83f50552054c2de80d7015e089c75185291d7e3abc125845d01ba00b42d4833e81bb0e740d8825b0426381c0c3833f01fe078c0c881c6818701bc01783f901860adc2e140c3805e0fe403780dd0a4e030c0c683291a3211fc65f40a78562029a0e0c4251c3e3b9209fc5990b3a376a08ecd61068a3662037c03100dd036628680c19f320b6a055cd0519d2340c04bc59d012d02067e08fee80df01bc73a8f1701ed01be757802f01560fe409f806f061a0b0c141842b0a4e412c75f80c304e2267c57480c10102047452a85950331030e78e825e80df02ac16082c3005e11bc00e86b101b201bc1fc83ff1d463e641258ebf1dba402402d80c2815704fc0e081b9046e066c01781a707ee07a416082c308ba0e1c1ce8ea3015e089c29485bd04963afc153823f042602e45b081e3038e0cfc7e080a1015612040c641c788f60a6a0e0c02f032b11741c38259080e10941874149921a24d448f8199128904fe071805f00c203de2948fd709a103a61298640818707141248e5308b900be09680f7005e0aec15a80c3022205ea061c0f7005e0abc15a900501ee030c01782b508b6022c78780190022005c2e085430545027e14b895680ef0314850407180ee070409f8135185d00be07b812d040600bc04f818901d20ae40468fef00e204bc0e3834308b23a24073412f88ae3fac22d40e9825a03dc017809f031207fc11b81e902a603a41508e891fd6391c22b81e301ce08ac49a8937127a23d4191893e81d3027c017812d01ee08dc0bd8195067e07a40ff80eb034e16f40c4815306c6116c22c83af075a0ea407481490342084c18d84c481d304bc0be80e906260b8a0cac12d0b3a267c23d822683130acc155817a813f0d8c07b82030116027c0c482b904c106261018f5f01160d8c15e8f9b0a920e8c750845b01d20624387409f84063c3c1b182ab20b20b1a017c0f703fe080471b809f055600bc150824108b60d6c0818f51032900be07b809f055601640178e891d423fac2a0854908ae16fc073842883af166c6a78c650266367204ac1bb012a26a20d4c47b0b3a06ec61f40e7a0a60c4c37181d6805f03dc04f82ab0406016485081ff01d211647a8845b04e216f40738339005d039e18981c703ae0edc067409f80b238dc7a8809f0542116c22c834300e1027e09680f7040642841b180591ea2148425f81a9133e027c08e80e7018228141738b5e835319d40a8827d038216740d441f181ea0cfa08cc1f102310d8e286850f08b506ee0dd896884930a9c0c3858f049103de01880f686bf0a2c14389ea868717042a08545077e3824829433982fa0b8e2ec899912b225ac1918908826f04dc61781411a7d04de09b813b18810a5e090899684c317042a18f9a81ef3abc22d40f381e603dc00e80d51efd08c61a18ce6832b0b8c0ca420d84c2098c14b82951269029e15480fa8003029c7ae8001041900b61138ebf0059000664a800104623372016c47b00590c4655e8b5d0622284a0e7c339039e34d41178dc486930d240ee433f867e32f213ec48108fe3184099827c86b715142a5854f019d0d66681848108da36221a6c59b03a103a6001823c805300a46438d8b01d10d26238846919790d160998c628157321c0558c668687304c09c8c9e868332b409c8c228673073c116822b1a59016607180e100b23f52080ccbf020233ba13ac33904ea30da19cc135027e30aa17ccc8d19ae08c46744275827234e2081c58f00ad03fe08180fe83c70ce465840db8716086406d41e199de327c09d8c12800334642258c9518e2000466e414583c2078c0a282748537267c08e8819103a0be207fc29b01fe321a19fcc1d0266329a19ccc0f0266326a03bcd7d06723552022c04505120a2c03b419f833e04fc609821f18190ce60998c58866f332c10f8ce8866b04e461f40c18182267a17cc2f90be903b607180e11ea203b2197c2f9079d0cae0b784f903a90ca6239847919790c8e14481b7010a13ec36d42ef85de0dd218ec2871c4d0c465c28e3f16550c3e048900f20fa017402d85290a161342184cc570612050409b8c2a86130c2469c430d99de32d40a08c12861304ec61b42f785ee054a17ac5fb01f5023e2878f5f1da2023a059c0b306e5074e0db81d30c5a1a4c71786d280db0c2c036828905e90c1e2cb830685db0a1c104856305d90bfe2b482d885eb14b417a42fd86da0bfc4de42f78b96077217ac5390a6614ec17683f0849b069412642f184121574176c5bb09c50ba61c28678846f08dc65a42db80fa41da163c09101160d0c1a08073068d095e12f852683330a5412b86ca82a7328c0a98c16814b33f40528c20815702ac0cc41c98392338214dc1031979071e02182c9038d0986130891a8127024c163429388fe0a4a049c09305350b1e0498d9b08da364a0fac1ff03e90b162d385a30aa90a6e23d84691b2d)))) (q (q (ReplayFast.packedGroup 6 0x1b6036897e816b120c02a4089887624a2033c1f7011207dc029843b12dd01860b7806680ab02d40308055084625fc150800300d902d60308055016a031e00182a103cd02d60308055016a109c4a3895d0542000c06340b580c2015407080e7205a1a6432e812108160a8405a80cb01d5039e09084d312fa0a84001838505d2249c49d8985050e15ec17840e18542252c2dc850d09a6109c205894d126a000c49088f720fa255c1038085078e2e7c84940cb850e02140db8a16818f24dc0728968816b23dc47e88f501ca0256001890680c3108c02a806110b6015403084270b72000c432885710a62144426886301ce0dfc2f482090ad21a5c111885e80c30184211842712c224044bf80c712550186213842308160384001806106fe02544a3892301ce02d44b481211e4615a41784095800601841bf80cb024240b434c869d0cba1874075828705da15a404a40eb861623cc11d892e819723dc086892080c3252c493895d11fa039c18580610b92032a070c40b130e05ac4b58d510d2e19fc1bf80031eaa03841cb83530d2e19144f68a21060e0bb2070cd510d32197418589d504762b2202ac42708460154073885b10ae214c42688490bd21a645a780a310bd029e43e80a311d50156211842701c201540758a8f13e20a2c14680a7165103ae211851b1255015607084270846015447c892305160a344b280a78b823ee40b7854702ea359433b80a70266311a053c28b02de38742fd8d4480ab002c21184270616000c14685c11f72151c0ba8f070cee029c075808501ee0a2c60a8c590bf604442ce805481ef13ec2db892f1216125411d8507036a38c2075c30b06fe16dc479890511e2125427b8507073e1a0433e86c1047206cc79b88f481c3109c4ae8423084e249c47e808505160382073c42b0921038647e8927051a260c2e08fb902de151c0ba8677188d0376353890881b7000c4c24021a0320082022c2af056a09e2021c04300890366021905081af010c16240d180864032067c0430429033602190308187010c15140c18086033a05cc0431fd102c60218f9a815b010c36a40ab80860682036c94f132d0186090806c8043006c010832107c9007e07080e3003e018416840a7920e25a44d281f31261025e4b6897511f638fc49240958376052a040c5690ae6235a03ec0cd081101de16780d080e7073409e40678abe06fa021cf990a86170459982b91666019c02184e90a42000c5b9846b0319019e58885430b822ccc0018b730086000415c870f02b1010e2a1804300e61702021c06700ee108c21380430a861704146812c8087150c2e081e916660a3415580430006126c424885110be09a40c94077884e403c599407385722cca033c4e90a42000c033806101c5010e021889311160b3c44340718512074a00ec979003a24e2037c35705dd011628f84f4803b252408f897a8003008c022855109e2000400e827f09d23fc424d8edd00b601740d14045803a011401180011d063cfc13f84ed03863c3c8068fd10c9901160118ff11dba017402d80f6805f00bc116822b184a348c0998d26805f00bc1178c4f1ad204cc6a4402380023c5400e8023000201140378077021e037c10c8ea304fd01be03780010046007402280710002008c7ad8f171e7e39d4159807301b602042e08eaf0a8e055422d827f024e0b842688aee80e704247518f4d01e101be00e8023000201bc038ce8304f501be022845d05663aba022c01d004605ec088801d004605ec7a88071008a015613a851c808b1674037899e805f34a461381331a4900ae12682468053082c2df40238052008c2a884f100020a3413c40298002008c02182c900520a741fc845b20a600aa014c00104e6008c27482f51cea3c5c1598a2b0a45008e0008029004600bc73a83f91cd600ac022845b05a6414a017c02900020fe4017802a804700a400e800107f23ff47358ec306c600ac03e8023043200bc13c84f3057e07d4022845b20a6131417d82d2808b3a247f580e7025d00be14e82771ca6116a015c3f901dd00a62e1801d851a00060178029008a016402a8e370002080c0ff90a11ea205141fb85c101c204442a085430a8e007400b81c5049613d4037802b0a1a08f2037c0710cea09f4149847b06690156014802f0002016402280e301c23d440c68017003a017c0ff833b071e007c03082b9056a09c412e815104fa0fdc21285bd09ea06a41258e4b0a1e147c0eb82e5012901162fd8029805e00a40008045057241a48074045800200a415c82b3200a00040ff802905760ae402a8231018a3fbc04682b30b8215042a3824700de0114055406f99f233cc2ce817c80ab37940148001006b0ae42e1402980aa00a40178001006a04f4212900e80ab000401780291fe200d60bd83f901f500a6000802f00523fc476f900f00e60702014c001005e01bc1558153056a08dc0ff802908a23a2415083db1c8e0cfc0f1859d0456267c56f83c515cd00a600081ff055601bc0a982b5046e0a0c215802900aa05f42ca8251029100a6017800100de069c0f481ff01d608042de842507ea0aac15a8237044e02b404b833f07b60ec41ce858f075a02e4081803501620634285848120de00a40cb8cae80df00bc00083ff07f2093c03781ff01b101be000802f07f20ad418682ab1eba093c1ff806f03fe) (ReplayFast.packedGroup 6 0x4e7af8012802f124c07040138072005c0098064808b3d442494039802e124c009cf510025009e43788f6802f3edc009c1a7017a32a400982b9056e0ab467181e11a0e009c64a810902be00e4114822b01e23d1c66e801701aa396c1c9809b210207b42248281029a172c0b54039834e32a405e80130572338c15b81e1055a341c0138c950212057c230819b007234642ce810504aa195432c86690c7e199c68a86d103f60cbc1a881d9073a1b1a01cc1a7195202f400982b919c60adc0f082ad1a0e009c64a810902be121c0a682210b9600e40b58945042201e201cc18b1dd60e4c36340278336069c06480fd045a0a3c30786570d8609542ce8d191fde1184243814d0b961772009ccfb0272307a003c3e7000e012c026816b0006004c0008ae9025a0d9c03a816d1f6e32aa009c3e7000e012c0268987082a05ac001812d064e109c030863701020c546ae8ef301763a2c15a851f057201647048c79004e040405b8d4100723564054806e800f01144998561092a16e4025898706fe004c404880513f22c0427c816f04120a140db81e500ce16d44cd81d5033a014404385fd044a0b9c31486470c86048c5a78e2f0c4e129c7b482cb000e058411981db00a5019e142820902de158475e4053895205fa028c06905cd004e4c3893300a2004c0514051808a01440018a2080a312fc2608eb7143d012e1f38004808b261c4b5834b00271ab4341839e8023000c4b4400580060014231818d009a0014231828d0016000c78a85c10a8200041b3807504ce004407685d9126233f4145809480231764498897901ea06044cb400581de012c07783eb016a035c1468fb902ea001400585c11d7e15142a38677006e00444bf895d11fa0214610843d00f900461468ebf0b82151401b800b000600440098905120e23ec480812511f100de0018eaf0a1e39cc107820101720b7c26840138516387460a808512c9004675f800b11e624ac491830b01ed0016036842b051a3ee400580031e2a01ac0ba846100a2014c0338eaf0a1e023c1f585c11d7e080c10080b90a4241bc06b854706d60db41b884f305fa004c1f18e7b000a011400880d301f200dc044819f02e6336460a8cf51992063c17980b281130224495406d851a3ee400183eb0b8203bc06b80b50a8215142a380511e0e19dc052848902b600fc68d806d12620c4467e828b120a27dc1ae8a0880db029467e8c21027216742cc8cab19e234840d282b109aa01b206bcf511f6e0152068c41d083e105c0c6834f12fd033e2a08fe08197341c7408cb8818715142a082dd077500fe006850b007d025e12c840080fb013404b895a80f30a0413d82b91d45019613880e0809f024c070404d818e219402580e1000609aa025c0c70006218c02588570846216c2138853009a39cc0f5896710bd013602588571092109c429884d097e013402a8fb710be06b47b6816f059e3332026c04b10ae108c42d837f084e214c20583c302e2217a025c00310922134063886310be0fac42890911d7e2ff2008c01100c9012600880c28083004406540218022008201fc011063d00f6008807c807700440a3400580220012017c0110395008e00880ce802b00441f4401386360046381804b009201040098011002a00ec026804f005e06f4001828d07d6170406f808b0a8215142a3803d053212e42688023084604ac13f818915dd008e02582990e06004c0248041009e057c01184c3031a2a7c049403d851a000c0258049009a09ec7648ec304ca108c0af82bc805f000c75f8013002204a401782a10e661cfc39a87390e961c0c144804b00920134027874d0bae010401d8569033210ac1b6818300f100be75f8703005e1d4c06b875f0eb21e043ab8513050e09441ca877a805f1cec38180490022022c39f8289009a012c13280130252037c01f803b007a03940e7802f0572039c0e480d081cf0a4439a402f8e0600fc01e802f046d039638180490022022c02680130252012c06f804f03120a9c28984d10309035e3c2875900061d7c08f878080db035c513401d84c6007421e806c816b121405a40b3865a02ca070c003031901960ae815b00c901de4bd8077134d027615582b301c2143404e40e18556000c2e0854101c239e204ec5c10b86150404e40e18002031a068c79f01ca1e42053c055092502760f780548103109c29383151de614a428584d90606006c268805b01150186213852701a20c52028c85f00a2002c2318f4102363cdc0d983eb0816108c14682a51096141c040849500c222cc439824311a101861468f3700160a94425850707d6108c20581b31e82046c231800310a60df424a84f706aa237c4478875078e0182040c8c7116223347fc88c90d92125408b40518006031c04080e1051a002c23185b700a22274463888b1162233454588c9070a10ec1da86970b86102c76c405188c6002c146800300a2229c44f889b114a3bec11a88a080a3014400585b708c6000c0638081013a235c44b88b911d60df410384950c4e1a94053409d80a2002c2db8463051a000c063808101ce223445988d5040e08d424a8003018e0204468841306fe0cf431386970d4a3b641a585930139039e426800b08c6081c1f5840b10a60f1c1be85b702f2217a070c00303cd031e78a80c68103020446c856d11dd032e1e883d507d1)) (q (ReplayFast.packedGroup 6 0xfac156800d1d7e056c1e3801b049e341412c803f1fca00ac10640198846006200dc4230026396c0c1895d1f6e257c24383c7194e346409d83988033004c02640178032108c18b80af1d561b8400f8edd1fba07f4053400b8022175c000c04d0002001c06e89868003001c4b5800100a223b40058017170d00060008007818e00340184001800625ac003800f009a00044608998801f000c0078080802f0c5c21280031182005c0574011809a004400c801b0006027c498809512ae0b9c4d2401b80220064001893120d223047728425062e0a0c2a28e210236006c00bc001003e3f7400b401b90a221f447581b7041209bc3308b4f0c6238347b2832a802302540268011000624c44c28e3f134900564a9892f134a0bfc4c1400f809a00360078f51002a002400180230002003c00d804100420ad4155800d03fe069c7ae83610052111c2df83eb019e0832014c02908bd005600780090006008c000801b001a111400a8113034e00140964015801e00541828e728047003c7a880430036008415a82ab001a080c001800903f23d7418681690b9626b42cd83eb0071006e101900f01160c64006800f00362f141a34021801e00340048073022600541808305137a00841a3900e8043003c004800d00e63f240a2400f801a000c004800f09260002007c00d00060024246826d0319003600480030076010c00782ab056a0a3401e80e1001a086c807816d084a027c2ec816a801b00f4007828d009e0024001803b008600342128367025a01d40ee400d807a038400785bd051a0ad4155804f0012000c01d804303fe07e40238021001a0fec1fe809306b2000c02181ff041a093c16a80e1040600bc10083db0b1e008c055807b0092092c0818f910066176401a891a801b00dc0a983db041a163c00680cc808f04b4023403d801e0a34155804f0012000c01d804303f2358c211803d201e011e17b8046801f013c004800f009618dc211900f0409003e0278009000600ec070800f1fe20294238846d1975003e070804f0012000c01d804302f6403c047800f02da41a403a81351981013e004800300763d4402a804e808f26644ac896b00e22422021c09d07bd00f61468ba6807702d4000403780020d2200bcef90a8a0fac7108421071a007c00b82d28067261c03b896a804b00144b68925009a0b644a4401780ba022c00d80170161007e825812c802f0874249818d000209b2009c327004a004c0a7801f064e00f40e88043061a06ac019803700760b5c13880168087166c04a810701b500f619381ad1eda00cc01b803b820e3b14482403791fa249c4f989828067107c0a088fd124e260c0b78c0c803f0c9c009814f0bf6038c088801f1ea2017c1848177006603042b28037083e04dc2ce8984806f04742ce8931130a241c17589a4806715042df4027804e0bd40a24027a012016409e40258dc20c3a009c0030026105c20f832707d60c3c4bf838d05aa050c009841f083a16fc4c0815b007e3edc00185c3055a0adc00483eb064e0c3c2a280d1082e25fc4c3838d05aa00942ab848b1d7e096429385290856110c7f284fd097e033c10681650de22d3c60b8333010a0cc42518904804b105c20f897f083a26040a18009090e025a009c03b004e00f40428905010601fc0128327000600242e182b7055a3edc01b801319c607846838ec71a1e00cc0cd81df008e282416680e8807b009c01d8085120a0c9c72688fd059e343c16a83eb2031009e01d8027007a01fc2fd828d01f500f601d802700fe0a340a24027804e00ec03f832720320b5409840278076021448283271a82009c1c682d520fe23f201dc3270076310c02c8cbe80773d247db8c1e806f3db4294402f8142143c0564013802631c200cc29f000900362a9803c8013000c00481ff001a0ae406282bb05661704005818d1f6e17640468037019e250a004c00d031a0ae47db8e8b0b820acc80281ff005e003406282bb008617640048019007629e2004c5c1200a057c0048109019d014600389a680870ae47db85c1056640140ff800d018a0aec01b817d007702340674035852a00ea017c02f021e00d201bce8b006d00ee0018956805f00bc0848035801a1bfa017c04d05660aec017803505660aec674800d057203147f78d050b3a000c0b18036806b0acc15d82b9006a00bc00680c5007632347f780031926058c2ce8c89043e24c201dc2bb001a03141168fef19da000c0008cf108d2038201acce719e608b4647402f85f200bc66d822f192100be116822b1915003600680b50069003601d800c803b00bc245400d806a056c071800d03fe0ae415d82b3091200740258e8b07be083400c8931027e341200ec043035e03140ad83e301c600340ff82b90566147c025820d046a0364684836d0039012e545800480870acc1ef4037803224c2006c00d0099006619b8cf2801b00ec00c82b9001a18dc7a4401985720acc108827b042e07fc0ad82bb040200fc0289085048900360ad80e30572005401a8053001a17042a082b9056607fc15080b509120aec118804b0b82151c2a2820102b6005402b80f3018600dc12281870032059c021404b99fa33cc67c85cb0b3a26b2021c2b9057608c4025863708460c94021859b0681014e11a812c80a339642c68f6680970d7c498403992b2269c48480bf1265) (q (ReplayFast.packedGroup 3 0xf9c21e80248013005c0268003000a0024589800513ce0034040897f14fe38fc57e4009802e2654000801700120a5475f89148013005c02680090026006c002812d034e109c00c4013802e000c0088009000a04b4026802300b2008400e90910026032c00f89f0804718dc00e80268043005c002812d0006006c00e813d0026032c547801f8556020200ec003084e0154048900f00b6095a00dc0d70089002600b80090006020400cc97f125617540264017802e108c1d3848f04b200744de401788460264221804d002e124c031800d04ad005e00b84430032257404c895f009a108c2df85470a82170c7db84870022) (ReplayFast.packedGroup 1 0x2c003800f009a0004008856900120f9c00280031d7e00342948eaf097e004c0128015002e0dfc20a810b005a055a00bc92712960c7448940138ad2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20159 : (runProg 6 (evenMask 217) (s20159,get4 s20159 0) p20159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h10 h15 h64 h78 h79 h86 h90 h96 h104 h106 h114 h120 h126
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u120 (R u117 Z2781 117) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20159 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z5147 u86 86),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R Z2342 u125 125),Z6678,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,(R Z7834 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z236,(R (R Z4778 u78 78) u114 114),Z236,Z236⟩,⟨(R Z1499 u125 125),(R Z5333 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u64 Z2474 64),(R Z7010 u104 104),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3712⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1859 68),Z5531,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),(R Z7138 u10 10),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R (R Z3974 u15 15) u78 78) u79 79)⟩,⟨⟨Z958,(R (R (R Z5014 u15 15) u79 79) u106 106),Z958,Z958⟩,⟨(R u57 Z2091 57),Z5822,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3028 121),Z7450,(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4180 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4566 u106 106) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1310,(R Z5191 u86 86),Z1310,Z1310⟩,⟨Z2376,(R Z6745 u10 10),Z2376,Z2376⟩,Z3470⟩,⟨⟨(R Z332 u79 79),(R Z4805 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u96 Z1586 96),(R Z5368 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2576,(R Z7058 u10 10),Z2576,Z2576⟩,Z3756⟩,⟨⟨Z609,(R (R (R Z4938 u15 15) u79 79) u90 90),Z609,Z609⟩,⟨(R u117 Z1914 117),Z5656,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R Z7170 u10 10),(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u68 Z999 68),(R (R Z5041 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨Z3086,Z7492,Z3086,Z3086⟩,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4690 u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1386,Z5219,Z1386,Z1386⟩,⟨(R Z2423 u15 15),Z6788,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3550⟩,⟨⟨(R u68 Z371 68),(R Z4852 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5397 u90 90) u114 114),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2668,(R Z7079 u10 10),Z2668,Z2668⟩,Z3806⟩,⟨⟨Z667,(R (R (R Z4960 u15 15) u79 79) u114 114),Z667,Z667⟩,⟨Z1957,Z5718,Z1957,Z1957⟩,⟨(R u121 Z2930 121),Z7303,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),(R Z5070 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2241,(R Z6326 u104 104),Z2241,Z2241⟩,⟨(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128),Z7579,(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1438 96),(R Z5302 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2454,(R Z6869 u104 104),Z2454,Z2454⟩,Z3594⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4882 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1805,(R Z5472 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R Z7109 u10 10),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3864⟩,⟨⟨Z833,(R (R Z4994 u15 15) u79 79),Z833,Z833⟩,⟨Z2016,(R Z5773 u106 106),Z2016,Z2016⟩,⟨(R u57 Z2955 57),Z7388,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4141 u86 86)⟩,⟨⟨Z1153,(R Z5103 u86 86),Z1153,Z1153⟩,⟨(R Z2292 u106 106),Z6538,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3319,(R Z7718 u104 104),Z3319,Z3319⟩,Z4393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4511,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1242 57),(R (R Z5154 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2347 u125 125),(R Z6732 u10 10),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3424⟩,⟨⟨Z251,(R (R Z4788 u78 78) u90 90),Z251,Z251⟩,⟨Z1508,(R Z5352 u90 90),Z1508,Z1508⟩,⟨Z2493,(R Z7039 u10 10),Z2493,Z2493⟩,Z3722⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u53 Z1874 53),Z5539,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R Z7142 u10 10),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z967,(R (R Z5021 u15 15) u79 79),Z967,Z967⟩,⟨(R u121 Z2123 121),Z5831,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3038 121),Z7458,(R u121 Z3038 121),(R u121 Z3038 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4590,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1341,(R Z5197 u90 90),Z1341,Z1341⟩,⟨(R (R Z2396 u78 78) u106 106),Z6764,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3501⟩,⟨⟨(R u4 Z339 4),(R Z4812 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1633 96),(R (R Z5375 u90 90) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2622,(R Z7064 u10 10),Z2622,Z2622⟩,Z3778⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4943 u15 15) u79 79) u90 90),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1928,(R Z5681 u114 114),Z1928,Z1928⟩,⟨(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),Z7193,(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4026 u78 78) u114 114)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2216,(R Z6114 u10 10),Z2216,Z2216⟩,⟨Z3098,Z7518,Z3098,Z3098⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R (R Z4733 u15 15) u78 78) u79 79) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1391,Z5228,Z1391,Z1391⟩,⟨Z2432,Z6798,Z2432,Z2432⟩,Z3569⟩,⟨⟨(R u1 Z398 1),(R (R Z4860 u78 78) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R (R Z5407 u90 90) u114 114),Z1712,Z1712⟩,⟨(R u120 Z2697 120),(R Z7085 u10 10),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3830⟩,⟨⟨Z676,(R (R Z4968 u15 15) u79 79),Z676,Z676⟩,⟨(R (R Z1973 u104 104) u118 118),Z5727,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2936 121),Z7323,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4101 u15 15) u79 79)⟩,⟨⟨Z1088,(R (R Z5077 u86 86) u90 90),Z1088,Z1088⟩,⟨Z2248,Z6358,Z2248,Z2248⟩,⟨(R u64 Z3220 64),Z7602,(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1469,(R Z5315 u90 90),Z1469,Z1469⟩,⟨(R u64 Z2460 64),(R Z6887 u10 10),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3620⟩,⟨⟨(R Z515 u15 15),(R (R Z4889 u78 78) u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1816,Z5481,Z1816,Z1816⟩,⟨(R u117 Z2742 117),(R Z7119 u10 10),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3880⟩,⟨⟨(R u65 Z854 65),(R (R Z4999 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2026 u104 104),(R Z5787 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3000 57),Z7414,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4147 u86 86)⟩,⟨⟨Z1161,(R Z5108 u86 86),Z1161,Z1161⟩,⟨Z2299,Z6582,Z2299,Z2299⟩,⟨Z3335,Z7769,Z3335,Z3335⟩,(R Z4399 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4550,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1274 121),(R Z5165 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2352,(R Z6736 u10 10),Z2352,Z2352⟩,Z3430⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4792 u78 78) u90 90),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1564,(R Z5356 u90 90),Z1564,Z1564⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7044 u10 10),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3732⟩,⟨⟨(R u68 Z586 68),(R (R Z4925 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1893,Z5552,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7149 u10 10),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R (R Z3988 u78 78) u90 90)⟩,⟨⟨(R u4 Z976 4),(R (R Z5028 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2131 u106 106),(R Z5861 u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3052,(R Z7468 u104 104),Z3052,Z3052⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4621,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1358,(R Z5203 u90 90),Z1358,Z1358⟩,⟨Z2404,Z6775,Z2404,Z2404⟩,Z3531⟩,⟨⟨(R u4 Z346 4),(R (R Z4839 u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1638 96),(R (R Z5381 u90 90) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2636,(R Z7069 u10 10),Z2636,Z2636⟩,Z3784⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4949 u15 15) u79 79) u90 90),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1942,Z5688,Z1942,Z1942⟩,⟨(R u57 Z2918 57),Z7238,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4050 u15 15) u79 79) u86 86)⟩,⟨⟨(R u68 Z1016 68),(R Z5058 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2222,(R Z6157 u10 10),Z2222,Z2222⟩,⟨Z3102,Z7536,Z3102,Z3102⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1398,Z5257,Z1398,Z1398⟩,⟨Z2439,(R Z6823 u104 104),Z2439,Z2439⟩,Z3575⟩,⟨⟨(R u65 Z422 65),(R Z4868 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1760 u106 106),(R Z5425 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2716 u114 114),(R Z7090 u10 10),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3839⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4972 u15 15) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1977,(R Z5738 u114 114),Z1977,Z1977⟩,⟨(R u121 Z2943 121),Z7349,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4122 u86 86)⟩,⟨⟨Z1098,(R (R Z5081 u86 86) u90 90),Z1098,Z1098⟩,⟨Z2273,Z6414,Z2273,Z2273⟩,⟨(R (R Z3259 u125 125) u128 128),Z7657,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4373⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1473,(R Z5319 u90 90),Z1473,Z1473⟩,⟨(R u64 Z2464 64),(R Z6897 u10 10),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3675⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4904 u15 15) u79 79) u86 86),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u4 Z1827 4),Z5489,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7125 u10 10),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3884⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z5004 u15 15) u79 79),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R Z2051 u56 56),(R Z5796 u114 114),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z3010 57),Z7435,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4157 u86 86)⟩,⟨⟨Z1176,(R Z5130 u86 86),Z1176,Z1176⟩,⟨Z2320,(R Z6606 u104 104),Z2320,Z2320⟩,⟨Z3352,(R Z7782 u104 104),Z3352,Z3352⟩,(R Z4473 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4561 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1280 121),(R Z5173 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2359,(R Z6740 u10 10),Z2359,Z2359⟩,Z3454⟩,⟨⟨Z317,(R (R Z4798 u78 78) u90 90),Z317,Z317⟩,⟨(R u96 Z1580 96),(R (R Z5363 u90 90) u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7053 u10 10),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3738⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1907 117),Z5571,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),(R Z7163 u10 10),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4001 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z5035 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2161 u10 10),Z5970,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u64 Z3069 64),Z7479,(R u64 Z3069 64),(R u64 Z3069 64)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4646,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1370,Z5214,Z1370,Z1370⟩,⟨Z2412,Z6783,Z2412,Z2412⟩,Z3540⟩,⟨⟨(R u4 Z353 4),(R Z4846 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1646 96),(R (R Z5391 u90 90) u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2660,(R Z7073 u10 10),Z2660,Z2660⟩,Z3799⟩,⟨⟨Z660,(R (R Z4955 u15 15) u79 79),Z660,Z660⟩,⟨Z1948,Z5706,Z1948,Z1948⟩,⟨(R u57 Z2926 57),Z7296,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R (R Z4060 u15 15) u79 79) u90 90)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5063 u86 86) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2234,Z6222,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7549,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R Z4289 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1425 96),(R Z5286 u114 114),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2450 u79 79),Z6843,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3587⟩,⟨⟨(R u65 Z430 65),(R Z4875 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z7097 u10 10),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3859⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4978 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1986,(R Z5760 u106 106),Z1986,Z1986⟩,⟨(R u57 Z2948 57),Z7379,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4132 u86 86)⟩,⟨⟨Z1129,(R Z5090 u86 86),Z1129,Z1129⟩,⟨Z2287,Z6493,Z2287,Z2287⟩,⟨(R u64 Z3270 64),(R Z7699 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩,(R Z4381 u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z4762 u78 78) u86 86) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1495 u125 125),(R Z5326 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u64 Z2470 64),Z6928,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3692⟩,⟨⟨Z546,(R (R (R Z4909 u15 15) u79 79) u86 86),Z546,Z546⟩,⟨(R u4 Z1836 4),Z5502,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z7132 u10 10),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3889⟩,⟨⟨Z917,(R (R Z5009 u15 15) u79 79),Z917,Z917⟩,⟨(R Z2055 u56 56),(R Z5806 u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3014 57),Z7441,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4171 u86 86)⟩,⟨⟨Z1182,(R Z5137 u86 86),Z1182,Z1182⟩,⟨Z2325,Z6622,Z2325,Z2325⟩,⟨Z3359,(R Z7797 u104 104),Z3359,Z3359⟩,Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4502,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5149 u86 86) u106 106),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2344 u125 125),Z6716,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7843,Z3385,Z3385⟩⟩,⟨⟨Z243,(R Z4783 u78 78),Z243,Z243⟩,⟨Z1500,(R (R Z5334 u90 90) u114 114),Z1500,Z1500⟩,⟨Z2481,Z7013,Z2481,Z2481⟩,Z3713⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1860 68),Z5534,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R (R Z7139 u10 10) u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R (R (R Z3976 u15 15) u78 78) u79 79)⟩,⟨⟨Z961,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z961,Z961⟩,⟨(R u57 Z2093 57),(R Z5823 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3029 121),Z7453,(R u121 Z3029 121),(R u121 Z3029 121)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4577 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1311 u10 10),(R Z5193 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u126 Z2377 126),(R Z6746 u10 10),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3471⟩,⟨⟨(R Z333 u79 79),(R Z4806 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1588 96),(R Z5372 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2581,(R Z7059 u10 10),Z2581,Z2581⟩,Z3763⟩,⟨⟨Z618,(R (R (R Z4940 u15 15) u79 79) u90 90),Z618,Z618⟩,⟨(R u117 Z1917 117),(R (R Z5666 u106 106) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z7175,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,(R Z4017 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2207,(R Z6078 u104 104),Z2207,Z2207⟩,⟨Z3087,Z7498,Z3087,Z3087⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4692 u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1388,Z5223,Z1388,Z1388⟩,⟨Z2428,Z6789,Z2428,Z2428⟩,Z3563⟩,⟨⟨(R u68 Z372 68),(R (R Z4853 u78 78) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5398 u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2680,(R Z7080 u10 10),Z2680,Z2680⟩,Z3808⟩,⟨⟨Z668,(R (R Z4963 u15 15) u79 79),Z668,Z668⟩,⟨Z1959,Z5724,Z1959,Z1959⟩,⟨(R u121 Z2932 121),Z7304,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u117 Z1069 117),(R Z5072 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2242,Z6330,Z2242,Z2242⟩,⟨(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128),Z7585,(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128)⟩,Z4326⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1439 96),Z5306,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2456,Z6874,Z2456,Z2456⟩,Z3595⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4883 u78 78) u114 114),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1808,Z5474,Z1808,Z1808⟩,⟨(R u53 Z2732 53),(R Z7114 u10 10),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R Z4995 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2022,(R (R Z5774 u106 106) u114 114),Z2022,Z2022⟩,⟨(R u57 Z2956 57),Z7390,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4142 u86 86)⟩,⟨⟨Z1155,(R Z5104 u86 86),Z1155,Z1155⟩,⟨Z2293,Z6570,Z2293,Z2293⟩,⟨Z3321,Z7728,Z3321,Z3321⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4514 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1244 57),(R (R Z5156 u86 86) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2348,(R Z6733 u10 10),Z2348,Z2348⟩,Z3425⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4789 u78 78) u90 90) u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1517,(R (R Z5353 u90 90) u106 106),Z1517,Z1517⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7040 u10 10),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3725⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u53 Z1879 53),Z5541,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7143 u10 10),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z3984 u78 78)⟩,⟨⟨Z968,(R (R Z5022 u15 15) u79 79),Z968,Z968⟩,⟨(R u121 Z2125 121),Z5836,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),Z7461,(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4598 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1346,(R (R Z5198 u90 90) u106 106),Z1346,Z1346⟩,⟨Z2401,Z6768,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R u4 Z340 4),(R Z4819 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1634 96),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2623,(R Z7065 u10 10),Z2623,Z2623⟩,Z3780⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4944 u15 15) u79 79) u90 90),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1935,Z5684,Z1935,Z1935⟩,⟨(R u57 Z2914 57),Z7212,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4037 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5050 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2219,(R Z6129 u10 10),Z2219,Z2219⟩,⟨(R Z3099 u128 128),Z7519,(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1392,(R Z5229 u114 114),Z1392,Z1392⟩,⟨Z2433,Z6802,Z2433,Z2433⟩,Z3570⟩,⟨⟨(R u65 Z415 65),(R (R Z4861 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1720,(R Z5411 u90 90),Z1720,Z1720⟩,⟨(R u120 Z2698 120),(R Z7086 u10 10),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3833⟩,⟨⟨(R Z677 u10 10),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5731,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2937 121),Z7340,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4112 u15 15) u79 79)⟩,⟨⟨Z1093,(R (R (R Z5078 u86 86) u90 90) u106 106),Z1093,Z1093⟩,⟨Z2254,Z6366,Z2254,Z2254⟩,⟨(R u64 Z3221 64),Z7603,(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4753 u78 78) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1470,(R Z5316 u90 90),Z1470,Z1470⟩,⟨Z2461,(R Z6888 u10 10),Z2461,Z2461⟩,Z3665⟩,⟨⟨(R Z518 u15 15),(R (R Z4891 u78 78) u114 114),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1817,(R Z5482 u114 114),Z1817,Z1817⟩,⟨(R u117 Z2744 117),(R (R Z7122 u10 10) u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3881⟩,⟨⟨Z869,(R (R Z5001 u15 15) u79 79),Z869,Z869⟩,⟨(R Z2027 u104 104),Z5789,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z3001 57),(R Z7428 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4149 u86 86) u106 106)⟩,⟨⟨Z1165,(R Z5112 u86 86),Z1165,Z1165⟩,⟨Z2316,Z6589,Z2316,Z2316⟩,⟨Z3337,Z7771,Z3337,Z3337⟩,Z4409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4553 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1276 121),(R Z5169 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2353,(R Z6737 u10 10),Z2353,Z2353⟩,Z3445⟩,⟨⟨Z281,(R (R (R Z4793 u78 78) u90 90) u114 114),Z281,Z281⟩,⟨Z1566,(R (R Z5357 u90 90) u114 114),Z1566,Z1566⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7048 u10 10),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3733⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u117 Z1900 117),(R Z5560 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),(R Z7155 u10 10),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3990 u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z5029 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2157,Z5867,Z2157,Z2157⟩,⟨(R u64 Z3058 64),(R Z7474 u104 104),(R u64 Z3058 64),(R u64 Z3058 64)⟩,Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4625 u114 114),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1359,(R Z5205 u90 90),Z1359,Z1359⟩,⟨Z2406,Z6780,Z2406,Z2406⟩,Z3533⟩,⟨⟨(R u4 Z347 4),(R Z4840 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1640 96),(R Z5383 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2639,(R Z7070 u10 10),Z2639,Z2639⟩,Z3786⟩,⟨⟨Z654,(R (R (R Z4951 u15 15) u79 79) u90 90),Z654,Z654⟩,⟨Z1944,Z5692,Z1944,Z1944⟩,⟨(R u57 Z2920 57),Z7245,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z4052 u15 15) u79 79) u86 86)⟩,⟨⟨Z1023,(R Z5059 u86 86),Z1023,Z1023⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨(R Z3103 u128 128),(R Z7540 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩,(R Z4281 u90 90)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1410,Z5261,Z1410,Z1410⟩,⟨Z2441,Z6826,Z2441,Z2441⟩,Z3577⟩,⟨⟨(R u65 Z424 65),(R Z4869 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5428,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2722 53),(R Z7091 u10 10),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3840⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4973 u15 15) u79 79) u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1981,(R Z5742 u114 114),Z1981,Z1981⟩,⟨(R u121 Z2944 121),Z7350,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4124 u86 86)⟩,⟨⟨Z1100,(R (R Z5083 u86 86) u90 90),Z1100,Z1100⟩,⟨Z2274,Z6418,Z2274,Z2274⟩,⟨(R (R Z3260 u125 125) u128 128),Z7670,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4759 u78 78) u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1476,(R Z5320 u90 90),Z1476,Z1476⟩,⟨(R u64 Z2466 64),Z6904,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3677⟩,⟨⟨(R Z541 u79 79),(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u4 Z1831 4),Z5493,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7128 u10 10),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3885⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5005 u15 15) u79 79),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z2052,Z5797,Z2052,Z2052⟩,⟨(R u57 Z3011 57),(R Z7438 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4161 u86 86)⟩,⟨⟨Z1177,(R Z5131 u86 86),Z1177,Z1177⟩,⟨Z2321,Z6610,Z2321,Z2321⟩,⟨Z3353,Z7788,Z3353,Z3353⟩,(R Z4474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4562 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1282 u90 90),(R Z5177 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2361,(R (R Z6742 u10 10) u104 104),Z2361,Z2361⟩,Z3456⟩,⟨⟨(R Z328 u79 79),(R Z4801 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1581 96),(R Z5365 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7055 u10 10),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3739⟩,⟨⟨Z599,(R (R Z4934 u15 15) u79 79),Z599,Z599⟩,⟨(R u117 Z1909 117),(R Z5574 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),(R Z7164 u10 10),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4002 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2162 u10 10),Z5998,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u64 Z3070 64),Z7480,(R u64 Z3070 64),(R u64 Z3070 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4662,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1377,Z5215,Z1377,Z1377⟩,⟨Z2413,Z6785,Z2413,Z2413⟩,Z3546⟩,⟨⟨(R u68 Z361 68),(R Z4848 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1649 96),(R Z5392 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2661,(R (R Z7076 u10 10) u104 104),Z2661,Z2661⟩,Z3801⟩,⟨⟨Z661,(R (R (R Z4956 u15 15) u79 79) u106 106),Z661,Z661⟩,⟨Z1949,(R (R Z5711 u106 106) u114 114),Z1949,Z1949⟩,⟨(R u57 Z2927 57),Z7297,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4064 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),(R Z5064 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2236,Z6262,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7554 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4290 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1426 96),Z5291,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2451 u79 79),Z6844,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3589⟩,⟨⟨Z436,(R Z4876 u78 78),Z436,Z436⟩,⟨Z1782,Z5463,Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R Z7098 u10 10),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3860⟩,⟨⟨(R u96 Z803 96),(R (R Z4991 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1990,(R (R Z5762 u106 106) u114 114),Z1990,Z1990⟩,⟨(R u57 Z2949 57),(R Z7383 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4133 u86 86)⟩,⟨⟨Z1134,(R Z5095 u86 86),Z1134,Z1134⟩,⟨(R Z2289 u106 106),Z6497,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 (R (R Z3285 u56 56) u62 62) 64),Z7703,(R u64 (R (R Z3285 u56 56) u62 62) 64),(R u64 (R (R Z3285 u56 56) u62 62) 64)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4763 u78 78) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1496 u125 125),(R Z5329 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u64 Z2471 64),Z6934,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3696⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1848 68),Z5507,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z7133 u10 10),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3890⟩,⟨⟨Z935,(R (R Z5011 u15 15) u79 79),Z935,Z935⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R u57 Z3015 57),(R Z7447 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4172 u86 86)⟩,⟨⟨(R (R Z1207 u32 32) u56 56),(R (R Z5138 u86 86) u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2328,(R Z6654 u104 104),Z2328,Z2328⟩,⟨Z3373,Z7800,Z3373,Z3373⟩,Z4485⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,(R (R Z5150 u86 86) u106 106),Z1235,Z1235⟩,⟨(R Z2345 u125 125),Z6719,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩,⟨⟨Z248,(R (R Z4784 u78 78) u90 90),Z248,Z248⟩,⟨Z1505,(R Z5337 u90 90),Z1505,Z1505⟩,⟨Z2484,Z7018,Z2484,Z2484⟩,Z3715⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1864 68),Z5535,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z7140 u10 10),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z3977 u78 78) u86 86)⟩,⟨⟨Z964,(R (R (R Z5018 u15 15) u79 79) u106 106),Z964,Z964⟩,⟨(R u57 Z2095 57),(R Z5825 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3036 121),(R Z7455 u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4578 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1313 u10 10),(R Z5194 u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u126 Z2382 126),Z6751,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3472⟩,⟨⟨Z334,(R (R Z4807 u78 78) u114 114),Z334,Z334⟩,⟨Z1590,(R (R Z5373 u90 90) u106 106),Z1590,Z1590⟩,⟨Z2582,(R (R Z7062 u10 10) u104 104),Z2582,Z2582⟩,Z3775⟩,⟨⟨(R Z621 u15 15),(R (R (R Z4941 u15 15) u79 79) u90 90),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1919,(R Z5671 u106 106),Z1919,Z1919⟩,⟨(R u120 (R (R Z2908 u104 104) u118 118) 120),Z7179,(R u120 (R (R Z2908 u104 104) u118 118) 120),(R u120 (R (R Z2908 u104 104) u118 118) 120)⟩,(R Z4018 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2212,(R Z6106 u10 10),Z2212,Z2212⟩,⟨Z3092,Z7509,Z3092,Z3092⟩,(R Z4257 u90 90)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4706,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1389,Z5224,Z1389,Z1389⟩,⟨Z2429,Z6791,Z2429,Z2429⟩,Z3566⟩,⟨⟨(R u68 Z377 68),(R Z4858 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u65 Z1689 65),(R Z5402 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R Z7082 u10 10),Z2681,Z2681⟩,Z3809⟩,⟨⟨Z672,(R (R Z4965 u15 15) u79 79),Z672,Z672⟩,⟨Z1968,Z5725,Z1968,Z1968⟩,⟨(R u121 Z2933 121),Z7310,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R Z1070 u86 86),(R (R Z5073 u86 86) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2243,Z6338,Z2243,Z2243⟩,⟨Z3211,Z7588,Z3211,Z3211⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1444 u90 90),Z5311,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u64 Z2457 64),Z6876,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3596⟩,⟨⟨Z493,(R Z4884 u78 78),Z493,Z493⟩,⟨Z1814,Z5476,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z7115 u10 10),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2023,(R (R Z5778 u106 106) u114 114),Z2023,Z2023⟩,⟨(R u126 (R u121 Z2973 121) 126),Z7401,(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩,(R Z4143 u86 86)⟩,⟨⟨Z1158,(R Z5106 u86 86),Z1158,Z1158⟩,⟨(R Z2294 u106 106),(R Z6578 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3331,(R Z7754 u104 104),Z3331,Z3331⟩,Z4395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z5157 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2349,(R Z6734 u10 10),Z2349,Z2349⟩,Z3427⟩,⟨⟨(R Z277 u86 86),(R (R Z4790 u78 78) u90 90),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5354 u90 90),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R Z2503 u128 128),(R Z7042 u10 10),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3727⟩,⟨⟨(R u68 Z581 68),(R (R Z4922 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u53 Z1885 53),(R Z5544 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7147 u10 10),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R (R Z3985 u78 78) u90 90)⟩,⟨⟨Z969,(R (R (R Z5023 u15 15) u79 79) u114 114),Z969,Z969⟩,⟨(R u121 Z2126 121),(R Z5838 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3040 121),(R Z7462 u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩,Z4210⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4610,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1347,(R Z5200 u90 90),Z1347,Z1347⟩,⟨Z2402,Z6769,Z2402,Z2402⟩,Z3527⟩,⟨⟨(R u4 Z341 4),(R Z4823 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1635 96),(R (R Z5377 u90 90) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2634,(R Z7066 u10 10),Z2634,Z2634⟩,Z3782⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4945 u15 15) u79 79) u90 90),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1937,Z5686,Z1937,Z1937⟩,⟨(R u57 Z2916 57),Z7217,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4038 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5055 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2220,(R Z6134 u10 10),Z2220,Z2220⟩,⟨(R Z3100 u128 128),Z7526,(R Z3100 u128 128),(R Z3100 u128 128)⟩,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z4735 u15 15) u78 78) u79 79) u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1393,Z5232,Z1393,Z1393⟩,⟨Z2435,Z6803,Z2435,Z2435⟩,Z3572⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4862 u78 78) u106 106) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1724,(R Z5416 u90 90),Z1724,Z1724⟩,⟨(R u120 Z2709 120),(R Z7087 u10 10),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3835⟩,⟨⟨(R Z678 u10 10),(R (R Z4970 u15 15) u79 79),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R Z1975 u118 118),(R Z5732 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2938 121),Z7343,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4118 u15 15) u79 79)⟩,⟨⟨Z1095,(R (R Z5079 u86 86) u90 90),Z1095,Z1095⟩,⟨Z2264,Z6370,Z2264,Z2264⟩,⟨Z3237,Z7640,Z3237,Z3237⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4756 u78 78) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1471,(R (R Z5317 u90 90) u106 106),Z1471,Z1471⟩,⟨(R u64 Z2462 64),(R Z6892 u10 10),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3671⟩,⟨⟨Z523,(R (R Z4893 u78 78) u114 114),Z523,Z523⟩,⟨(R u4 Z1822 4),Z5487,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z7123 u10 10),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3882⟩,⟨⟨Z879,(R (R (R Z5002 u15 15) u79 79) u106 106),Z879,Z879⟩,⟨(R Z2028 u104 104),(R Z5790 u114 114),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z3002 57),Z7431,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨Z1167,(R Z5114 u86 86),Z1167,Z1167⟩,⟨Z2318,Z6594,Z2318,Z2318⟩,⟨Z3341,Z7773,Z3341,Z3341⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4557 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1277 121),(R Z5171 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2355,(R Z6738 u10 10),Z2355,Z2355⟩,Z3446⟩,⟨⟨(R Z302 u15 15),(R (R Z4794 u78 78) u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1568,(R Z5358 u90 90),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7049 u10 10),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3735⟩,⟨⟨(R u68 Z589 68),(R (R Z4929 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u117 Z1903 117),Z5565,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),(R (R Z7159 u10 10) u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z3993 u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2158 u10 10),(R Z5957 u10 10),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u64 Z3059 64),(R Z7475 u104 104),(R u64 Z3059 64),(R u64 Z3059 64)⟩,Z4222⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4626 u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1363,(R Z5207 u90 90),Z1363,Z1363⟩,⟨Z2407,Z6781,Z2407,Z2407⟩,Z3534⟩,⟨⟨(R u4 Z351 4),(R Z4841 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1643 96),(R Z5389 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2649,(R Z7071 u10 10),Z2649,Z2649⟩,Z3787⟩,⟨⟨Z655,(R (R Z4952 u15 15) u79 79),Z655,Z655⟩,⟨Z1945,(R Z5693 u114 114),Z1945,Z1945⟩,⟨(R u57 Z2921 57),Z7248,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R Z5061 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2228,Z6198,Z2228,Z2228⟩,⟨(R Z3104 u128 128),Z7542,(R Z3104 u128 128),(R Z3104 u128 128)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1419 u32 32),(R Z5270 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2448,Z6829,Z2448,Z2448⟩,Z3585⟩,⟨⟨(R u65 Z427 65),(R (R Z4870 u78 78) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5430,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2723 53),(R Z7092 u10 10),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3841⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4974 u15 15) u79 79),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1982,Z5751,Z1982,Z1982⟩,⟨(R (R u121 Z2945 121) u125 125),Z7357,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩,(R (R Z4125 u86 86) u90 90)⟩,⟨⟨Z1101,(R (R Z5087 u86 86) u90 90),Z1101,Z1101⟩,⟨Z2275,Z6422,Z2275,Z2275⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7675 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4377⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4760 u78 78) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1479,(R Z5322 u90 90),Z1479,Z1479⟩,⟨(R u64 Z2468 64),Z6910,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3686⟩,⟨⟨Z543,(R (R (R Z4906 u15 15) u79 79) u86 86),Z543,Z543⟩,⟨(R u4 Z1833 4),(R Z5496 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),(R Z7129 u10 10),(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z5006 u15 15) u79 79) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R Z2053 u56 56),Z5801,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3012 57),Z7439,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4164 u86 86)⟩,⟨⟨Z1179,(R Z5133 u86 86),Z1179,Z1179⟩,⟨Z2322,Z6614,Z2322,Z2322⟩,⟨Z3355,Z7789,Z3355,Z3355⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4563 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1293,(R Z5184 u86 86),Z1293,Z1293⟩,⟨Z2363,(R Z6743 u10 10),Z2363,Z2363⟩,Z3458⟩,⟨⟨(R Z329 u79 79),(R (R Z4803 u78 78) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1583 96),(R Z5366 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7056 u10 10),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3741⟩,⟨⟨Z606,(R (R Z4936 u15 15) u79 79),Z606,Z606⟩,⟨(R u117 Z1911 117),(R Z5576 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2848 117),(R Z7167 u10 10),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4006 u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R Z5037 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2189,(R Z6006 u104 104),Z2189,Z2189⟩,⟨(R u64 Z3071 64),Z7481,(R u64 Z3071 64),(R u64 Z3071 64)⟩,Z4242⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4681 u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1378,(R Z5216 u114 114),Z1378,Z1378⟩,⟨Z2415,Z6786,Z2415,Z2415⟩,Z3547⟩,⟨⟨(R u68 Z365 68),(R Z4850 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5394 u90 90),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2665,(R Z7077 u10 10),Z2665,Z2665⟩,Z3803⟩,⟨⟨Z662,(R (R Z4958 u15 15) u79 79),Z662,Z662⟩,⟨Z1950,(R Z5716 u106 106),Z1950,Z1950⟩,⟨(R u57 Z2928 57),(R Z7301 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),(R Z5065 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2238,Z6314,Z2238,Z2238⟩,⟨(R u126 Z3203 126),Z7562,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4301 u90 90)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1427 96),(R Z5292 u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2452 u79 79),Z6848,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3591⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4877 u78 78) u114 114),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1793,(R Z5466 u106 106),Z1793,Z1793⟩,⟨(R u53 Z2728 53),(R Z7103 u10 10),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3861⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1995,(R Z5765 u106 106),Z1995,Z1995⟩,⟨(R u57 Z2950 57),(R Z7384 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4134 u86 86)⟩,⟨⟨Z1135,(R Z5099 u86 86),Z1135,Z1135⟩,⟨(R Z2290 u106 106),Z6498,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),Z7709,(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩,Z4389⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4765 u78 78) u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1497 u125 125),(R Z5331 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2472,(R Z6940 u104 104),Z2472,Z2472⟩,Z3707⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1853 68),Z5524,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z7134 u10 10),Z2806,Z2806⟩,Z3891⟩,⟨⟨Z938,(R (R (R Z5012 u15 15) u79 79) u106 106),Z938,Z938⟩,⟨(R u57 Z2086 57),Z5815,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3026 121),Z7448,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4177 u86 86)⟩,⟨⟨(R (R Z1208 u32 32) u56 56),(R Z5140 u86 86),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2330,(R Z6662 u104 104),Z2330,Z2330⟩,⟨Z3375,(R Z7805 u104 104),Z3375,Z3375⟩,(R Z4489 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1239 57),(R (R Z5152 u86 86) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u125 125),(R Z6725 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3422⟩,⟨⟨Z250,(R (R Z4787 u78 78) u90 90),Z250,Z250⟩,⟨Z1506,(R Z5339 u90 90),Z1506,Z1506⟩,⟨Z2487,(R Z7038 u10 10),Z2487,Z2487⟩,Z3716⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4918 u15 15) u79 79) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1871,(R Z5536 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7141 u10 10),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨Z966,(R (R (R Z5020 u15 15) u79 79) u106 106),Z966,Z966⟩,⟨(R u121 Z2121 121),(R Z5827 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3037 121),Z7456,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4586 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1314 u10 10),(R Z5196 u90 90),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u126 Z2388 126),Z6755,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3477⟩,⟨⟨(R u4 Z335 4),(R Z4810 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1605 u79 79),(R (R Z5374 u90 90) u106 106),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2585,(R Z7063 u10 10),Z2585,Z2585⟩,Z3776⟩,⟨⟨Z645,(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),Z645,Z645⟩,⟨Z1924,Z5673,Z1924,Z1924⟩,⟨(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),Z7189,(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128)⟩,(R Z4021 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2215,(R Z6110 u10 10),Z2215,Z2215⟩,⟨Z3093,Z7512,Z3093,Z3093⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1390,Z5227,Z1390,Z1390⟩,⟨Z2430,Z6796,Z2430,Z2430⟩,Z3568⟩,⟨⟨Z387,(R (R Z4859 u78 78) u106 106),Z387,Z387⟩,⟨(R u65 Z1698 65),(R (R Z5403 u90 90) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u56 56),(R Z7084 u10 10),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3823⟩,⟨⟨(R Z675 u10 10),(R (R Z4967 u15 15) u79 79),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5726 u114 114),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2934 121),Z7317,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4098 u15 15) u79 79) u114 114)⟩,⟨⟨Z1082,(R (R Z5076 u86 86) u90 90),Z1082,Z1082⟩,⟨Z2245,Z6350,Z2245,Z2245⟩,⟨(R u64 Z3219 64),Z7597,(R u64 Z3219 64),(R u64 Z3219 64)⟩,Z4341⟩⟩,⟨⟨⟨Z175,(R (R Z4751 u78 78) u86 86),Z175,Z175⟩,⟨Z1447,(R Z5313 u90 90),Z1447,Z1447⟩,⟨Z2459,(R Z6886 u10 10),Z2459,Z2459⟩,Z3613⟩,⟨⟨(R Z514 u15 15),(R Z4888 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1815,Z5478,Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z7118 u10 10),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3875⟩,⟨⟨(R u65 Z849 65),(R (R Z4997 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2024 u104 104),(R Z5782 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2999,Z7408,Z2999,Z2999⟩,(R Z4146 u86 86)⟩,⟨⟨Z1160,(R Z5107 u86 86),Z1160,Z1160⟩,⟨Z2295,Z6581,Z2295,Z2295⟩,⟨Z3333,(R Z7756 u104 104),Z3333,Z3333⟩,(R Z4398 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4530 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1254 57),(R Z5158 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2350,(R Z6735 u10 10),Z2350,Z2350⟩,Z3428⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4791 u78 78) u90 90),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1553,(R Z5355 u90 90),Z1553,Z1553⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7043 u10 10),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3729⟩,⟨⟨(R u68 Z583 68),(R (R Z4923 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u53 Z1888 53),(R Z5550 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7148 u10 10),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,(R (R Z3986 u78 78) u90 90)⟩,⟨⟨(R u4 Z973 4),(R (R Z5026 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2128 121),(R Z5842 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3041 121),Z7464,(R u121 Z3041 121),(R u121 Z3041 121)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4618,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1349,(R Z5201 u90 90),Z1349,Z1349⟩,⟨Z2403,Z6774,Z2403,Z2403⟩,Z3530⟩,⟨⟨(R u4 Z345 4),(R Z4825 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1637 96),(R (R Z5379 u90 90) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2635,(R Z7068 u10 10),Z2635,Z2635⟩,Z3783⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R (R Z4946 u15 15) u79 79) u90 90) u114 114),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1939,(R Z5687 u114 114),Z1939,Z1939⟩,⟨(R u57 Z2917 57),Z7224,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5057 u86 86) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2221,(R Z6138 u10 10),Z2221,Z2221⟩,⟨(R Z3101 u128 128),Z7531,(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R (R Z4273 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1394,Z5251,Z1394,Z1394⟩,⟨Z2438,Z6809,Z2438,Z2438⟩,Z3574⟩,⟨⟨(R u65 Z421 65),(R (R Z4867 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1729,Z5424,Z1729,Z1729⟩,⟨(R u120 Z2710 120),(R (R Z7089 u10 10) u104 104),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3837⟩,⟨⟨Z758,(R (R Z4971 u15 15) u79 79),Z758,Z758⟩,⟨(R (R Z1976 u104 104) u118 118),Z5737,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2942 121),Z7348,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4120 u15 15) u79 79)⟩,⟨⟨Z1097,(R (R Z5080 u86 86) u90 90),Z1097,Z1097⟩,⟨Z2267,Z6394,Z2267,Z2267⟩,⟨(R (R Z3258 u125 125) u128 128),Z7652,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4757 u78 78) u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1472,(R Z5318 u90 90),Z1472,Z1472⟩,⟨Z2463,(R Z6893 u10 10),Z2463,Z2463⟩,Z3674⟩,⟨⟨Z535,(R Z4902 u78 78),Z535,Z535⟩,⟨(R u4 Z1825 4),(R Z5488 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),(R Z7124 u10 10),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3883⟩,⟨⟨Z882,(R (R Z5003 u15 15) u79 79),Z882,Z882⟩,⟨Z2032,Z5795,Z2032,Z2032⟩,⟨(R u57 Z3003 57),Z7434,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4151 u86 86) u106 106)⟩,⟨⟨Z1174,(R (R Z5128 u86 86) u106 106),Z1174,Z1174⟩,⟨Z2319,Z6602,Z2319,Z2319⟩,⟨Z3351,Z7779,Z3351,Z3351⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4558 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),(R (R Z5172 u86 86) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2357,(R Z6739 u10 10),Z2357,Z2357⟩,Z3451⟩,⟨⟨(R Z303 u15 15),(R (R Z4796 u78 78) u90 90),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1571,(R Z5362 u90 90),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7050 u10 10),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3737⟩,⟨⟨(R u68 Z590 68),(R (R Z4930 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 Z1905 117),(R Z5566 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),(R (R Z7160 u10 10) u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u4 Z984 4),(R (R Z5033 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2159 u10 10),(R Z5958 u10 10),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3062,(R Z7476 u104 104),Z3062,Z3062⟩,Z4226⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4638,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1364,Z5210,Z1364,Z1364⟩,⟨Z2409,Z6782,Z2409,Z2409⟩,Z3538⟩,⟨⟨(R u4 Z352 4),(R Z4842 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1644 96),(R Z5390 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2658,(R Z7072 u10 10),Z2658,Z2658⟩,Z3789⟩,⟨⟨Z656,(R (R Z4954 u15 15) u79 79),Z656,Z656⟩,⟨Z1946,(R Z5697 u114 114),Z1946,Z1946⟩,⟨(R u57 Z2922 57),Z7275,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z4058 u15 15) u79 79) u90 90)⟩,⟨⟨(R u53 Z1032 53),(R Z5062 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2232,Z6202,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7543,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1420 u32 32),(R Z5276 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2449 u79 79),Z6835,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3586⟩,⟨⟨(R u65 Z428 65),(R Z4873 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5447,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2724 53),(R Z7096 u10 10),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3854⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4976 u15 15) u79 79),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1984,(R (R Z5755 u106 106) u114 114),Z1984,Z1984⟩,⟨Z2946,Z7358,Z2946,Z2946⟩,(R (R Z4128 u86 86) u90 90)⟩,⟨⟨Z1102,(R Z5088 u86 86),Z1102,Z1102⟩,⟨Z2285,(R Z6470 u104 104),Z2285,Z2285⟩,⟨(R Z3263 u125 125),Z7688,(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4761 u78 78) u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1487,(R Z5324 u90 90),Z1487,Z1487⟩,⟨Z2469,Z6914,Z2469,Z2469⟩,Z3691⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4907 u15 15) u79 79) u86 86),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u4 Z1834 4),(R Z5498 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R (R Z7131 u10 10) u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3887⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R Z5007 u15 15) u79 79),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R Z2054 u56 56),(R Z5802 u114 114),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3013 57),Z7440,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4166 u86 86) u114 114)⟩,⟨⟨Z1180,(R Z5135 u86 86),Z1180,Z1180⟩,⟨Z2323,Z6618,Z2323,Z2323⟩,⟨Z3357,Z7794,Z3357,Z3357⟩,Z4481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4565 u106 106) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1299,(R Z5186 u86 86),Z1299,Z1299⟩,⟨Z2366,(R Z6744 u10 10),Z2366,Z2366⟩,Z3469⟩,⟨⟨Z330,(R Z4804 u78 78),Z330,Z330⟩,⟨(R u96 Z1584 96),(R (R Z5367 u90 90) u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7057 u10 10),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3750⟩,⟨⟨Z608,(R (R (R Z4937 u15 15) u79 79) u90 90),Z608,Z608⟩,⟨(R u117 Z1913 117),Z5585,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2892 120),(R Z7168 u10 10),(R u120 Z2892 120),(R u120 Z2892 120)⟩,(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u4 Z990 4),(R (R Z5039 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2196,Z6009,Z2196,Z2196⟩,⟨Z3076,Z7483,Z3076,Z3076⟩,Z4244⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4682 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1379,Z5217,Z1379,Z1379⟩,⟨Z2418,(R Z6787 u104 104),Z2418,Z2418⟩,Z3548⟩,⟨⟨(R u68 Z366 68),(R Z4851 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5396 u90 90),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2666,(R Z7078 u10 10),Z2666,Z2666⟩,Z3805⟩,⟨⟨Z666,(R (R Z4959 u15 15) u79 79),Z666,Z666⟩,⟨Z1955,Z5717,Z1955,Z1955⟩,⟨(R u57 Z2929 57),Z7302,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),(R Z5066 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2239,Z6318,Z2239,Z2239⟩,⟨(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128),Z7578,(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128)⟩,(R Z4302 u90 90)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1429,Z5297,Z1429,Z1429⟩,⟨(R Z2453 u79 79),Z6858,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3593⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4880 u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1796,(R Z5470 u106 106),Z1796,Z1796⟩,⟨(R u53 Z2729 53),(R Z7104 u10 10),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3863⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4993 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2001,(R (R Z5768 u106 106) u114 114),Z2001,Z2001⟩,⟨(R u57 Z2954 57),(R Z7385 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4136 u86 86)⟩,⟨⟨Z1137,(R Z5101 u86 86),Z1137,Z1137⟩,⟨(R Z2291 u106 106),Z6502,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),Z7715,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩,Z4390⟩⟩,⟨⟨⟨Z228,(R Z4769 u78 78),Z228,Z228⟩,⟨(R Z1498 u125 125),(R Z5332 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u64 Z2473 64),Z7009,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3710⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1854 68),Z5525,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),(R Z7137 u10 10),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3892⟩,⟨⟨Z942,(R (R (R Z5013 u15 15) u79 79) u106 106),Z942,Z942⟩,⟨(R u57 Z2089 57),(R Z5817 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3027 121),Z7449,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4178 u86 86)⟩,⟨⟨(R u120 (R u96 Z1217 96) 120),(R Z5141 u86 86),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2336,Z6673,Z2336,Z2336⟩,⟨Z3380,(R Z7833 u104 104),Z3380,Z3380⟩,(R Z4490 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20159 ok20159)
