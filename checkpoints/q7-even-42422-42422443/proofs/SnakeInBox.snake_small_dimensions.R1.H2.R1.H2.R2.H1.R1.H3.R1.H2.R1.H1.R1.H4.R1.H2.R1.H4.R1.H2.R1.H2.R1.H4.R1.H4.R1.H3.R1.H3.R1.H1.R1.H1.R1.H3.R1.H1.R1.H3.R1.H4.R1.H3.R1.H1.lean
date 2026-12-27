import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s38862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 990895283255083046) (lf 90117)) (node (lf 11611218085) (lf 138547391594616) (lf 11611218085) (lf 11611218085)) (node (lf 11953940559313576148996) (lf 6443188278) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893027) (lf 1022424880303865918) (lf 893027) (lf 893027))) (node (node (lf 1384601) (lf 3375481) (lf 999903583497863228) (lf 1384601)) (node (lf 59927477723149) (lf 963882476215304220) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 1026933971449806926) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248919729) (lf 990883186882166796) (lf 17248919729) (lf 17248919729))) (node (node (lf 14026940559) (lf 126450682527751) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 114912858316945) (lf 1022418280012775438) (lf 114912858316945) (lf 114912858316945)) (node (lf 2089211) (lf 999902480899211278) (lf 2089211) (lf 2089211))) (node (node (lf 102264984453258) (lf 8926265398) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389107771) (lf 9298194935630231552044) (lf 8389107771) (lf 8389107771)) (node (lf 1558312547387064346) (lf 846766896543399972) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3326229) (lf 1153006177068728342) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138823) (lf 3359063) (lf 8560118009296671146032) (lf 1138823)) (node (lf 783718705347707014) (lf 1144001175226662940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 1144040757645852726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 3383707) (lf 140752388063292) (lf 10403045515)) (node (lf 130304812916909) (lf 1026938369496236060) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 1135024762164019286) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 990895281510252556) (lf 974947) (lf 974947))) (node (node (lf 10182728842672787832836) (lf 783713205641134110) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685041829) (lf 7895990184446622285868) (lf 12685041829) (lf 12685041829)) (node (lf 14832787653) (lf 124805710135316) (lf 14832787653) (lf 14832787653)) (node (lf 14093884496544902529086) (lf 855766396733407252) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2080563215) (lf 102263507845178) (lf 2080563215) (lf 2080563215)) (node (lf 4228341807) (lf 837765196256067630) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 1022425978204897318) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 1153025968278323222) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3539291) (lf 999907980739133488) (lf 1351813)) (node (lf 11342766245) (lf 918829986595848220) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 8412679170193105797178) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 17181728990) (lf 1941733) (lf 1941733))) (node (node (lf 918828891447050372) (lf 94567060045852) (lf 140752388079678) (lf 918828891447050372)) (node (lf 34637770711055) (lf 1035953265466703900) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551566) (lf 1144040757645852768) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1728691) (lf 140752387670028) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1144001175831429150) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 7527109346167288709164) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1022407285433204758) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249067261) (lf 846773490995822612) (lf 17249067261) (lf 17249067261))) (node (node (lf 999886538786652302) (lf 117656804655190) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 1135002771931267118) (lf 69823216672799) (lf 69823216672799)) (node (lf 1062977070778040484) (lf 124809469362224) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3457327) (lf 6936804518712649908250) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3539303) (lf 7969849224932702535736) (lf 335889)) (node (lf 3959775243) (lf 125351036895260) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 9372080998813587701818) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 936825693675880460) (lf 1958119) (lf 1958119))) (node (node (lf 7600842263877932630150) (lf 112159246352412) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 7895990176750040891422) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 846753702403866636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114783975) (lf 1153003977508569102) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673631771) (lf 837765197128482862) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 963864884700430380) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002144061571222) (lf 1022420479841370138) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 936853181466918932) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 126452763508832) (lf 11476967587) (lf 11476967587)) (node (lf 499769) (lf 927853678659469366) (lf 499769) (lf 499769)) (node (lf 8781695141208057757862) (lf 855787289937690684) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 140752387784730) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3375437) (lf 1153025969352065062) (lf 548871)) (node (lf 1368103) (lf 783713199668314140) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 138546787336246) (lf 15369543875) (lf 15369543875)) (node (lf 909411) (lf 124809469476926) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3473785) (lf 1153029269363392572) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1035940071326973980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12248998395249496195084) (lf 1144027563506270286) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638077617) (lf 990888684440387596) (lf 15638077617) (lf 15638077617))) (node (node (lf 936845489248256140) (lf 8053293063) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 797232803100295312) (lf 963857189729648670) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432081) (lf 1022424877082640398) (lf 14027432081) (lf 14027432081)) (node (lf 14020088513050675347516) (lf 999903580410855438) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4093878299) (lf 138547391594550) (lf 4093878299) (lf 4093878299)) (node (lf 4094009373) (lf 963865983540707374) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 1022425978070679588) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 1153012774138593302) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3490135) (lf 7674692308155511570480) (lf 1335435)) (node (lf 1035923583015338118) (lf 918828887084204060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486173379) (lf 7896125300132025040954) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 1022435876628267088) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 3506559) (lf 999907981678657598) (lf 13624369291)) (node (lf 130303739076749) (lf 1144031961552699420) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 8053850202) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 7969849200743446724620) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 927828393583034398) (lf 47832447049751) (lf 47832447049751)) (node (lf 12349489316) (lf 9297942734051098345516) (lf 12349489316) (lf 12349489316)) (node (lf 14497235140) (lf 124807186710548) (lf 14497235140) (lf 14497235140)) (node (lf 141304358953199) (lf 140747554865172) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 34636696870935) (lf 112159112298572) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 9298077843139431333934) (lf 4228309023) (lf 4228309023)) (node (lf 1876195) (lf 124809469280294) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 999917874599100438) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3440993) (lf 990910677089189936) (lf 188423)) (node (lf 11879653541) (lf 95663954444316) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 102262635184186) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 6493893502061884063756) (lf 16980484325) (lf 16980484325))) (node (node (lf 81604190059559036492267526) (lf 95666571690012) (lf 122060556255302) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 126451891093532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 1135032458745413732) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566565) (lf 855761998686879758) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 918828890909671468) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 837764095133827116) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804250415303) (lf 1022421579084578838) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 846777889042399252) (lf 3227907) (lf 3227907))) (node (node (lf 253981) (lf 117656804851798) (lf 253981) (lf 253981)) (node (lf 140200551866543) (lf 9298194936729743179822) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 140749300523056) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 1153022670011826202) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 1153029269094957112) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 139646432886812) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 112156629221452) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 1044912086343385100) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 117656804573212) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 918821190502891550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092016033906830) (lf 1022425976460066828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077785) (lf 1153006176531857422) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 32437673615379) (lf 95666437832750) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916399583387) (lf 9298122878036193493036) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1022431474957811738) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 140750776483860) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 138547391594592) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 112158239719478) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 936852083230507068) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 1153022670682914852) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 140752253665318) (lf 286739)) (node (lf 56628003266595) (lf 927828389891653660) (lf 56628003266595) (lf 56628003266595)) (node (lf 8412634141899923931268) (lf 8053850166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 1022425980218163268) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3375485) (lf 999913479102660668) (lf 1812062219)) (node (lf 97318390292621) (lf 963883575726948380) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 117655797973078) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1071986469257216176) (lf 7305739392490930634764) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1812127763) (lf 138546786828295) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 1035914782559698974) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 124809334865934) (lf 6107586627) (lf 6107586627)) (node (lf 141304224653501) (lf 999917874062229518) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1946329101) (lf 918836587491065914) (lf 1946329101) (lf 1946329101)) (node (lf 11658900734477227884572) (lf 1135002771930923054) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 140202699579551) (lf 1044959919126413348) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195163) (lf 990893083158052886) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3277145) (lf 7969849220534656024624) (lf 1597603)) (node (lf 3825541159) (lf 94564442800156) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 7896134307331279798330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023323630321834) (lf 140752723771472) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217805837) (lf 125353386082309) (lf 999913479236878398) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 8053800988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 1135032458745249882) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 990900779068473356) (lf 2023651) (lf 2023651))) (node (node (lf 87421443301523) (lf 86870344859678) (lf 87421443301523) (lf 87421443301523)) (node (lf 34638441930775) (lf 963864884029079596) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 124809065988116) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358887615) (lf 122056125661204) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014032031887) (lf 113258623877198) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 963865985822670894) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 1022420481317765168) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 1044957169407819798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3375461) (lf 140752253747248) (lf 1237127)) (node (lf 15637815465) (lf 1135002771930857500) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 1035930175722487866) (lf 14027399367) (lf 14027399367)) (node (lf 16980484269) (lf 1152999579327774732) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938927759) (lf 9060139036) (lf 140752254009424) (lf 96217938927759)) (node (lf 105015240155303) (lf 139646433427484) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945487) (lf 1022395190134030348) (lf 122609573945487) (lf 122609573945487)) (node (lf 8121147479) (lf 5682272792713718054926) (lf 8121147479) (lf 8121147479))) (node (node (lf 466969) (lf 94564442800133) (lf 466969) (lf 466969)) (node (lf 34638710399003) (lf 9297996777246626889772) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976631447) (lf 1022435872735952918) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 140749836845076) (lf 3514795) (lf 3514795))) (node (node (lf 237593) (lf 8926265434) (lf 237593) (lf 237593)) (node (lf 139650796044462) (lf 918836583665713206) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777063) (lf 1022421581366280248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 1153024869035114522) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646727) (lf 3285391) (lf 1153040264211398712) (lf 1646727)) (node (lf 12550758563) (lf 102260621656092) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 112158239883340) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 1153003977374351372) (lf 17114718383) (lf 17114718383))) (node (node (lf 139277) (lf 8926265372) (lf 139277) (lf 139277)) (node (lf 1450033) (lf 1134993975837900830) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 124809469067276) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872496543863466033208) (lf 7674638246268285353998) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 85231410240267290920763402) (lf 95665565057029) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 1026915279752134700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769369) (lf 124809469181978) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244303) (lf 14899970068) (lf 3244303) (lf 3244303))) (node (node (lf 10773096719422698307588) (lf 139646433230855) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13624713411) (lf 1035941170838618166) (lf 13624713411) (lf 13624713411)) (node (lf 108807751456828358694338600) (lf 124809335242812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473729) (lf 8560081975002093977638) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 7674674293757002055728) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1026907583170199580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 1135032458745249846) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 124809469526084) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 3473789) (lf 1153040264479834172) (lf 9597722763)) (node (lf 103915728511141) (lf 1135020364117164060) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849541) (lf 1135024762163822678) (lf 121509793849541) (lf 121509793849541)) (node (lf 974965) (lf 1153022669072302092) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 139646432673799) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 8486529181489698734110) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 140754333843470) (lf 1728659) (lf 1728659)) (node (lf 1153060609606910140) (lf 1044957168870948878) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1302559) (lf 102261024309253) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 7896044228741662457902) (lf 16980091053) (lf 16980091053)) (node (lf 139652943757470) (lf 846767996055027750) (lf 139652943757470) (lf 139652943757470)) (node (lf 3211553) (lf 999902481436082198) (lf 3211553) (lf 3211553)))) (node (node (node (lf 172037) (lf 3391835) (lf 7305793455477668479024) (lf 172037)) (node (lf 7046766629) (lf 1135001672419213340) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 15235530972) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835723) (lf 86863432089607) (lf 8560262132181328658494) (lf 112711552835723)) (node (lf 1433647) (lf 126450683084828) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1135032458745249888) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 999917873928011788) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 1035914784774340638) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855654) (lf 1035922479140749356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 127558583386132) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445881521099734106334) (lf 120957419438100) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218043535) (lf 113258624122958) (lf 122606218043535) (lf 122606218043535)) (node (lf 34638576082975) (lf 1144009971320176686) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 1022425978875985968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 6936768489915630878746) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204807) (lf 3359079) (lf 7674692312553558081592) (lf 204807)) (node (lf 3020251171) (lf 113254932594716) (lf 3020251171) (lf 3020251171)) (node (lf 14564270277) (lf 8486529196882861523002) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 792710503452540940) (lf 7449927727) (lf 7449927727))) (node (node (lf 113810124955787) (lf 102263641554972) (lf 140752388292696) (lf 113810124955787)) (node (lf 105015105904807) (lf 774706003769131038) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439694991) (lf 1022407284762116108) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523800631) (lf 7305586271203111387150) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 1135001673023848492) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 918828890037256236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068439) (lf 1022408385213284378) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 120958896013332) (lf 3211529) (lf 3211529))) (node (node (lf 794641) (lf 139647037456474) (lf 794641) (lf 794641)) (node (lf 4228325425) (lf 1026922976333217846) (lf 4228325425) (lf 4228325425)) (node (lf 131407143297191) (lf 1022435875017654328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 1153035864151556122) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3424627) (lf 1044957171689521208) (lf 1646725)) (node (lf 33538393350181) (lf 102262634922012) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 1144026463994839116) (lf 13893197963) (lf 13893197963)) (node (lf 17248936113) (lf 999883789067042828) (lf 17248936113) (lf 17248936113))) (node (node (lf 663569) (lf 125353251864604) (lf 663569) (lf 663569)) (node (lf 3288703017) (lf 837756398149779486) (lf 3288703017) (lf 3288703017)) (node (lf 12396576851988690042896) (lf 1022399588314824718) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040507) (lf 999900281875922958) (lf 1040507) (lf 1040507))) (node (node (lf 837756402512576650) (lf 1144009971924451374) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 1144008871808598060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564384969) (lf 140754333941786) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 17181687828) (lf 3195157) (lf 3195157))) (node (node (lf 10773348923201055662084) (lf 125353252028516) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8338874188302428700867) (lf 117654187327542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241481) (lf 140750105632828) (lf 15638241481) (lf 15638241481)) (node (lf 3195205) (lf 999900283486535718) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 999902482509824038) (lf 155653)) (node (lf 15369314469) (lf 139646903238776) (lf 15369314469) (lf 15369314469)) (node (lf 11953940561512800755716) (lf 125351037190198) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1007725) (lf 1022425979815510078) (lf 1007725) (lf 1007725))) (node (node (lf 1646745) (lf 3408249) (lf 1153025970828460092) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 112156226453532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 1035941170838765646) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906513073) (lf 6936768482219049484300) (lf 15906513073) (lf 15906513073))) (node (node (lf 11879456909) (lf 126452897726492) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 918821191845249054) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 846754801915494414) (lf 14027448521) (lf 14027448521)) (node (lf 2056379) (lf 1153024868229808142) (lf 2056379) (lf 2056379))) (node (node (lf 837756402512576650) (lf 9060483126) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064438813) (lf 1135001672419835948) (lf 33539064438813) (lf 33539064438813)) (node (lf 1558312547386998810) (lf 1022420480512458788) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162391) (lf 7305658333195195957270) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3408215) (lf 1153022671488221232) (lf 1204359)) (node (lf 8486285992611741450374) (lf 783720896249823260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393167559) (lf 138546787582006) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056431) (lf 124809335324742) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 3408255) (lf 1153049060572987452) (lf 11476787339)) (node (lf 130304007577741) (lf 1035945568885194780) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 1144031961552978006) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 999902480764993548) (lf 974931) (lf 974931))) (node (node (lf 1243006692703223812) (lf 86870478733342) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685090981) (lf 783720899202629676) (lf 12685090981) (lf 12685090981)) (node (lf 14832836805) (lf 124806381305876) (lf 14832836805) (lf 14832836805)) (node (lf 1720444884832141374) (lf 972859988789870612) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4228112407) (lf 1135009369605242938) (lf 4228112407) (lf 4228112407)) (node (lf 4228341791) (lf 9297996778346138517550) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 1022431475763118118) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 999907978994302998) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3318163) (lf 8560181059691454447664) (lf 1613957)) (node (lf 11879653543) (lf 927837185984806940) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 963872582892437562) (lf 5436416069) (lf 5436416069)) (node (lf 2072813) (lf 17181925598) (lf 2072813) (lf 2072813))) (node (node (lf 918828891648401540) (lf 95660598853637) (lf 7674737355146901635140) (lf 918828891648401540)) (node (lf 91276186993368266130636814) (lf 125352379449372) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920480632667160590) (lf 138546787582048) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1126035161941164210) (lf 675618010907705358) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1677910037) (lf 783720902088310828) (lf 1677910037) (lf 1677910037)) (node (lf 3825655849) (lf 7600896322462261133356) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 1022408384944848918) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249059068) (lf 120958090608660) (lf 17249059068) (lf 17249059068))) (node (node (lf 999903581552459926) (lf 1026938371845161046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216607263) (lf 1144009971320225838) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062975421309026468) (lf 1044959919931719728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522863) (lf 7010591495007622332442) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598033) (lf 3178857) (lf 990896383974686776) (lf 598033)) (node (lf 11745468587) (lf 126450682740764) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 927853679867445324) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 972854491231715340) (lf 2089199) (lf 2089199))) (node (node (lf 7600842271574581174406) (lf 113254932381701) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458745999) (lf 783713203023888414) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781587041621250719886) (lf 1022420478901846028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783959) (lf 7010456380421731205134) (lf 17114783959) (lf 17114783959))) (node (node (lf 50029859676187) (lf 837765192095219719) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559963) (lf 8412679162496524402732) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076770979996205891734) (lf 1130507970409906202) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 120959030247444) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 126452897726560) (lf 12013838499) (lf 12013838499)) (node (lf 499761) (lf 963882476215304246) (lf 499761) (lf 499761)) (node (lf 9076870067985174806694) (lf 882808887701962812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277117) (lf 7231916400593078714404) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 1153030367398641702) (lf 155659)) (node (lf 30239724216359) (lf 86865042718748) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963909) (lf 139646433181750) (lf 13758963909) (lf 13758963909)) (node (lf 909387) (lf 138003609010238) (lf 909387) (lf 909387))) (node (node (lf 1006739467) (lf 3539321) (lf 990900782289698876) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 112158239719452) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 1135020364117508174) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248690353) (lf 1153018271025725452) (lf 17248690353) (lf 17248690353))) (node (node (lf 1204243) (lf 9060679708) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 86867861782558) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1022425976594284558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065756220) (lf 1153025967741452302) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 15944730714125) (lf 138547525812278) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107757) (lf 95663551856686) (lf 8389107757) (lf 8389107757)) (node (lf 16913244364) (lf 1022431475628900388) (lf 16913244364) (lf 16913244364)) (node (lf 3293463) (lf 7010555464011580047382) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3178841) (lf 990895283926171696) (lf 1597579)) (node (lf 1384489) (lf 927836086473162780) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 918836585008037946) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 124809335406672) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 8560181067388035842110) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 6443188252) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793800333) (lf 138546787385434) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 990896381021896716) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 927828393717252126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12617924772) (lf 837764092583657516) (lf 12617924772) (lf 12617924772)) (node (lf 14765670596) (lf 124807723646996) (lf 14765670596) (lf 14765670596)) (node (lf 141304358953183) (lf 846761396367736852) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 87421577519247) (lf 1026932874152804428) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341879) (lf 7896134300734210031662) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 1044959919260631078) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 1153040261929697302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3473761) (lf 999917876343930928) (lf 319495)) (node (lf 12416524453) (lf 1026916379263352860) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 1135009369000984634) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 7010402336126691033100) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370651179753903570950) (lf 3624108037) (lf 140752253927494) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 1135033558256893980) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609573945543) (lf 1144039658134372452) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023543) (lf 120955808677902) (lf 2023543) (lf 2023543))) (node (node (lf 204821) (lf 927836090164428844) (lf 204821) (lf 204821)) (node (lf 8120639529) (lf 8412553061706957799468) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 1022424877619511318) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 936849882931986452) (lf 3260675) (lf 3260675))) (node (node (lf 6509813789) (lf 1135024762768031830) (lf 6509813789) (lf 6509813789)) (node (lf 140200551866527) (lf 1135002771931463726) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 140754334122032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 7010609509406131847194) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187975) (lf 3441003) (lf 990900782021263416) (lf 1187975)) (node (lf 11745452195) (lf 918836583665713180) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 112158239834188) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 140746883760140) (lf 16040911055) (lf 16040911055))) (node (node (lf 139279) (lf 6040027141) (lf 139279) (lf 139279)) (node (lf 8781505959783715651726) (lf 963857187447685150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 1022431474018287628) (lf 1712209) (lf 1712209)) (node (lf 66527500640313) (lf 990883187016384526) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738740763) (lf 95666437881902) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 94564443177004) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348809) (lf 1022435873004388378) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 120960238354452) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 138547525812320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 1135019264605519926) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 1022431477239513148) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 1153024869706203172) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3457359) (lf 140752387883046) (lf 548883)) (node (lf 56628540137507) (lf 963857187447488540) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 138546787385398) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1022431477776384068) (lf 614443) (lf 614443))) (node (node (lf 5033287691) (lf 3391869) (lf 1153035866433257532) (lf 5033287691)) (node (lf 103915460059301) (lf 113255738097692) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 1026938369496318038) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153052362329948336) (lf 7969822179145682452492) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 5570224147) (lf 138547525812252) (lf 5570224147) (lf 5570224147)) (node (lf 1532083) (lf 86869472444446) (lf 1532083) (lf 1532083)) (node (lf 6107586579) (lf 124809469083662) (lf 6107586579) (lf 6107586579)) (node (lf 141304224522429) (lf 1153040261392826382) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4093878293) (lf 927843786745823290) (lf 4093878293) (lf 4093878293)) (node (lf 12685107373) (lf 1144009971319881774) (lf 12685107373) (lf 12685107373)) (node (lf 140202699514015) (lf 140752723410980) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244315) (lf 999900282412793878) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 990896383437815856) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1026915279751708700) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 927843783860142138) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 124809469689944) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 126452897726469) (lf 1153035866567475262) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 138546787336220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 138546787582042) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 1153030365653811212) (lf 2023635) (lf 2023635))) (node (node (lf 118208171548823) (lf 86870479077406) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 94564040228908) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 15235514388) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358756543) (lf 140747823333396) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218076303) (lf 113258623926350) (lf 122606218076303) (lf 122606218076303)) (node (lf 34638576148527) (lf 9298122879135705120814) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 855780692867924016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 140752387751958) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3391845) (lf 140752387964976) (lf 1368199)) (node (lf 15637881001) (lf 1144009971319816220) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 102262635233338) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 675616911396077580) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124972175) (lf 102258473926661) (lf 140752388227152) (lf 113810124972175)) (node (lf 97318524477583) (lf 1144052852273938460) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 124803965157388) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147447) (lf 6124994650483552600078) (lf 8121147447) (lf 8121147447))) (node (node (lf 729113) (lf 94564442800135) (lf 729113) (lf 729113)) (node (lf 32439015923739) (lf 7896125292435443646508) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 124809334931478) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 855787287454646292) (lf 3547567) (lf 3547567))) (node (node (lf 237585) (lf 9060483162) (lf 237585) (lf 237585)) (node (lf 139650796044446) (lf 963872580610506806) (lf 139650796044446) (lf 139650796044446)) (node (lf 135805324288199) (lf 1022424879901212728) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473719) (lf 990896381961420826) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1187973) (lf 3482023) (lf 122060556140600) (lf 1187973)) (node (lf 12550758539) (lf 102261024309276) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1135019264605683788) (lf 13758980291) (lf 13758980291)) (node (lf 16040714415) (lf 6936669403027247153164) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 6442680327) (lf 3288473613) (lf 3288473613)) (node (lf 3288719405) (lf 1144001175226859550) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 1044959917515800588) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543862660726840) (lf 990888684574605326) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85232590831888008332066826) (lf 95666438078510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 1035922479141093420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792317210438467608) (lf 138003608715290) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260687) (lf 127558113624084) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 139647037456480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 113257751363638) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 122058407960636) (lf 15638257893) (lf 15638257893)) (node (lf 3522881) (lf 1153018272770555942) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 7969822198936891752496) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1035914782559158300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1144039658134208566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 1044959921273897028) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 3506557) (lf 122060556173372) (lf 10403029131)) (node (lf 97318390243469) (lf 1144027563506122780) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1144031961552781398) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 7010609501709550452748) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 139647037456412) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 1144001175227400222) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 124804636262420) (lf 14430134467) (lf 14430134467)) (node (lf 1139548160517701820) (lf 140752387686414) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2080595991) (lf 102263507648570) (lf 2080595991) (lf 2080595991)) (node (lf 138551150198956) (lf 837765194242801710) (lf 138551150198956) (lf 138551150198956)) (node (lf 139652943691934) (lf 1022420480646676518) (lf 139652943691934) (lf 139652943691934)) (node (lf 3244321) (lf 1153024868766679062) (lf 3244321) (lf 3244321)))) (node (node (node (lf 303109) (lf 3440987) (lf 990899681972748336) (lf 303109)) (node (lf 3825606697) (lf 1144008871808172060) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 9371873833230728282170) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 127558584336488) (lf 8389501005) (lf 8389501005))) (node (node (lf 774698310208405636) (lf 86870478536732) (lf 1153040264614051902) (lf 774698310208405636)) (node (lf 34637904994343) (lf 8053850140) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1144039658134208608) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 122060555780108) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 86870479274014) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 94566053494828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 17181728788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445881521099734106302) (lf 122056931065876) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365592727) (lf 1135020364721520718) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823216705583) (lf 1026916379263762478) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132901) (lf 1022431476434206768) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506477) (lf 7010555466210603302938) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598023) (lf 3408231) (lf 990895284463042616) (lf 598023)) (node (lf 3959791659) (lf 117653515976732) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 9371972912422530613306) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 846753699786293260) (lf 8523735119) (lf 8523735119))) (node (node (lf 113811198828687) (lf 112155286536197) (lf 127558248792168) (lf 113811198828687)) (node (lf 96218744414351) (lf 783713200205316126) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491847) (lf 1022408384273760268) (lf 131406606491847) (lf 131406606491847)) (node (lf 7986798679) (lf 7969669057857863204878) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 95666437537838) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 9298077842039919706156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804116066455) (lf 1022413882771505178) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 122058407641108) (lf 3227913) (lf 3227913))) (node (node (lf 10625756948515482959888) (lf 125351037239301) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 516153) (lf 102262634922038) (lf 516153) (lf 516153)) (node (lf 135805189808295) (lf 124809335210040) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 1153040262198132762) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3506547) (lf 140752388030520) (lf 1253521)) (node (lf 26941055082509) (lf 1135009369000722460) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 963883576398102606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040730801) (lf 1153006176397639692) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436219409) (lf 125351036682247) (lf 5436219409) (lf 5436219409)) (node (lf 3288702993) (lf 837756398552432670) (lf 3288702993) (lf 3288702993)) (node (lf 12396644407632502259728) (lf 1022401787338113038) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007707) (lf 1153022669206519822) (lf 1007707) (lf 1007707))) (node (node (lf 86871821664394) (lf 102263507337270) (lf 86871821664394) (lf 86871821664394)) (node (lf 1548349) (lf 1026915281094344748) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 1022408385884373028) (lf 14564384921) (lf 14564384921)) (node (lf 3227925) (lf 7010456384819777716246) (lf 3227925) (lf 3227925))) (node (node (lf 11342749859) (lf 1135032459349426276) (lf 11342749859) (lf 11342749859)) (node (lf 1613893) (lf 1035945568885194806) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 140752723607612) (lf 15638241449) (lf 15638241449)) (node (lf 3260741) (lf 8560118003799113007142) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 990896382766727206) (lf 548869)) (node (lf 15369347237) (lf 1144052852877934716) (lf 15369347237) (lf 15369347237)) (node (lf 13758931139) (lf 126450683035702) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 1022431477373730878) (lf 893003) (lf 893003))) (node (node (lf 1646761) (lf 3424633) (lf 7969876248729490063420) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 112156629106716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 113257751511118) (lf 59928820162573) (lf 59928820162573)) (node (lf 17248886993) (lf 7010555458514021908492) (lf 17248886993) (lf 17248886993))) (node (node (lf 14026940557) (lf 8053293061) (lf 14026940557) (lf 14026940557)) (node (lf 11879686313) (lf 927828391100006430) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 1022420479036063758) (lf 14027448465) (lf 14027448465)) (node (lf 2072701) (lf 7969849201842958352398) (lf 2072701) (lf 2072701))) (node (node (lf 1946378261) (lf 125353251864630) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860077) (lf 837765192095285294) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696388194831515674) (lf 1022421580024102948) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 990883187553255446) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3424599) (lf 7010609521500759752752) (lf 1335431)) (node (lf 1035920284480454790) (lf 94561624227868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 139646433427510) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958091) (lf 124809469542470) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 3441023) (lf 990899682912272446) (lf 13624270987)) (node (lf 103915460010125) (lf 117655797940252) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 125351037239386) (lf 130306960662733) (lf 130306960662733)) (node (lf 974899) (lf 8560136003903971360780) (lf 974899) (lf 974899))) (node (node (lf 1243008891927830532) (lf 837756401169678366) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 103366442500260) (lf 783720899605282860) (lf 103366442500260) (lf 103366442500260)) (node (lf 120960776290500) (lf 124806918242324) (lf 120960776290500) (lf 120960776290500)) (node (lf 1720444884832075838) (lf 120956345565204) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 4228112399) (lf 1144016568860000314) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 9371783754641110941742) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 1022435873809694758) (lf 811075) (lf 811075)) (node (lf 3260709) (lf 999913476552523798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1153030368069730352) (lf 1105927)) (node (lf 12416524455) (lf 963865983540641820) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 9298122885732774887482) (lf 5973286981) (lf 5973286981)) (node (lf 1941709) (lf 140753059471464) (lf 1941709) (lf 1941709))) (node (node (lf 1171471) (lf 95666437472284) (lf 999917877820325958) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1135032458745249820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300615) (lf 139646433427552) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389599349) (lf 747675606019375118) (lf 8389599349) (lf 8389599349))) (node (node (lf 204823) (lf 94566925910060) (lf 204823) (lf 204823)) (node (lf 3825655833) (lf 7896044227642150830124) (lf 3825655833) (lf 3825655833)) (node (lf 135804653084887) (lf 1022418280549646358) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162371) (lf 122057602236436) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 1035945571099918422) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 96114251522628260181950494) (lf 1026916380605972526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1892455) (lf 140749300326448) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 990893083426488346) (lf 3178801) (lf 3178801)))) (node (node (node (lf 335897) (lf 3309929) (lf 999903583229427768) (lf 335897)) (node (lf 11611234467) (lf 8053506076) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 963882476886474828) (lf 5302231115) (lf 5302231115)) (node (lf 1958095) (lf 120955674460172) (lf 1958095) (lf 1958095))) (node (node (lf 7600842271574514024582) (lf 113258623778844) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 9371729702649489375262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092566125297806) (lf 1022421578413490188) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781975) (lf 990876589946519566) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437539397651) (lf 918829990421299246) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399648939) (lf 8486466138791496826924) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002144061472918) (lf 1022424877887946778) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 122058541875220) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 8926462048) (lf 11476983971) (lf 11476983971)) (node (lf 466993) (lf 112156226453558) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 1022424880169648188) (lf 1908841) (lf 1908841)) (node (lf 3244351) (lf 1153018272636338212) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 999917875672842278) (lf 286731)) (node (lf 56628540153895) (lf 837756396002066460) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369576645) (lf 125351037239350) (lf 15369576645) (lf 15369576645)) (node (lf 909355) (lf 1044959920871243838) (lf 909355) (lf 909355))) (node (node (lf 1812045835) (lf 3187075) (lf 1153030368875036732) (lf 1812045835)) (node (lf 97318390292645) (lf 1135019264605519900) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 1144027563506466894) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1153052362330144976) (lf 6936804511016068513804) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1543675923) (lf 138546786828293) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1144001175227154462) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690684) (lf 1153030365788028942) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537051025429) (lf 139646903238710) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107741) (lf 95663954509870) (lf 8389107741) (lf 8389107741)) (node (lf 140202699579599) (lf 124809335046180) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326231) (lf 999895884366217238) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3211609) (lf 999902483180912688) (lf 1335443)) (node (lf 2751782949) (lf 963864884028997660) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 918836586618650682) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056363) (lf 124809469624400) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 95666437472263) (lf 7969930293024530235454) (lf 1155085)) (node (lf 6936768500368374268044) (lf 125351037190172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 139646433230938) (lf 130305886822541) (lf 130305886822541)) (node (lf 111830139851395718072385586) (lf 999903580276637708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 963857190736281630) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12617973924) (lf 918828887084285996) (lf 12617973924) (lf 12617973924)) (node (lf 14765719748) (lf 124807857881108) (lf 14765719748) (lf 14765719748)) (node (lf 141304358953151) (lf 855768595756695572) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014032031895) (lf 112159112495180) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228243487) (lf 927837187193028654) (lf 4228243487) (lf 4228243487)) (node (lf 1859779) (lf 1022418282294476848) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 122060555862038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3490145) (lf 1153040263674527792) (lf 581639)) (node (lf 15637749925) (lf 1035923578652311580) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1144016568389943354) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 7674485122781442850828) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723237347941498886) (lf 8925921308) (lf 140752388145222) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 1144040757645852700) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967751) (lf 1135033558257041510) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523817079) (lf 122055320305678) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 963864887183458348) (lf 3825410069) (lf 3825410069)) (node (lf 12416516248) (lf 8486340038001930223660) (lf 12416516248) (lf 12416516248)) (node (lf 135804250415255) (lf 1022425977131155478) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 120958627545108) (lf 3326211) (lf 3326211))) (node (node (lf 6509813777) (lf 1144031962157006934) (lf 6509813777) (lf 6509813777)) (node (lf 140200551768223) (lf 1144009971320422446) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 846777891659677752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 990895282449776666) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1253511) (lf 3457387) (lf 990906279579484216) (lf 1253511)) (node (lf 12550791339) (lf 927843783054671900) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 1026932871938179148) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 7305586270103599759372) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 8926216220) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 86867861487646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 1022435872064864268) (lf 53331750412365) (lf 53331750412365)) (node (lf 13872496543863466164312) (lf 1153012773601722382) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707987) (lf 95666572099630) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 94566053789740) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 124809334964250) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 140751447654420) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 139646433230853) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 113255738097718) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 972880880249536572) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408193) (lf 6789194543922755797030) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3490127) (lf 6936804530807277813808) (lf 548899)) (node (lf 56628540203047) (lf 86867458637852) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 139646433230902) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 1022435875822960708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2885902347) (lf 3416479) (lf 990910677894496316) (lf 2885902347)) (node (lf 95119232770189) (lf 113256140750876) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 1035945568885276758) (lf 121510062301387) (lf 121510062301387)) (node (lf 1153052362061512880) (lf 990893082486964236) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10403111059) (lf 139646432673797) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1134993975838244894) (lf 1466531) (lf 1466531)) (node (lf 1761491) (lf 1044959917650018318) (lf 1761491) (lf 1761491)) (node (lf 139104127525053) (lf 122060555796494) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4093878285) (lf 963872583764852794) (lf 4093878285) (lf 4093878285)) (node (lf 16980091067) (lf 7527109347266800336942) (lf 16980091067) (lf 16980091067)) (node (lf 139652943757518) (lf 1022413883576811558) (lf 139652943757518) (lf 139652943757518)) (node (lf 3277083) (lf 1153022669743390742) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3342681) (lf 999903582692556848) (lf 1089541)) (node (lf 3288670245) (lf 1035922479140667420) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 927843784262795322) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 1044959922616074328) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000833945388945089052676) (lf 86863432089605) (lf 990910678028714046) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 139646433181724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1035953265466703968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 990906276626694156) (lf 2023603) (lf 2023603))) (node (node (lf 118208171532435) (lf 1026907585519583262) (lf 118208171532435) (lf 118208171532435)) (node (lf 30239992635415) (lf 94564442882092) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788998) (lf 16846127124) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140204310388959) (lf 120957285203988) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122608365592731) (lf 113258758144078) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638576148511) (lf 95663954804782) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280644) (lf 1022421580829409328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 1153012774407028762) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1153049059767681072) (lf 1630343)) (node (lf 1400875) (lf 102258474139676) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1135009369001033786) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 693631310173995020) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198713999) (lf 102263507337244) (lf 122060556402776) (lf 113811198713999)) (node (lf 105015240155279) (lf 774706000950558750) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439695047) (lf 1022399588180606988) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800679) (lf 6493929531958414721038) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1026915281966759980) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 918828888023990316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653068487) (lf 124809469149206) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 936852081955274772) (lf 3383707) (lf 3383707))) (node (node (lf 794653) (lf 8926462042) (lf 794653) (lf 794653)) (node (lf 139650795946142) (lf 102260621656118) (lf 139650795946142) (lf 139650795946142)) (node (lf 135805324288167) (lf 1022425979412856888) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522871) (lf 999903581216161818) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253509) (lf 3359091) (lf 1044956072177893432) (lf 1253509)) (node (lf 6862972516324592599178) (lf 1026922976333217820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 1144026463994642508) (lf 13758980235) (lf 13758980235)) (node (lf 17248936169) (lf 7010456379322219577356) (lf 17248936169) (lf 17248936169))) (node (node (lf 5435957261) (lf 9060483100) (lf 5435957261) (lf 5435957261)) (node (lf 3288719401) (lf 7600896314765679738910) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395921) (lf 140752723214348) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496542763149099064) (lf 999895883829346318) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 102815008776339) (lf 95665565057031) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 94566053838892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900403601495359512) (lf 1044959918455324698) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326223) (lf 17181671444) (lf 3326223) (lf 3326223))) (node (node (lf 10773348921001831055364) (lf 1035953267547095140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14161600707) (lf 1135020364117164086) (lf 14161600707) (lf 14161600707)) (node (lf 15638257865) (lf 1044938474623098940) (lf 15638257865) (lf 15638257865)) (node (lf 3547567) (lf 6936804525309719674918) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 990893084902883376) (lf 1335429)) (node (lf 96218610196643) (lf 86869471903772) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 126451891093558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 140752723673156) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 3539325) (lf 1044956072446328892) (lf 11476770955)) (node (lf 130304007577765) (lf 117653784674332) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 1026938370838528086) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 7674692288364302270476) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 774706006252159006) (lf 14161240211) (lf 14161240211)) (node (lf 12685090995) (lf 783720896786710572) (lf 12685090995) (lf 12685090995)) (node (lf 14430134419) (lf 124804904730644) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 1153049057485979662) (lf 2089087) (lf 2089087))) (node (node (lf 2080595983) (lf 102261024309255) (lf 2080595983) (lf 2080595983)) (node (lf 1564735) (lf 837765194645454894) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1022421580158320678) (lf 6510288977) (lf 6510288977)) (node (lf 3277089) (lf 7969849206241004863510) (lf 3277089) (lf 3277089)))) (node (node (node (lf 565253) (lf 3473755) (lf 8560172052492199690288) (lf 565253)) (node (lf 7046832169) (lf 95661135872028) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 963872580879171642) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 17181728988) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 94560953008133) (lf 122060556189758) (lf 918813498284261508)) (node (lf 26941189316623) (lf 138546787385372) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 126451891093600) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1859795) (lf 1044956069225103372) (lf 1859795) (lf 1859795))) (node (node (lf 963857191877664902) (lf 1134993976442454046) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407757334) (lf 1135001672419295276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110882003) (lf 17181925396) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445881521099197104318) (lf 140748628738068) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122608365592719) (lf 1144027564110495822) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823216705567) (lf 1035923578652721198) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 124809335144496) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 990888685379911706) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335877) (lf 3424615) (lf 999902483717783608) (lf 335877)) (node (lf 3959808043) (lf 6040240156) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 1135009369001230394) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 855760899175251980) (lf 8523735087) (lf 8523735087))) (node (node (lf 6420178585566483398790) (lf 112159112134684) (lf 17181688028) (lf 6420178585566483398790)) (node (lf 105015105904783) (lf 6862972508620426952734) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 1022413881831981068) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986798647) (lf 990874390923231246) (lf 7986798647) (lf 7986798647))) (node (node (lf 118759605084310) (lf 95666571755566) (lf 118759605084310) (lf 118759605084310)) (node (lf 94905178124557991190806554) (lf 927836087681400876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061571270) (lf 1022418280818081818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 140750105313300) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 125353251864672) (lf 2617548835) (lf 2617548835)) (node (lf 516145) (lf 1135009369000722486) (lf 516145) (lf 516145)) (node (lf 9076870068535266394310) (lf 1044959920468590648) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 122060555894810) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3539315) (lf 7969849227131725791292) (lf 1384593)) (node (lf 33538393350157) (lf 1144016568389681180) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 963883578008715342) (lf 1679437) (lf 1679437)) (node (lf 17248919785) (lf 1153011673955860492) (lf 17248919785) (lf 17248919785))) (node (node (lf 9731956877) (lf 125353386082332) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 837756400163045406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 1022408384407977998) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007675) (lf 7010609502809062080526) (lf 1007675) (lf 1007675))) (node (node (lf 102265185853586) (lf 113258623778870) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094124077) (lf 9298185928430976794668) (lf 4094124077) (lf 4094124077)) (node (lf 119311374549144) (lf 1022413883442593828) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277077) (lf 990876590483390486) (lf 3277077) (lf 3277077))) (node (node (lf 11611185315) (lf 1144039658738401380) (lf 11611185315) (lf 11611185315)) (node (lf 55530505150531) (lf 117655797940278) (lf 55530505150531) (lf 55530505150531)) (node (lf 1049465172316979368) (lf 140750105829436) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342661) (lf 1153022670817132582) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 999903582021468198) (lf 155655)) (node (lf 8412490009117514285188) (lf 774706000279355420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 8053801014) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 124809335259198) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3449251) (lf 8560172059089269456956) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 1026932871938015260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386436) (lf 1135020364117311566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248886961) (lf 7231916387398939181068) (lf 17248886961) (lf 17248886961))) (node (node (lf 14027202705) (lf 8926461980) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 963857188119035934) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1022421578547707918) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756268) (lf 990896381156114446) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1946378253) (lf 8926462006) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860061) (lf 918829986595913774) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388194831515674) (lf 1022424878559035428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227927) (lf 999890386807996438) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3473751) (lf 7231970450385677025328) (lf 1204363)) (node (lf 1035923583082487942) (lf 837764092583575580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151171) (lf 1144052852273938486) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 1044959921408114758) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 3473791) (lf 1153029269497610302) (lf 11476885643)) (node (lf 130304812884133) (lf 1135024762163740700) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 126450683084890) (lf 121510062301325) (lf 121510062301325)) (node (lf 811091) (lf 1153024868095590412) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 918821194462494750) (lf 1237015) (lf 1237015)) (node (lf 12617973938) (lf 783720901215895596) (lf 12617973938) (lf 12617973938)) (node (lf 14765719762) (lf 103360737280020) (lf 14765719762) (lf 14765719762)) (node (lf 14093884496544902529086) (lf 122055857192980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 17044242358287) (lf 927853682350473292) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 918829987938271278) (lf 4228309039) (lf 4228309039)) (node (lf 811043) (lf 124809335062566) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 1153035863883120662) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3408225) (lf 1153035865627951152) (lf 122887)) (node (lf 15637749927) (lf 95663551791132) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 102261024571450) (lf 7047028805) (lf 7047028805)) (node (lf 1941677) (lf 6124958620587021942796) (lf 1941677) (lf 1941677))) (node (node (lf 25840603766799) (lf 95660598853639) (lf 8560262136579375169606) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 1144039658134208540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945547) (lf 1144052852273938528) (lf 122609573945547) (lf 122609573945547)) (node (lf 8121131109) (lf 828740400520003598) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 837764097616855084) (lf 3825410071) (lf 3825410071)) (node (lf 8120639543) (lf 837764094731173932) (lf 8120639543) (lf 8120639543)) (node (lf 122610110881943) (lf 846759199962005526) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 140749299908628) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552427150) (lf 117656670634070) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911243935) (lf 9298185929530488422446) (lf 105015911243935) (lf 105015911243935)) (node (lf 61029942616103) (lf 140752723509296) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211569) (lf 999900282681229338) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598041) (lf 3359083) (lf 1153025970560024632) (lf 598041)) (node (lf 12550774955) (lf 138546787041308) (lf 12550774955) (lf 12550774955)) (node (lf 5167996995) (lf 963882478497087564) (lf 5167996995) (lf 5167996995)) (node (lf 1958063) (lf 122055186087948) (lf 1958063) (lf 1958063))) (node (node (lf 1187857) (lf 113258757996572) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 837756396002263070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125265038) (lf 1022424876948422668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654554501334) (lf 999883789201260558) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 50031738724379) (lf 927837189676056622) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648923) (lf 963864886311043116) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 1022425977399590938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 140750239547412) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 9060679776) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969646010416) (lf 112156629106742) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500755045) (lf 891816086956720188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277119) (lf 7969822192339821985828) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548875) (lf 3359055) (lf 122060555993126) (lf 548875)) (node (lf 30239724199971) (lf 918821190502694940) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369609413) (lf 126450683084854) (lf 15369609413) (lf 15369609413)) (node (lf 811083) (lf 140754334236734) (lf 811083) (lf 811083))) (node (node (lf 2885787659) (lf 3219847) (lf 990906279847919676) (lf 2885787659)) (node (lf 103915728511147) (lf 1144026463994478620) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 117654187360342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1153052362330144944) (lf 7010591487311040937996) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1812111379) (lf 138547391594524) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 1026907583170740254) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 1022435872199081998) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050675347516) (lf 1153035863346249742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025421) (lf 139647037456438) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 95665565122606) (lf 68723570745373) (lf 68723570745373)) (node (lf 122609976598687) (lf 124809469263908) (lf 122609976598687) (lf 122609976598687)) (node (lf 3162395) (lf 1153018271696814102) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3227993) (lf 1153024870511509552) (lf 1597587)) (node (lf 3288670247) (lf 94564040146972) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 9298077849736501100602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 1044959922079203408) (lf 1663147) (lf 1663147))) (node (node (lf 42334217707533) (lf 102263507337223) (lf 990906279982137406) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 126450683035676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 1035953265466703962) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056439) (lf 1153025967607234572) (lf 2056439) (lf 2056439))) (node (node (lf 84023517546404981246148614) (lf 86870479028254) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 927836086473244716) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 124808529051668) (lf 1761367) (lf 1761367)) (node (lf 141304358887647) (lf 120956614033428) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218076311) (lf 963883578881130574) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 963865984212058158) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 846773493613166640) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 140752253534230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1171591) (lf 3514795) (lf 122060556075056) (lf 1171591)) (node (lf 12416589993) (lf 95665565057052) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1026922976333529146) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 990869992742436876) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723245044590043142) (lf 3624108039) (lf 122060556337232) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 138546787581980) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 138001326563388) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147495) (lf 140747017977870) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 94566926204972) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 837764096744439852) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 1022431474689376278) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 122058139172884) (lf 3416479) (lf 3416479))) (node (node (lf 794655) (lf 6443188229) (lf 794655) (lf 794655)) (node (lf 105015844126878) (lf 9372080992216517935150) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563297027211302) (lf 1022420481854636088) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 999902481704517658) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384583) (lf 3539307) (lf 1153035866164822072) (lf 1384583)) (node (lf 11745452171) (lf 963872580610506780) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 1035940071327137868) (lf 6107521035) (lf 6107521035)) (node (lf 17114718415) (lf 990874390789013516) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 9060433948) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 86869472100382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 124809334849548) (lf 44535523155985) (lf 44535523155985)) (node (lf 13872496543863466164280) (lf 7010555459613533536270) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738707979) (lf 1026916381478387758) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911211163) (lf 1135001672419590188) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 138003474497562) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 140751984590868) (lf 3211535) (lf 3211535))) (node (node (lf 55528357404707) (lf 139646903238752) (lf 55528357404707) (lf 55528357404707)) (node (lf 13356277955) (lf 113256140750902) (lf 13356277955) (lf 13356277955)) (node (lf 13282128667113555558440) (lf 120958896332860) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440961) (lf 990888686185218086) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 7010591507102250238000) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 86867861291036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834057990211) (lf 1035953265466703926) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958125) (lf 124809335308356) (lf 1958125) (lf 1958125))) (node (node (lf 5033385995) (lf 3441021) (lf 999917877149237308) (lf 5033385995)) (node (lf 103915460059277) (lf 113257751363612) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 117655798022230) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153051262549885104) (lf 999900281741705228) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12013723795) (lf 139646903238684) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 1144001175227203614) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 140752723230734) (lf 1728707) (lf 1728707)) (node (lf 1153060609606910172) (lf 140752253468686) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537050976269) (lf 102263507599418) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 7600896323561772761134) (lf 139100906021037) (lf 139100906021037)) (node (lf 122609909481630) (lf 1022418281623388198) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178785) (lf 7010609507207108591638) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106501) (lf 3359067) (lf 1153025970023153712) (lf 106501)) (node (lf 3825541157) (lf 94566053412892) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 927843785873408058) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693645) (lf 140752723837016) (lf 7315693645) (lf 7315693645))) (node (node (lf 112709673787531) (lf 86870344319004) (lf 999917877283455038) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 125351037239324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 125352379449440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1153035863212032012) (lf 2056419) (lf 2056419))) (node (node (lf 711652314142883974) (lf 1035914784640122910) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 1026915279751790636) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 15235530772) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140204310257855) (lf 855775192826560532) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 105014031999119) (lf 1026933973664432206) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 1135002771931217966) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 1022424879364341808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 6789194537325686030362) (lf 3391789) (lf 3391789)))) (node (node (node (lf 139271) (lf 3457381) (lf 7010609525898806263864) (lf 139271)) (node (lf 3154485291) (lf 112155286749212) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 1144016568389992506) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 738667307118788620) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911371) (lf 102258473926663) (lf 140752254074968) (lf 96217938911371)) (node (lf 131403519221903) (lf 774706003366477854) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 1022401787203895308) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800663) (lf 7010438366023221690382) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 1035922481221517356) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 918828888426643500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976533143) (lf 1044959918186889238) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 972880879511109652) (lf 3178761) (lf 3178761))) (node (node (lf 794649) (lf 138547391594586) (lf 794649) (lf 794649)) (node (lf 516157) (lf 102261024309302) (lf 516157) (lf 516157)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 1153025968546758682) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3391859) (lf 140752253812792) (lf 1384581)) (node (lf 1417261) (lf 1035930175722176540) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1135019264605880396) (lf 13893198019) (lf 13893198019)) (node (lf 17248936145) (lf 990876589812301836) (lf 17248936145) (lf 17248936145))) (node (node (lf 401425) (lf 125351036682245) (lf 401425) (lf 401425)) (node (lf 3288719377) (lf 7896044219945569435678) (lf 3288719377) (lf 3288719377)) (node (lf 101553310987325458780586000) (lf 124804099375118) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1024123) (lf 1153018271159943182) (lf 1024123) (lf 1024123))) (node (node (lf 102815008776331) (lf 1144009971790233646) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 1135001672419639340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900407449987383320) (lf 140752723329050) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178773) (lf 127558247841812) (lf 3178773) (lf 3178773))) (node (node (lf 10773348923200854310916) (lf 1035953267681312868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 117653784674358) (lf 14161633475) (lf 14161633475)) (node (lf 15638257833) (lf 1044959920737026108) (lf 15638257833) (lf 15638257833)) (node (lf 3178821) (lf 990893084231794726) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 999900284157624368) (lf 1597573)) (node (lf 127005338427555) (lf 1134993975837704220) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1135033558256894006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 1022431477910601798) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 3359103) (lf 140752253845564) (lf 13624254603)) (node (lf 103915728511117) (lf 117654187327516) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 9298185951520720978006) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 7969840193544191967244) (lf 958515) (lf 958515))) (node (node (lf 945853788618670227) (lf 774706006386376734) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416606373) (lf 6862972516317008347180) (lf 12416606373) (lf 12416606373)) (node (lf 14832836819) (lf 124805575901204) (lf 14832836819) (lf 14832836819)) (node (lf 1720444884832141422) (lf 828744798566531092) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 4228112411) (lf 1026922978548154426) (lf 4228112411) (lf 4228112411)) (node (lf 4228341815) (lf 8486340039101441851438) (lf 4228341815) (lf 4228341815)) (node (lf 193520556769360) (lf 1022424878693253158) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326241) (lf 999903580947726358) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155205) (lf 3490139) (lf 1153029268558086192) (lf 1155205)) (node (lf 7046897705) (lf 837765192095219740) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 963872581281824826) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 127558584352872) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 94566925828124) (lf 140752253861950) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 139646433230876) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322785372643846045710) (lf 1135033558256894048) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1859763) (lf 140752253452300) (lf 1859763) (lf 1859763))) (node (node (lf 963857191810515078) (lf 1144001175697211422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 1144008871808253996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 1022401787874983958) (lf 119311441748167) (lf 119311441748167)) (node (lf 9408965512754617893054) (lf 828759092217905172) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 855771350710796430) (lf 117656670388310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216672815) (lf 95665565466670) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062977070778040516) (lf 138003474677808) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408175) (lf 1153018271965249562) (lf 3408175) (lf 3408175)))) (node (node (node (lf 204817) (lf 3457383) (lf 1153024871048380472) (lf 204817)) (node (lf 3959775267) (lf 6442893340) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 1144016568390189114) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 882782497342128140) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600770206283894702214) (lf 112155286536199) (lf 140753059430504) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 7527055295275178770462) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 1022418279878557708) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 999881590177972238) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 837765192095219717) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 963864884297777196) (lf 105016045559987) (lf 105016045559987)) (node (lf 8191327264458147414166) (lf 846761398985261082) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 891817184522125332) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 126450683084805) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 1144016568389681206) (lf 4094107697) (lf 4094107697)) (node (lf 9076870068535266394278) (lf 140752723574840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 140752253567002) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3252619) (lf 990896384243122236) (lf 1646737)) (node (lf 33538124849165) (lf 927853678659469340) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 113256140849230) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248919761) (lf 7010510422517748121612) (lf 17248919761) (lf 17248919761))) (node (node (lf 11879456911) (lf 126450682527749) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 9297996769550045495326) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 1022413881966198798) (lf 14027448525) (lf 14027448525)) (node (lf 2072827) (lf 990895281644470286) (lf 2072827) (lf 2072827))) (node (node (lf 102265185853578) (lf 117656670355510) (lf 102265185853578) (lf 102265185853578)) (node (lf 4094124061) (lf 1035922480349102124) (lf 4094124061) (lf 4094124061)) (node (lf 1558312547387064394) (lf 1022418281489170468) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293461) (lf 999883789738131478) (lf 3293461) (lf 3293461))) (node (node (lf 15369281699) (lf 1135033558861054054) (lf 15369281699) (lf 15369281699)) (node (lf 11953832472922519257092) (lf 1135024762163740726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909421) (lf 140754334220348) (lf 909421) (lf 909421)) (node (lf 3162439) (lf 7010609516003201613862) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p38862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22343c1525590be20f243bc89510ee1ab2707c3dd1c1d494e4168779911e1de2928c0690166493e9208758a49b0434096524b8e0245228b2c159026d1d968b287648fa3221c3e84879910e21e4356482f90fe20ba924c797248f22343b65245905e21fc3cd52438db614d48bd85caa483223c3b2523f8eca223c3c2523d80921e14096523b8aee1d76034875d106148de91b875aa47320bc91bc87f103548d6381839aa467013c177483f82b6021a0bfc6d70a1e160441f884f0fbe22a41ac860d0e4d05f60bf802702f9446632e86d7223148c612d838506b148be17f922d8cce0baa2c3c3592442161a915c23503e148a61fa83ef0a49489e31e838b0e19489618d8319234146ce38086712365488e37d830d02d644342c092218fc21fd4420521f8e021b84334873aa43b1bf41db91d4904b221c412521b909e205290cc107010d485e3fa87e0a42b1f4c42fc87310bd45de30a91770fb945ce37e83b722e5484e17982c6913f227c3eb87218df21c843528354a4234494448520f85e20b9a904c6fd073e45ca89cc6fd074605ac90483570c2644e2906c50f0afd482e37e816b0b0548261d190eca2fb168c8be52078daa195438f520581fe037a901c4190b95465e4269196a40318fc058911ca3ff13fc27151fd88b6021a3c7c88d0f1d47ee3ae8068a3f3118404351f78a1e14da8fac70307921cf23aac7550f6947ce322868ca3e345d438f486d90da18528f7c6630e7147b633382e6a3d71b8c39c51e988324332449c6f70dae1c8a3a7c74f112545d637d889f11461d543a78891107245d4302870ca31b1bec234863b2319479e1368630a3cb213444d91ab232d478e23891e181b613928efc40f0961477628a8560a3b7228441b51978df6160c2c0860b232d1c9637c8724a3b3196c39251d78cc61cf2890c893112a1fb2407d121101d475636c8722909b1bdc44f88a30eaa1d3c448883923a91d463a8884ca3ab160c2c086050d3a1c1a8e9c115027d47463218630831f063c75651cf875e43e28e6c5170a3200ca8e5c70307961cfa2b2c7030796198c39f455f8aca1acc2af51c98cba1be436c83bf0e41471e33284e0a38b199431851c38cca13a28e0c47908ee00ca8dfc6f90e0e46f63e191bb8df21b5432a87208b9f168c2e751b98b5619ac21686e50bc546de238918ea36b1d0439d51b387921cea8d8c247048217028d7c5ab0b5e088a433c75510ce1852434c615058a21a444a87be8f77203442787baa35b191c8ac82af05fe088a8d5c751107d46a631d91a78df24694383910f91221d5441b889f221d4696235865b0df21a6434e871f223e15fa8d1c8951071468623a84730065447e88f8838a33f00bc0bd519d8d860fde05483f7023a00ca8cdc3970ca20aba8ccc85d1149465e351871ea32b16b42d78032a3271b5c38f480b90e6202a8c8c17502ee00ca8c7c65322a94636451874f1072227c3aa88910e0e1a742bf518b8df21c828c4c5a90c9217028c3cf6703223aba8c2c0db04da0f1c175518384da0baa3e1d16f113d1d4e3a987c2a2db1be412b916ca3030f7c19c485d910e21728bfc25d058943ce8798614a2fb10642e7517b90be21cc413516d875e0bcc393916d058945e630a883d22ef21cc43651198df609741dd816722321c9a8bac6fb0afe1a743855173861a0d5238fc6f90e3d45c641b916f914222423e0c8730f8145b63e08873114d45ae110866d04491d76438875ca2d30fbc218516780a6090c1688220817700fc14f80baa2cb223c3cc405d80c2017404680b2a2c70c4c1b851618cce030c05d8645013e09bc318515f8d6a1b042ae453d8a7a1514361515d8b561764318515b8b5216b420851598486090415744d589aa0fcc2175157889e114425851558e06099c31851538cd611c43185151807e0aa425480bea29b014c8a6514f80a60914043514d844a00c4219454f8aaa153c361514b80aa115404351498e060f4a8a3c5ab0e021b843615145854a45028a1c653055d05e61b18178a28300fc05d47a3911e1e8a89fc24100a6077c112513d85a2014c12182268fff22343ff470f8eaa2244387513b8dee1f5c3ef87550ea2224441f85810b061a74302870ea2731aac2c2513784ce0ad415783770136040c05e51358dfe192438c513388be021a898d12d0e1e44be44887550fae21d41aa86110d5944b630086070d5a0d54895c879110e1f6a894d0ff0c26123a893c67309d1449645087d6a247442c2cf51219142211288fc74f1145447627684650919446e2138032a1ff18fc87f5119a2060d6288bc313065544560e182d5038116fe2d485bea2271e1c43f8770a22307b41788284a21f1be432d846b0e3e1a8c2bf47f38ea61fca886c16b06b9442e8748844a2130814883c5a9081e170a882c6f92209440637c9100a20b1c8c39286990bfe1c22880d1010eaa224438586990d3e1c8c1ab910391461f6644a87d8a2031be43eb889f06ae1a9439150ff81620a2287ec4ed0b3d43ee37c883710721d543a7889111461c1c2ff871ea1f31be439188a30e9e20e4234863f21ee1a9c2bf50f78df2197412b872121eb185445190f3912a21a2878c6c50c761c22877c319044943b637d816b06b143ae179865d075e0f9c39087eb21d3228444f50e78ea222a2872c3f3086d438e23284190979438612e825b164d) (ReplayFast.packedGroup 6 0x167a962c50f24e311a42bf526b89da4342932c1a31dc14966235857ea49b045409b524388d2160a918c56d0dd948ae3378738902320444128534a44f03fc071522384ae2192906c3ef0865480e2f386eca3ab0f5486051b5836a05ea2c3c6fd0b0d44de3819136a35b1bdc898516f809e4b128b6c5a3248545861da922282ff1bf40bf512d80a646b2886c03f22c1180e301912ca1d71be487550e38db6480a450c65d22d9225637e910c911f195c8714815892a2052446c70324e1221e0c9927e910b0124926487f8b46499243ec70124d521ee029925890eb1be48b748738dfa48c2438c6fb241921be01d922a90db1bdc91348598e0246d2429c6f923a90d6637e83588b6b16842da45cb8b46172a0fbc03b03ed07ce01d81f283eb00ec0fa41f1807607c21ffc03d07fd100601e8400816700dc05940b5806e02d2097c049025d04b6024812c8257012409541238072048a064c0470191033602380cc8197011c06540cf808e033a10cc04b0431086e025821a842f012c10b412580720492201c03d080507e601d81f8824300e4090441d809a107220fc04d083d106e026841a8843013421047238df21c8a2e6c5a30b991ede44a87b6909f2254429476191421d82410c8a110b1207645088208f9b22843e6474b90e21d2a3fdc8710ff51ebe43887ae8f4b21c43d2476990e21da23e4c8710f911dce4388772900b21c440e480390e220123a4c87f0e911eb643f87ac8f0f21fc3c3477b90fe1dea3fac87f10051f563fa87d48f7b1fd43de4829909e20a2406c84f10192196439886c90ab221c44247fd910e21523f4c7e90ff920d63f48834903f1fa440f48078fd2201a421c84310c91f2e42187ca8f63210c3d847a790861e9a3a3c88f0e8d1fe644787f88f23223c3c84745911a1d123d4c88d0f511ab643e86ac90d721ec356476190ea1ab230ac86f0c291d7e435861480d31d8403447598ebe01a23abc75900d11d363ab8068802f1d3400b474b8e96005a3a4c749002d1d1e3a380168fc31f843fa88ab231520e61de816b06ae1aac37c83590c261a94306918b1146225441c8584a3b31be48ec43558dfa0d521aec6fd06b90d5e37e835686b71bf41ad47078dee1c1a386c6f70e1943c637b90f08b071bec2c1457f8df615fa2c0c6fb0b01161637d85848b6f16842db45b98b4216e2956c05525594abe02a92aea557013c95552918c8e4a428b2c05122c949be380926ea40b013c902526d8b5649b294cc4ff25314a4e3229292a45f098c91751d78e02475a8f7c70123dd47d633891f4a3d71c048f5516b80a645aa05dc103017546c62d491b0a2d301548b4519b84ce466a8c2c6732309474e02891d2a563196c8c951638e06458a26ac05509a945460829150a553026c8a2422180a60882111c0530445089602982248453014c114443380aa10ca21bc055086d10c602a8430885f0154217443580aa10d2872c05521c91cee380873a8e7b1c0439e47398e021ce239fc7010e7d089e0298226840f010410350ef80a643ba1bcc70306f1030601f80c0817b00fc05e41eb8b5e07aa1fcc5ad07f1038602780e081cb013c07245e38b56178a09cc051027104ee028813a827f014409f413d80a204f2071c04f01c5037602780dc81bf013c06f40bf807e02fa061c03f018504de02881368b8316a42e045e18b5617822efc5ab0bbd17762d585dc8823010c20843718e060dc21b9c70306e50dd6381837486ef1c0c1bb45c38b52170a38dc6ff0e351c6637f87188e2f1bfc38b5279809e4ac28d7c6f72551456e32392789cfb014c8d7427d8086456a13cc27d04f239f2963c6350d9246fa3a2c745002d4b1606e92c381464b060528630a57f148c82852bd886616b41fa86c2a5771b0c08f92b2a57318ac13982710d864ade28d851d00654ad6849859d21314ace315862901564652873d05f07ca40ba40ac4c70a151c9e37c865b09821c9c8738814a563040426492aaa55f1314956c3f308614aae05280dea5531bec37e8c4aa54f01542af52a588ca13b42605291860e4a42951c3e520f54a867df81871d154a7e28a8528a53b3aac0c88f62a53706140c88e7689cf199427352998cca11c42724f619ee2064475d4f5f9d923d8425d8f5ea52f0084011817aa52b4a540e481cf15794a5658a81d5143d4a4e33284ff0d254a4633285050d251c3e37b870ea1931064864528d8b46196436e928ca51f097444fc3bb113d4a3610a85cc913f19743ebc6f7113d1d563aa87d6a5171b2431a87098dee1c223dcc8730f714a261d58944a50f0974904470b8dee1c2a942c28f0c614a0e330868ea2df143c2c0489f8e1245bc44f481390e6204a940c3af074a258293fc185032239ca387c70f0fad49f644e87f307cd46f637b91bd0e1114fe29f86c2a4f7096c1be9208a4f300fc02082ff04c60ac2933c2f324cd49de3138692a4eb1f043ee512ba2561ab2939c22d1b55493e9278068a4e30b3c16a8378a4df198c39d4e69807e010c73485b31cbd49b633085dea0d33fa42d99068a4d716448f75269a24a1faa933c257058920de41b88a1108a167a42bc87310ad1db6023888d0eda032a932c6550b95498e380870305aa0f423adc87f0eb601a2930c81f03b61fa43cf525f89f648de91b8068a4bb21544438896a4b7055c043525985a2088a92bc82b0f07)) (q (ReplayFast.packedGroup 6 0x11c4135926309c909ae27f84710cca452427180550e66108c322942b0e861bfc3189427096a1c6c04e836104d55146088812a84d7149c8e6826b07a150a604880caa84f16243a15149837a1ccc211864508e219948a4442388e213fc33285ab0b521af4358842304a617f422a84e309c206f4a2b44238d621adc2d585af09fe1914238942b0cca1a442119429009e03fc16a81bd01b206dc270944328a2509aa2cc65d04ba1f5aa14c66509fe191434884230b56093c35884712852138a211c47128b2108c272873328ba516c3a1545f889238baa2ed4590846093c23884e50e6616bc2d494330e861afc1e983950655516e2c484b488471ac42d5847109ba03fc16a842301ba483404c84b2a8b311c427184e105aa1ccc1ea54578e66094ca2585630b3145268a481bd0e6618c416e83d4a8ab020c042834ca8a733142f38cbaa87f01f4a1f54518c8a13fc332872d289e50f4348544fa41a015412984550bfa4af418f85c2a89b1b3c36286ef1112220c42f874f0b9617fc384544b82ae0d32a24d4451706511e1c08b4ea88b0e2c1be8c5ca8874adc2b054418daa46ec8cc887ea86311c4a1884e50b520154a15834d00f6055ca20842728861ad43608560a887510c35786b30c62028c16e916f07a206c4138811f0065510e2b086b90c620b7495c83d0a883483421984b30b8600ac1029140a86316a423887330e861bfc3189441241a1b9c2e1831f286151062c7854f06d60f4aa1fc07b069950f612784710e021ccc39684e505aa50b4211920d09660a4404c863101ba50a6a14943b81060d32906c44f2419108e127805508e250ac211808702ae4772a1cc6d523764bf4a1bc85511490b3631882cd07a24554184543583ba07c2a19c29b040d50c637f942f80aa4af2a16c2d501fe0c225b1c6350c7a2d8aa15c043007e12caa13c24f00aa11c41e883d50e06509ca148631231e0dac1b0836f06124af403993bea85316b435e84330b1e13940db8560a84f093c03f844f061212cc1c98313284b0a6c195542386264d7e1bb935f06e550861c7941f8c7a1c32a0ec7c30e19506e3e1870aa8330484a0bc7790f0950563358630a827026c0bd5411814205eaa07c0fd018550361ca83130e32187c1bb540b8f6e1fb2a04c23923f5501e1e4826d23661ad41bc54058d8a1c2aa01c37306ea1ad4313873aa8031da43be53ff84da0de29fcd1fb27f14ff63668722a7f7057c1bb53f9906215d29fbc651072e1c629fac63b0e194fce08a8138a7e31a8c305857ea7df22a444d87250e4617fc34c8706a7db0e5438c53eb8d9a4f0a9f1c8412356485c45493e2a7d3057c12a8376a7cf19ac9f2c6e5085a17729f1c3bd0e4a1c8c30686a506b94f8632e8724a7bf1b3c43c53dd8c0e1c229edc26305654f6613182eaa7af098c31853d582d60d6a9e9c67107921cfa9e8c20506554f3e2a784e2a79b0d1c37853cb86ce1b0a9e4c46924154f1e88f8582a78b470431853c38e0e1f0c39153c1870e059c9c853bfa5720dda9dec5ab0dca1b0a9a4c66b26914eee307857e82ff059c0bf52ed8c764bb29dcd0fb232d4ede1898376a76b08142e053b3842a0b129d8d19925194ebe37285dea75b1b7410a928d242b485419c53ab86260dca9d4c84d0e45488e32f9222a74f09cc1ba53a5876a0c340b5835d0c26482a9d1c8550de14e8609f91d3022e0dca9cfc76111214e761f78528a73748842c153998d8a4b829cbc62f05654e5609486df23ed4e4e1868356a72344ec1ab538f82b204f29c6c4710b2d4e2e1228226a71308547ff538780fe10429c2c2f3209d4676398872d233a45529c1c6130b094e0617983e6a6ff14542ae537d8a2a149a9bdc38d0e194de61898326a6ef0d8c0be53759f5206847885373854e18c29b8c7790ead4dbe102864d0b854db61ca871aa6d70df49b4c25b06b14d9e3398630a6cb21543ed536384ce0dc29b0c3130d854d7e13683d4a6bb112c11f9237a46e13e29add1ab11521c8a9a2c6cd26894d663a78706a6af18d43648706a6ab028c072535384ce458a9a8c271269f09cc8e6534d813a450299fc6cd267d4d2e0fe82aea69310b427053478dc219a439c53458d8a4d029a1c63d07161c229a0d0fb0afe181430587070f861c7a99fc3b10e454cf61b5827104e647348a3533b8e0e4ce62ff871ea66f43a42bf860b0e3d4cd642b85b4a667104c29a53318ad21bb2997c7c30e114cb633685dca6570fbc2175329a5c213b4964d2c911354c9e0cd8536a64b1c24991d21106ad4c8633486e108a611842ee531f8a2a149298ec19b1f414c6e1238220a633226c38353179152481a98ad1a30afd4c4e1ff87e900d14c4636385b4a61f45bc271482190422202986c26d05dd4c2e1a0832490d746ac435530981420372983c74f11054c16125834ca6070454980c157026d4bfe0ad857ca5fb1b1c2f386eea5f7215441d52f98eb21ec410b52f785d60bb41358224a5eb14d4979c82510754bc61368370a5df028407252a3a546414a976d1710e114bae31e8708a5d31e0c3a651df8c96477a973c0a101bd4b9633891eaa5c719c439e52e18c761c1a96fc64b081e16fa96ed1710e15223e276888ea5b71b1496cc63b258a4b5e8b88706a5ab48441ac52d38202038a968c81310794b3e33791eaa59b193c2c48716a597150c2be52c98ea2) (q (ReplayFast.packedGroup 6 0xc1c39188a71146468c2068a45258a291a206c80b0bca1be446388c5118623245238469298a160c35393e5149a179c2f58655149621942df809507f6103424780870166050492747c78d9a1f1c30587230bca292446388c3114e228c454880b23461d44243848d07f6111c2df8a4b0bda291c2c1859f011a49423e3c5e50d9a1be452488c7118620243e383fb088e16fc52585a10bda291c38f8469114e22a4432848d0ea2023c2cf92518ae2076492847c79012535a079c23d01e602cc3e382fc90131b3440490e92992462a3e3d2410f8d208637688210b95538e18b832aa9c3462c3068354a97b229442a94bd0ddd537e2f986610d19537633191eaa9b7219c3da54d9a86e462aa6ac45b082144d689a94d4a9a34964a67d1ab11361c3298bd1710b0144d689a864914961b1c5275135a26a293a8b6c41922d944d698b8a53226a531e3a08716a4d30d1c1cf927b24d20f9a89ac69d0b1229045239135072a0e6451f8a2324e2210490b927b147944d63638a4b262e294c3a09134a62f1a74a6894cf14a2293c3638a4b0c92531c52385c124e217cc8d593171499535e2438469148d5356a678a50a9a3534452054d384b6288aa68d4cf14a2193c52786c7298e441c52554cf8d8a293aa66c5e525bd531e34c869d0d8a1b1c5288a4b0c92081451194c7147e0e5438d8589148e290423494cb8afe46ac454872329930eac51e54c784b60e9452386c514a21b1c52586490d3e1a6434e87231146468c3ec835506f61c6ca62c57f0b1211a452054c38fbe53068d5857ea97f15b437894bd868e28f29a7c6c1292a4d3c1bb51098ca64422a5dc40507f152e645388a510ae52de42a85b70dde4c2e0f6930aa96b1ad419254b3881e14aaa58c2050c9a0abaa57c5150af9213e4278882a95b0adc15981fd04d200caa55c3870e1952a61c0870ca94f19349da54a590c21f5419f54a38582085aa50c13b0233046408b86c2a93f026407e9141017a48dc06e949d88e219cca36549b821a048aa4cc6170c4a12caa4bc4af093a18c2930c0f924c213daa4ac31904e20dda012c2530049524e2e48218a92303e43cd881b03b613dc0cc84b9246d1ece2e482190842201c3d9548f8f061ea4095821703320ae406e548d806e03d43a6548b8ba61524219548981e200dc024810d0eae521e3bc9482a90b187c31784b4a3f300b40148180804b009400e815b23f1520e0c88120a903043c0c28120a8ff19042fe547d900e1e32a3dc6690e7d1d663ac87cb8f960bf2a3cc3af07420e9c5ef50d98b3a4362a27d44f0f4151de04280810af951d60958011042d51ce22a8434a8e31acc293546f8ce20f3439e546d8ca64f5aa35c7e90f0151a60ad834c8edb02443b65467822a4592a32c4410eb5518e328871a8953125c2548630a8c308dc01d8049028e47eaa2ec14f021a14cc097545b899e0382a2bc11b01360d9c0c0544f8f520862a23c11b0d8551160868120a87b152c2be543184820882a15c121001602caa13c54b0275505e2658557085d505604d80bca817029c0bd477f8f4e1dfa9c2c08b019602d499ed2410edd4cd6090941702594af604580cca4c701ec2be5237813203f406f4721a1d2449439051fd8fda1fac3ec90e90e411aa635086a923bb462c8d7d10306a9452604e81050179446e95b94430aba04d488d4cc9a38250525bec24b040d25c60d08145285204443b887870259086e0ee81f5043616c42e285fc859b010c8fe426b8cca13fc238826b09ca0b34381870108470f4406d83d2859b199427f847104d6139432284230c620b7427082cd0d22094c22a89710bfa2df48a48cc9289d452639683d09993199427f864504d60b343488253289647725bec05508e250ac1b594310e5a4ae495e49718cca13fc238826b09ca1914211863109c20b3434882530bca0154a1584b9085a174c2f9914901fa452c0a0897116f9327e32e8bb496fb028c07e8b7c978f5114a234bc58da215b429a4b7da28209945bdd1cd0a5125c605182dd01fa03740568645285611f41fd84ab12e21d0c38d829722812d8e36386cd0dde2224440885721d216d45a5c5ff231525c616e80a304aa0e741a087410796149c28686c1239a0784132832b06f625c45a58b8319922f2c31c938496972d8c5a586c7193e2f1c65c8b7d05e615b48254b4b8dde222c5a587f3178e4e045be4b638da61b445ff4b4b9112220c42b87d90b6a18e45a8920916792cde3b0888092e346bc4b88b630d8a1bd444187d90e9e4a2c9a18b3724122d2a5b1d33516c62dec31e933d05e62e3c91b8bc492e3498c99a8b6312e2304465b86df061a48242d086c922552d8e5d88b6716c64e16179933c92e315ac4b88b7b96f62cec91bc6c9235b1b7c4bac30d235925c631e933d05e60bec17c897512e248dc867533d850e502c1f3533597424e145a752638d8a498c99e86d10ada1bbc62788890c6a4cd299ecb6318821c2492ed25d0b69498e36292630ada2d8c38488971122215489286ef0d4b1a941aa52638d8a498c36886ef11061f643a7835525160c3460652638d8a2d845fc8c9326861b4c18685a1273d452616e80a3285612cc25a85890a421d0c361933d063e0c7418a82b704e90b3633284ff08e209ac27284e108461914343824f01fe50b48a4863104ca0b348b3872d0bbe50f28a4c66509fe) (ReplayFast.packedGroup 6 0x16bc13b869105360c1c8968d911b5608b402581dd03e206246ba8589282907c601d8e2f01f20d042d485ab286e54fc71f950f1c4e07c421e87a303ae1d5aa1bcabb15722adc55f83d728712d8ea1b91ba84fb19441cc862b0d7a0ad4125827d12030d340ad852884fb19441cc862b0e361c64159868b0e820d042c483fb04fa10e422c8900958355143ab4901aa762d8caa495370072052c092877d0ef217a447dc0f101f233aa2f4c5a90b5617a456188fb158217ac8fd45e992022b2448485e923f524062f385ed12021d5aaa4d52915752d8e2d48df72a7e2aec55b8abf07ae2d8aaa3c779285555163bc8124aa7754ec67181911a5154ee0c9953aaa87008403580bcaa83093c1a6553f9c5e167471a553d813203828acd159044954ee0ca8cd29b2b36546e1822f1b55365611e82331b2954e66e183e31bed543e229950e9c6738b42ce8e32aa6f34c42ce8d2eaa6b06146b25533830a35a2a98cd2d0a66346aa95c0f1011a54aaa97c8650fba0d6a277c4ef0ab5495e09692570ae554b60c380f1011a066ca95c0b30ecb1d940ed551188ae5442a94c5a90b562ae42f38ab6aa4f0514096552587a206faa91c04d00923532a90c6b10d7a16ac2d685630ac2132c218551f88c217f2a8ec0d309c9546e2d585af0449546612682b0aa2f134491b55158a1e1602a89c3070d255446966827caa1f16ac2d68543086538de3ec83549193231446480869c6338dc2ce8e30aa1b127ca85c4570821542618282530d1d100e03487e90805541e45187d906ad541667781911a653c361d28f0caa0737741f28dc2aa0335fc2d98dd2a84f0414285514d829608cca444dc79bbe0f946e34f1d85fe0f42789ce251c6614cc6aa4f0d87562f5a77dc2ff0d1d119e31b83fd08ce123a776c163188d34660e48b128ebb11ac2c145db8e8247ba2ecc39f1821001e02480071dc1156e3ae857280b7185c30f82ea80b30564a1340079a2e34640268f0d000e54042a9400780963bb40268f0d000e156c0ab8159229a3bec78985d70dd63c72003c00700b2156c02d8ecf105a1de4091455b8bb6012c776804d1e1a346468b855a80b7016402d81591e2617642bb45db809a3c34229844f010614a428a85190275156e09d802f0232176c21945538aa6156c361550180963bb4a8081e72a06512c77d550387ca0f6c77b91671e15540612182451dee0f9477d54178f321de4090514d810602048a64f0f848a08922ecc04b1dda01347868d191a2e16747878f1b08a2132ca0b855709aa10d401780310bae176409d808100f6088428586450d1e0b2c33d54f9820645025e2c50f178952f618c827106e152e62f1931b0bb94e8e2e1824d0b7d4d2632584070b851f1e0818107096519ee341867b0c61103652787c714a629242068a450dae44d42b68a231479290e287858494470eac4298347274622923e3c40d148a290c89a8663149228f436f94f323960f2c35a86b30d62475c52787410ada0d1c52886f10f8e220c511874f04ce0dc41bd870a89e711c427f9348881b293c18994f914a6103452891350e061b34a80874f09e652e42f294bd0e0653e452983132a021d3c366840d14a244d499d54b9aa021d3c9cc8a410d9a44d4a7f92df149a292ca5c9206aa03228c90394ff149953e652186630dc6472ca79440d9486103452993fb8e825372206ca4f0c860e5438c840d1446190c1ca83130df21c0ca7f88c7149a290452385a30caa481c234863f114e228c43291a304aa4fec2c14a4394865404a628a50a7d306d42cd4a43a9f2294c37c8a43148a1c0c18994ff149a168c32a9207114e228c8d1950114a2190c1ca8a4f081a231c5118a41148e18fc234858327d22192a80d4f914a61c0c5218a45062653fc526920711461d3c89a84f32686288c133916306ee06d41ea54b98c6a179ca5c54ff8b561b94a5f54fd8a5212ac29354fb8ee61e52a7cca43148a1644a79d4f31411531632193eca97f14543614a43a26a53cc50494bf14a60f2c2c98a49148e290ca7d8a510e825314a7c8a3d149e20741a3856d11021bc2a7dc50f226a496441d91ab10aa226c3858a4f0da215b41f086f0a9f3143c90f8a4f149a10645e252eda5da4b12a65d32f0e3d52fe36b94cb0e3e229442a8a490dae44d4a5f8a4ea99753cc50491350bfe182ca6594f914a6291c5248a4f0a1e1b5c2bf883b2356215445494f50e4553e689a85930e82291c5218a5129ef143ca7854cba9e62824a658a530796164c90f8a430cae2932a65ca47298a143c30594caa9eb15b434bc3db0de11a5634b86170d294d0628786d72681438e2d190e2a9e7073c52454f18e0e45c492c54ef8cde164c8e554ed8da215b4a75c70729d34c1c37654e7a06a0f5c81654e58b961bb420985690ab9535e21693e724a2159c2f19165048e00b411054c58dbe28f29f2c15702794ed698386f0a4a310b4372855ca2a7119425e48c78b121c6a461c09b06e920262d591528b6b0fec2da47c7a26a1f1c52983ab2686224487488528f8f0e2c31e91350e021b0c36586e3148a293c1a38709112e2154378856d149113d6124830889e744d41c993431445103638d874114a61b34a648723081a44d4a5e440d94a61794279840d0c6e4ed452544f38b122902206c5e529921b3413b8a490f8e13ac27a84ed09e6290c3328691060a)))) (q (q (ReplayFast.packedGroup 6 0x4efaacdc6f92c85521e0a59486a82f052ca0b5253829e494aab4c43b2b355566026956894471b345115557aaae556295cc70325711f8636c87e0a227069c889557586fa55d2af2c6cd2bc9575e08895d6aa57061ca955489828a5222354c6090d512f1e3828bc6ac8f0c34b2356458cd259120aac44d02a90a2e0a6828aabb303bcaec558f81de563aac4c4472b11088e1238222aae30524ab8552d828a54b2a84c6472a11520e0a59482a70b03a49c254938466524a97ec6cf25f958a60ac9628ab9b0934ae6562188aa5882af5c3952bd502ae23a80aa928303f44a0559388b6564aae4c2472b9155de3719576a86b08b4a1a543b830e50ea871c65721c5522e230948aa9bf1904a6f52bd81d24af2a19c249286522160a1888490fb1b8c43e487b848621ea42cc66310b128fe2068a3eab0b0264ac24007808e001aa9ec0fd2a7951ee370947aac93193c463532b889e4caa957c451255d45a622791688fc30edc3f09172ac8f096c1db8354ac8b1b84a5c56438b4643d48dd4ef983423be2b05c3172c1559061a386eeaadf053cab7563f85fe4f6ab1ed217113a1c2ab1dd12506a958e61cc8718ac6f18142c156358a1e161ab19c5832c63447c8c5562f8bfe181c8ee562d894e1a4a41fc24f107d58ae33685e0ac53153409d5627820a030ab12c451099610d2ae6c45b2b99588e2df8206aacf021403f866706114b0607f80e12ace4b02b10c5d708614b9e08084d103664b9ab0fc61d09c9587633984e2ac37191c348415582aa1bac2bb56198206579ab0bc6270c5e13a2b0ac105094e5052b09c19d1ca9584630b8627055d583e08080e0a267094489940a78152029c318560d815211eab05c315006558262a18596ac0f00c4103543183be50c2b02c4d12c07040428556018cca11c4affc6450c6157f631d8469090d57ee371926ea6c31c0c9b055f98ce20f3439d526986fa49a2afbc315062e4702afac64508e24a64af9c2cf2be303fc8b755ef88ca121a931c4510861444eac6811122250bb603f926285cb0bb431382e4abdb2c142c88c7aabd7458caf4c61f0e35579e04d9140abcb1b14a6540ab817209a40554d91821a3642a22c1432889578e32085c08f67037c06e84b905721ecaa23c11d288d578604595e0a20f192c88355e181d202d2aefc2950c61577625480bcabb714bc2be47658eca02d2aecc0912b1d575e0c3808d006e03e40a2819b00921d343ab87830f1e4904095812d02e605c4a1d80b50a1e49ec9109270aa2f06e4a8b55d588a2133c21752538242494c2ba55d3900e01a23ced1fb0f3a076a13ec10504f90ade268810101bd0ab6156861f056d50f60ac943c96f7009c011801b005a2deaae8d47d083d444e889812aab9f066c09642238ba2199c11155cd8b7a17f2ae5c6410b7d57262eb8224ab8f115421955c582b6570e230857cab8312ac05e55bf82ae08ac1a655bd8946142aaddc08d016956e6371858d2af9506621e841a9b23050ca0c8d90ab6f022c07480caab6b190434755b388a610baad8c1b3293d56be08a813aab5b026407e80bc928348dc1e3953c927f250449f8086ab5719bc39e55a988ba15f2a32c04d28c9569e00d8023010d569600c8021010d568e18f86c2a7e706bc9f95547a482551aad0c07b00fe52baacfc04902865542acec3f10821566e02683eb2625566612985fca903052ca405597823a0602acac09d013e18c29f9c54727e5564e2de8410ab230b04064558f8976032aac6c1a72851554601c9550ab1700e40a784492aa156261f585c90839561e0d89308aa27191ca8953f382b24fcaac2c0fd2281560e28a8566ab0313242698630aaff10ec1f5841b07fe1fe4400557d8cde1cfaabdc3cd044155e63628708aaef16349e95575874a096c39052cf8b1a4b3a26bc39928c50b5e26b84df0c610b3e16782d70c6155ce0d793f2aae314cc096428b821e0482141c2830c0e0a2a922c1db248a15caa04c03b029201242269408aadf04849298572aadb1364955556b845a07740fa5569900647ec002841aaacf028c16780e0a82f505c0ed5565889e13749955133820e44caab1c03d088a47ea72ac0910191221e4438e550312396a6b0cd61032a062466b5561855e0ad408180bcaabf14cc6ab555d814246524b8c0eb12e1556e6b5859d1ad15566aac81cf160155661cf81cf15e5555e1d283ab039e2b9aaaac0eb1a1949ce87487229b2304340954d239a46386c2218e2e9ab7356c9398d90aaa7054c0a58d30aaa347ecaa7c77d0241553607e809901b935866b0818719c5552e020803f056907c60f883992a731afc193543b81e250de04680b29b9f50dc6e783e31b5950de1f083e51b6150962c4841083e307c4896c5ab0b5217a6129943b0bf909f625380bc83e309f432883990e321c6c31086bf03e217a4a1286909ab708e41198d7a9a5300f401d8d869a47112c2238e128bd31a2c2538105282a17a4682cd050326062468e4d059a5206146b045e9820a02f404c94152a92075c0ec81cf0bd234a46d88d611a0a00e411e810f008e04843bb877d248e44b48fd45e9820a50541f18d231ab6052c01c9549020a02f404c810f02421ddc3be8779248e07641f181cf0bd233fc896d429087212e4a1341f18ca20e6438c81f10d1654e20f8c3991bee09f432887190c561c6c3a086210b56) (q (ReplayFast.packedGroup 6 0xe94880566f84c659babdbc38115795ed684c90a30dd6417abd9d6272d361a4abd8c6e30d85531e32194c6aee3196cbb15767aece5dc462b57afa0364182bd6c3210d855eae331873ea55b159c22992aca767095c17993b2af5343a43da57a780820caabd2c63d2ca95d268909748af470bcc93457a1824e1582bcfc42d0dca19aca5c579d87560ebc5c6579b875e5ddabccc6552b353bbe7c581a11ddd5e4e2f38ca6af135e24bc957978dca4efa434c5a30cb2085443457958c861c6abc9cb77071a28c2bc8c6632e995e3e06d82e4adeb5bd4192578d871a0dfc62a578ba0ce1c4c831578987160e2455e578783922c2abc2c3632f073f7c0c28f74af0321e48d193baaeff199427f86908d5b1be4356577dac5e5952939d27311015dee9ad8874aef3036c94c57778cba462aa29d45319815c2e27f970b2d815dd61c482572cd95dce1c6870aaee35d9c1d88afaaedf1c4c7a1576da23e4962a70c7db29c11ab635486ad10f2485ca70c8a529c11aa630886a8aed70ebc5ce5769838e070c05080e0aecf0e941d18b16a83719741d7838d2836462abb2c66723cd5d8e31e838b265d594e3339652aec30e845e1575f84860c22433c5a308d6219aafad5f525255afe05396beaebb3dd40c88ebeaeb717949368cbeaeb317949365757ac02165abaac3690c615a1627f9684aea70724539575184ba58f4904574f8be61a42ba6c6e30b22472ab60c64509fe5b028f1c6630b2613fc8f1574babda2c142c68b06abdb06642c995ecae930e2c9c0574789fe5d1623884b2ae874c1c9e65049a16a0f748245741837e1ccc0e0573f880e4dbab9ec3cd2e77164cabe5721872a5c829b2d3652dc15b4e05396d2ae735a64a5c535387964d4ab9bc34717ad5cd61cb9362a6cb4d949e647bdad761ef44205733ae362d7ab98c3c925e12cde37e830d0da62cdc9e6572f8cd217729ebc65103e24f5ab96c4eb09cd5c6e37186712e355cae32485c2ae53164439f57278b2651eab92c8890dd95c6e2c8971aae47010c02085c2ae430f24b3b571f8dc61572b8ec6712e370f3439f53cd8da64f32b8cc06b00652d360c28b4cae2f0d1c53456d18c7a4d0c17982572da22262b8ac5a30cae11ac43253df8b464f7ab89c6410d22444688885c092eb0e041cf8974a7030e9c9c057118cce0f52b87c5f3294d5c3614d832c9f830f947e0570bab0a138ab84c055256e154c08f570784ae0bccb5d5705ab2a0302b81c3472c820f9c2f282f10d2144c61c086f7073e0c3436f9130ae03059c2c247638e8a1d8ab7fc16b02c22ad280ec31306f1302eb75901c9773302c1d38bb8adfb112c3ad437584da0f1c1ba56fb86265a1ab7cd21126851f2617e87c90f115bde32f8864adeb07b414256f380a601542f147af8c5e0ac210bc2170f5e1e224bac6d312e94e261d39388ade3225c38556ef81ee1d62b76c46909195bae1ed9032a6b3049c19e5249a6b2220a5cfd24903b51d9604680f1030e1d925a6c10f282d2d0e5a28b4d27ce2d0a5cbcb9717324f9c5cf56cd8b465b32895c6fd061a49ec36f912aadd3059cb73c3a104ba0d62b72d1a109615b8e93d93652c815b861cf9392adbf1d2c3c456dd8cc2586ab6dc0b11d415b66a1f80bc90cf195c43356d78b0a184c1ac56d581360602b69d44703015b463dc82868c1f183c43c4b0d82ce2c32b67c3cd28f55b3636d8878a41f082490783e6ad971794a535665862a5992b64c6690dc2177aa48c75b29215b1e1bf8ab2accb0994b3256c58412177ab61c37f06fa28e2b60c47109695afea238182ad7b1b9493656bb816218fc14356b9810201ec18456b7849e5ad6a1f8308ad673d640c88ea0ad6318fc43256af849e0c22b56c1fd05695aae1f18f009f330fc423d4f019f3206847804ef99df23e4ab54c26706260e4c1bb56a787264d4ab52c46b0b0912b624d84ad0c614ffe1e493fead4711a42c256a1ab2a02f2b4fd05707c6405a3e6c7cd11015a76ab0809b05695a6e08180c2abd357a41bb519f8056467a7e2c3c72ced3ef67a181851f79309e7a68fc503163a525e7cbcf074e309ab4cc055085600cab4bc1052bcd431620c90c4a61f189c315862f261d406e1ed83dd20355a56028804f038d5a4e173920505dd457e8af91650acd5a4618c964d06f15a3e3028584ad1b0d34194568b81b60712b44c85f0b9d478633991e0ad0f09b41e38378ad0b11c432292992b0a12d298ad1930a1e4c54451568381360302054c0a902f55a063238692acff097418682152cfb0ce416287c10fa54d2e132934aacf7055c09c56798bca0d04377567784da458ab3ac0d309cd59ce9f28326acdf199c17f86470d1e0abc2f281ed2cdd59c636c90e9224a462c3069208acdf18d436485b6acdb18e4b35c2f3030e0a1ab20c6d32c8159a6020807700ea0d34196566780660154b2243f580620fd4b22566583fa07aab31c163232d5986323965f84ce0abab2ed64d2929596e3218718aa5f1bf4a9756598702097494592112411485610a92152caf179c946565587021c244489125074a1b64904860d265d58ee448860d2c75594e13186470c6159460b587250e46183430586a30b0d593e22a842eac9b00a4016817aac9700a413295609187030404e88c2ac871ef444e532fa65e462a10dc22d043533262d58cc8a237163c88d53bf8e06) (ReplayFast.packedGroup 6 0x1b1c2f785b90c1249c454346098ca21c6438d8205294e4dbcc0b8687287e52c415682692b8117be45187d923460dfc8b997fd0c260754b8045b9955a529c2f285f30d0e2abcbc0928d148d0d7645287d1076e0c3436983470672082413b82fd16ba592445187d910aa1bf4b208cb10bca273c393835d156e168497e88791572143cb5e8a9e86bb0edc45187d90e4e0c3436988a50fa20d1c19d8855279a0524b20844d067208cc2f282093042468c45388570dfa4e942b6860906ba1444289816f025a1e2c3c287890f4e210ca1a85ef25fa16e454496bd150116e631b85b903b2558a2f7c23311ee60742f749cf861a1b4c1db88a50fa20d1c19d8855279a0524b20844d067208cc104982111561fccba789cf15560dfc8ee96ef07cd5d3eb2085e5279a0d1c4a9856d06fe2a7455696bd25fa2abab3cc6650dfe1b94a7f93e7085a178c18a95f70bee5fdc1104cb1a94e59e4c0b4b5d99620e045ae56c78bca5af2658c8a30fb249ec65896c3300a28e2658c8a50fa20edc18686d3068e0ce410488a30fb232c4b638727158a1b1cba7472786fe1c9aba7c8552c8217941a386d3061a1bf456285a125fa21e4ba7850f154d5b1e65888a5068e228c8d1885505fa529cbfe85e506fe590434e910924e22a32658d82d0d8e32c41a382fd2d8e5ff645587f311461f641db91732ffa0f9ac16c8a510aa59042f294a7114a21549e69641089a17943e883b7061a1b4c1a3833904120cec45187d924f61bf4c1685a125fa21e4089982f0a622a9c64c837f12a560be297974f03920dfc4a99256b05b2b140ea8cb8b0570fbc2084efb8c8e199c77d58298cca138ab45c58f2d15609e34e9270b04b104c2fa574fad7a2b2a8a9c4ed22a55b7e330974e842704b410996de8b7f19842f985bf093e1a422dac691096217942da4b4b910622043a790e916954cc696f840f0bca4cc429253c58cca4f12c11d109156d495e0a49256b043012c024833eb03f168431b981ab03b084c3a3581b8dfa197412e8864ac9707f4b255817840a0cb2bfbc6ff2fed5db61e881c4ac7311642955633aeda600a1aec35d0c1a184cb19562b87f614aaa70c6c70c6e16da881d3c730051f26328963885fb0bf41bd8b5d252a066417e981706f60edc18686d32206538442a88250fa22d748ee921d114622ac3ec87f327260d1c19d833907ce044411781d903aa2acc528962b0f92549ab15c2090ada2f1437984130b921794b158acab0330d1c83353d98ce64f62c09c1872239440e17e837b076e1b4c18691dd29c22d743e88bc1068e59c419c87eb04120f9c1789103190e19ccc0b8b7704c6604c94a5651889a1d6a881c37b076e196c8c588a30fb24e4c55e8167195520e641c91032ca1605e17e834f04ee0e6ac0ac34706756046131866705fe0b9abbec60b0b0953062b086e522d12d763698b5ca89f4dc40914b5d8d8a5df24a8d271145d1f160ee944f03e90bf64a8869d06f60edc18686d329c21f448ee981116ba0bf43328399068e0ce410496710fd6073c1f382f103aa44d450380db05d209548b987e10fbe182ca608a2e8e4f059c9c942fd96ba60441bd83b7061a1b4ca7087d123ba0e641a3967106760ce43f58049039e0f9c117814501ee075417e8a2b117a1f1432d8759248e1f84278826101921c9a5aed81106f60edc18686d329c21f448ee8b5d0cca0e645188b25068e59c419c81c90fd6082456c83e701b60bc41748255301a45cac09c0db05d12d76c08837b076e1b4c1cc8a3116ba196c8c588a30fb24e4c0b38b6a92a30decc08895112a71b4c1db830d0d5a538442a87d123ba0d1cb3893cd2c820cec19c87eb0ada08cc08983e7039e549c07b87c892a360441bd86d3076e0c3435694e110aa1f441cc895312a20d1cb3893cd2c820cec19c87eb089a08cc298814907ce03dc2ad581186f6603eb23980da42e22ac90e5701994a5c0455b580b82ce5a8ac04d6b10fb9601e21685668e4f0edc32d87e10c261c9ac02c3b72726591c0b38b6eb007196c8c5577d861a0edcbbe58018c3a189434757ffab5a0ba214ec28d053a18c22fac6610bc1177699585e0884b17d43728661084a1772bfec25505e252c2bfdc26706115fe6b17932eafef19cc9eb57f582ce2c2abf9c7c326ad5fc6186835cafdf045c09f57ed8c8e1a3abf5c70f06a95f0e33097c2afd3082419c56c58cd21b84b625411836650428bcc5a30cb245e2bf3c62b0c4e1c0cba686e3288e502a9d0c1af2741404685f8faf066e40429cfc5a1273e4d5abf2c42707f15f8e10a896cafc3014402781be802f201c00b57df84b61f82beec2150fb61f4419c40d180fa034497b53bb912e224443c91db27755f6e08c813eafb31f643a793dd06a95f5e172824725ed5f560ab813aaf871904be157d388be142abe8c41917dd5f3e89f82e6af03098ca584609a43a5e04452860910f14fb61ca91630c3e4fb2b58c6fd04b61194b5856cbad964a32be6c65d2f9721d488f9192af93029c0c057818df61c7c452978111455f1e0c28f6ea3bb0eec32e825d23b9478606d867323c218bc17557c5818a0bba307c60f0b095f0e2f9868eadef11acb7b57c181b6071abdfc62705655ef632382b096972d2c38357bb880e0fe2bdcc6470565227e1c2825b0c7a227a96ad2d50e15060e04d8182af6f5e34bdb8a72a203))) (q (ReplayFast.packedGroup 6 0xeac5b19640aee30eacbb85877a1d24722c3ac5e72881613e32d90f2a66f476c99b511fa23e613ac36c6cd070261b2c39c639244561c639183b10756282ac37c42709c161b6945889121d20e94391586b87062cf2c34c16514cd619e1d58852a7c30ebc9f05865870e2aeac30d861177d618e5c783b7174161868e48c108d4b1c94391860d0d49617e12e96f6b0bb073c62947b18bfa1a5210dc7b10f4e086ac2dc6472c221a4ac2cc2ff07a9615e1db8c10b0ab47245fe58538b2648aaba4d749268545c68b89772a9af19aca6b525f8886497ac28c6452ec960661d59818b09f196c38f5631ac6221d2c26c4e13097114c219414f8ade053a96bc63b0d461a6496b9270a7df46349f7872323561a8c9385849908e21148d190e924e21a8c3915319a8025112426c84d232e4ea439291ab0d3217fc98c58479e3606847d958458f864d0ac21c46926295cb62cf84132e5961063a79356b07f11ac32d9314b07b1b3438f4c518c861c5a53bca7703aa3142c1dc583223e214ac1cc583073a4d6ac1bc6910d2a190c3a142cb848607941658220b06b0ec453e54758f0e1eb4a3a583381160322c18c29f2c3160be02591faabe303fcaf8866501c5607622c8043009e03fc41f5463872e518ab72c3dd20cd053e0a7810f289d5b8e32287430d1d59e69839772a6cf11c427f84b0a6cb0c4c381826d1f8a0ddc053817aa6470304b41827306ed21ae37d92c50a1e21aa8cdc26703e20e5c32187032336558415a90ff8cf25652836c3d522c51e563a5879502e1294e32296870d7e4894bb249f184da20224f7c4ff0cca47ca4f6c26d26cd24662879258922b219c448460f82ce490a304c1670eb9122e425859e83a7103c29640038916000c0ea816515a64d9436281d2800705942f78abf0006331a245c60f0d8e182448a8165305a07543218347073e059418686d313da27bc4f889f316f232ec12d926924f60bec17c82f30fba1f6c40587b910be1f4442a833903a2245c63a863f016243fc0f6956b0f8a46242e187a30bca0fec3ab86f3087e112424585ca922f190c2c492cd25be441c20794b30d0a07fc28c96e48c1f182448a81d50c1224540b2982d0c1e32b248ac165068e2afc51d927b0fb61f7c42a91ab039e245455a869d12324b3448b49198da61b1c563869d12321c4c48b92df220e1794191906d0de52466b248917a4e22a3a48ac1d7068e0c34369839f24f61f6c3e8833904120cec42a926905f20bec0b28919122a1bf4b7193cd0bca11342b691fb15521e24b5e9527159a044c9ef460982ca245c3638a5303aa182465d4a53958e18261cc8608922f0594c0e89170c1e0754656460f83aa183a48bc165157e60743288347073e0c3437e86d309ae0e642c48609156a2a3c563891706720824bff96792646294ac0ec651068e0e7c0b2830d0dfa1b4c1bd837f2c922afc5478ab50c122b1c2d08637122e0ce410497ff14a60974b3c9215303a2b32b3cc5a1068e1b4c42a88792c824bf428785e5159a5af455449178c6e11a448b8919122a246c13b83470fa61f3c3ea880b2346222c96293cd2c824bf455485710ade17b45669679153644742c180f1249f493ca1d581d88d2245c48d883b258a2aa43af865f2cf22a6abffc66704c60bfcbff82b283a728ecb7c8ad280071b141a381c9073e0c3436997fd27ba1f3c3f6888330420cec19c83e72c82051411781d3089a6074001536584ee05942f78347073e0c34369891512322b4c36297fd27ba1f3c3f6888306760ce41f39641028a08bc07b85e5089a1d64a539659158d183e1a381c9073e0c3437e86d30e4e059c3ed87df26ca1f4442a91ab30420cec19c9641028a113411981d30006143c3074003a4ae000c2ad582d86fe0df451d581d8a6244c2888c6412f8617cc88853dd87024f72b7cd6f924f541d62348864a0db1ba42ce90750d0a41b2c0bd2370561601e2b693ccb00b143c89857fd8d8a4f3444193dd8fb21d3c9ee9208afbb4c1c9454839877a20e23e2c22d0f89219e37d8866aecb1c0cbb2570787125c1ab48c2712d215b0e1c096c2adbf1904b6f57818b524d82ba3c6452e8d4f5e37f93d6ae9f1d04b2d514ba296021c02784e6a33b1c0c8ce47b384661eca245c60b0915084e2f3821325f95cbe322868eae4717cc96f570182965542a97c5a30cae54bab77c30d2fba4a1a8bbc25d22ee4a1aab1c45d0a15534e12e94d2a9631b84b9753a5ab0a4834ba346119076210443c92170c220d6a99ac4ff09c14cce0f28228a6471f6c943521d8dc24cccb974cb1a34621c229cc04d009214e2324c6492e452d7603d850a939f036c893495389da57ba4a8c8470b3d23de0d08f04909f043499a47cd84ba0d52356c38126461c2a2f7c37f07022b4a2dcc6e5300d0d763e6833882cb059490e42fd889a495a109c84f29c1059645187d924f60d745ae91a305fa0edc0b2869d04261c9c0ea8b6a842759244a88a2882cb229442a93cd2c82113418686d3076e1f441a3833b11461f6493d821303920dfc9c986ad12a60594298925684270c3436983b7114a1f441a3833b10aa4f340a496410bca0ce410488a30fb249ec1ae8b5d3042468c17e88bd146259242b68a29145e28b49d2927108d2160cb5e85130a2205bc1098a3486bb2d7432888a32346229c42f82fd2c921c641a3835d0d3a) (q (ReplayFast.packedGroup 6 0xeac8dd52558bce51328afc6b522bd0a0614080b2a35b02f406186472b2946061f183dd210545f632f830d073e1b7c10a860110b621843ec87530faa4a1c8c0917ea25711c420297e4a2230e0c9b4510584125f127ddc46b10e2495430042c98df6534435396f685870b2430682c29d3752942e74cc58cb23eea661c3bb197b19743eb4cb78caa096c31f959a99530e54b3b4c9782be5f2a638c40907f1314e31e838f0e1130460c88e9a977f06747844b758a1e5a92589c5f30b812aee2288432868b0d1465448678d3e1c22300c6db22f9124636e96ee868b18041a28c531576059c2488cc32c9e46acc5097948c031244661839916ea0d146298601198a0e9455d816726d6485c455927488f311e406c84e88c03124466187410c022dd424887c9198518062488cc30c0211a463892cd09221d04661460190ce12446618741177e18045894755874240da300c34518a60df412d8c970b42168c3008c11196e32f493d875522212efe1a28c5306fa096c0b583a3177e0d1462986a70b0d2efe2488cc3192e2c4c5df94c6992f12446618741068a314c43e8c971822143c8954bbf8922330cb2791ab068a314c0b598a090cf593c8d5834518a61a7443391ad18e1219e2488cc30bb31d0496643538a1e1bf4b66835310cd1246a558b13220a2efc638834518a60e04963870b0922224464b91250bb14b1e1a28c530d9232dc8848b7510da224489292c6a9570d1462983812c9e46ac0b59139242e2274385870d0d3a5a3a387c70f06b52efe234964f23560d146298bbf24162c4a5dfd4ab177d12462878490a9570d14629964f23561a748d6d80b15752efe31d834518a60e043848891224a46b4355850f192e1644371971b2f562efc1ce87cca35b18ec1a28c5307021c2444891250922325c2ecd71b2dea2efa248c34518a617648d68c10891312443028488a31716ac2d485fca20b0d1462991050c0e17fc66283810fc23042882c34518a661948825173b0ee2242882ccc5068a314cc2b8cc5068a314c8c5860d182245cc90b889d115644128d7c6c92ca9462e66294ab112243a4c51918a8faf1f5cb90869f235d5c868c586990fad52ae55d83452956314ab7ad2871821593e3ef8abb19520d14629837f02ce5b8460852c7a4f6304293ac34518a60e94bbe5103a35622a44209217074a1a9280bc5e30bbe0fccb2745d9868a17646294fbb87664a1c10a927505893466126820693cb0c641388378868b4b1c1a28d192df50d165df89e5068a30441ca8fba9f87565405d4fbb998a1b6432e910316ea5c84661918b190b228c3a7886c868b27948818b75177e0bcc9638d192e420f2c189839506f22aec661862704e63eec7e18c11258e5d3464b834522062dd431e92c7195262ac1798257033221b444c88910f72476cb5d828712321d9464298af29dd3f0e80b8fc329f2061c7474fbb9a324b1c1e5831306f209cc55d910316ea2efc1799721287e5abc8a08fbb030e3a124f2cbbf258e34644f283cb27552796662865d18221b64c55910316ea0bcc12b972106262794661863d231643ac453834113cf1ee4b7a49e59a320c4c1b98cc50cba4b1c608910316ea0bcc12b972113ce2794c3088a70f820b1410a8cbd2f2e629ac55d10316ea0e2455d4d199a3232a2ba5cf9b03423c0a68cd8ab198a2aec68c98ab198a5d2c66198a98e825312ba5cabb315633140af910316ea62bcbd5886d1122476c2c098a90b06143c235974ab15f440c5ba863d0712533c3719515192d21a612b82f310d162ae0af97212efa228c8d198ab0eba3212c55d7212efa228c8d1815f0e06465c2c18cc308d26284638964906c60da47039600aefb214c6085193a1d2476c287977d23255c8660883ab198a62ac5df83a9162632a48818b7506265c849ff815f19865c6c64b850f10da22448ed89192d4632148f18c70b15b1d04a37517d8cae45f2c55c3a7182162a60b185830b0211ac2878c852b72325ac30c3c730c1629604d8032a2075a9c8818cc507964b1e58981c91575440e189870322064b1c6548c712d52057cc52846930725a9a9add35b0b05440e6548663198a198465e86d50cca3214b53839d2d52057c2359102a58f5a9c55d92c7198a34661e58d18a58f628c9638cc303e262a2963d6a7073a62a42d585a9197a4b1c65b58a9ad4e5aa4654839d02be099c3819601231e32142319102b14f325c65483950e060c4cc52850f314e46ac4548abb2f362efc7e28d18b14f0e54b24927118e1629636a86d7197a53fc64b58a38db23042c50c58308d2162463857f984b60df41aa563b8d561a8c34e8381074a58bcbfc963b0e1131860e180a1038d17be2f78a7d071a3182c4fc04106516276280951cad1b01dc02080752d19626e90887ccb133104c5e2533588e24cd28a1c2670726450ac4bc6cf0da6307ac4ad2930b2d624e0e78afea3e7198c8f957fd87025ff2c48c5e721c5623e1d186d3061a066cc0a588d8a1e05ac2c2588b8d561612c44c6d10832195c41052318da248c2c43c6612971172e32c85cab0e71684c39563f8c8e58fac42c1e104e9620e31a925d26ad539636794e4b1031d0c349562d8c4e191404e80bb2c5961fe14894f8b08361044415069868e41a2c3ed03f0b663f92bafc0ff05a65d7ac3dc5e5082652c2c3cc3c1170d20862f3882096c7) (ReplayFast.packedGroup 6 0x694a2e8e00aa43032c27681daa8bb0664c6f819d1a964c0c6b2542b832e342412780150f4663546cf8e190096031c01c85a90b5e50cc0818d87045a386c14f98310612359415c8091029606743ad87710191386e2d785a9286634a635f832a832f00543bc804f0296065c01f8099232a042ca9c8de5032604820cbd8d51b3e00543d18e19032e031c0a587792482339c0c88d2904ee50aa694cd87045a03fc1278309285a0ae47008d29066e63846a54197809e093c00a92410b5216bc020820728660c8c13b8ce71bca065caa3943702863594aae8d4a9c33384c2d485af01f603bc07a8db71a12339ca1998b11b0e09dca1a40c78872638a00ad8d50072367c02598d91a96050cc6b8e190eae005407c8e12802b00546cf98d91a96050cc6b8039009638643ab810d28ba0ae4073878510021174228845f1c2a384470d95710a6617240cc80c708425f1468440159b3e63646a5814331ae00e40258e190eae03e470998d91c32352c6cf87ab1002517422e845108be38547088e1b0a66524c2e48015083d51766cf98d91a96050cc6b803900961e1470c8757021a1ac435f86b70b56576c70a9521285e3844a2e98e52ae1576e6cf98d91a96050cc6b803900961e1470c875702b6576c0868143110a04bcc72c3371c02637c07b8db69c3316ac2d6843931c65df470d84411c2210c42658e18b1c716a42d598e2b1b36364c708db6b1b303dc6cf822f1b3e012c01c85a90b56052c3ab843931b2566470d58e3ab32348ac70c1572a81635e11782331b6e635c70d58df8342342407f82d52b0e066c6b252f9809608cc3ab4d298096361c69481dd25f1636621c98d908826376c538e10b1b71afcc328326b1af1a1c70e58c5854a5612c58c09929f15bfe3458e1caa73026405d551182960482a80d865318e379413b819501654e461f28db699ff0bbc9c882ea98770eac4ad4c2187562e1260dc0eb01ee33fa4c7c19b033a33e24bbc98f18760e9c60d8c3b073a25dc4bc4c1b98760e74310862b0b56540489f82e705fe631a4dec3a9073e2c024c7cc1b131e2e4c4de82ff318e61da60dc5ab184216a460d8c3b137a54e4a888ddd07b2370aa9ccc3b073a188431596e305ce2e4c4c7c98d131e30ec1ce862b0d7e51e41d6837931a22bca61dcc3b14d2075460a55118bce309261dcc3b2a726194a80c9bd30ed4e462d585af04860892919d39100a6188431583c724664e426e3c6c92df130ee61d89bd0e86371a9c8c6bf31ad4dc6092804d08824dc2680c6210c321a3a586d6ff161a2882665c16b2721323612d97ea987730ec1a38ad118b707541a24c3baa720e544de86210b5218646e898b118763774347868d30ca5444a808c5b0006332a61dd8b1072a5b8c1e889bd0c4218a431598c51a020ba434498c91bae11542718dd5097630ec0018c8cb18b0b546e358b18e2626f46ed58a3836e047ab71c5ab0b5e091c112567f9a86355c2e48d4caa7326f4a9c550d8dba19641d9967e937b5154c5889bd0b5216b42089649284a44b431086bd0c320e542939469049e1a44251950528a72b44718ca69000629f24ded12d3162188430c89bd13b238c2502c4b922d126f6c58912d137a2814a29945f8d7a149aa29c0430b5216b4291845908221884314861928a6628c34849bda25a188430c89bd1c631d0c34649bd8b5216b4c588e3108b210444de8043225a514e3108509107e5b8a718d8b1225a1d0c7229453318a38c41a649fd93fa11342258e2893fb517c71a49d98b5216b4a8649cd9c5e17246d149bdb1621ac435e85a90b5a01c4037805100aa27f420886350d9251a42b191ff139a26f4a7b89d8b1b3111c2268e14b1ab16ac2d78f0eb16362c4a2985a90b560754b9058b1a25a1afc72298b102b60d34125874306561c4cc6a58d7b1a25a1ac58c6bd0a51552e30c862b2a96188404383072c3662c415758d58d7a14aac69ce451c3a16cc6c958d182ea05dc8ca519185d20f52572c1b506ed25e65c983a915c925de31586bf0b5e16b44bb8b9312f20e7c5d2919106f138c635e85a90b5a020c71885270a52127c20858cf88c26322c66c191030e3472c65c6210c321a3c3498dc72efb094cbbe58c984a2462aa88c68b2a21514e2d485ab28a5631e2d485af30c1631631085a90b5a021412796e30821630e2d485ab04a6116c2fe58c199e6355ca968d74b17f4c1c97e571980e65c62c5ec20706460acac5dcd3f3173068467d58b780ee01cc18458b5846e08ec6be58b387f614a2c58c0410c5618641598201020a021ac57c4a3082162ae1c596d0b14f16ac2d6854b0865628e25a8103107d49f693e928ab14303f404358778d7e0ca2c32c5a90b5e0a64c30c249040d493e6738d6501e2052c92758578016520abe2c4b901c5557608a955caf2f345470682bf1b855df622f918aae432b4456385e715995bde30f86270d1d506e362941aadeb18f4abc47b78f6e1efab77d0d70b3a4342b52d05107ba42fab0fc6172c3d4d162879344ad1f434c86684bb1e35595603680712caa15f24a8c4ed12a159563718515258d25464a8964fa3461d3c938869d25c147fe3328055009e11c48ff52038d9e480aacdc65b307952ae03680710af9529633486e12de5507622980590a9600bc217521384ae484a9b4c38b0c7a0ebca0e9776a58f014402a8566a4eb))))) (q (q (q (ReplayFast.packedGroup 6 0x14bc0a9801113b2387c02685331c5a353c0ab95731ad234bc6b2c1852abd357600889d91a1f039c95988fb013257024e6c1530ae620ac3ff8d0f01f203dc9598e1f1b7610843ac89cc9a1f15cc41892392ab2387a686c01128be27642d485ab0b5a45a4227920d09721044297847d0956343c47d8d0c9a1f517c00885a90b5a113c20884ab13b238cc2ce95372aaa33aa686c1530ae648e441a8ceb1a5e00dc0c888f300d1337e0a9801128be27642d485ab0b5a38bca9f80f919be45a4227920d09721044297847d2471337e0a9801128be2764a9f8cdf19e6576471780f913fa389c02680370eb61e6c0ed81990eae1de40aa855b1a7214bc927948302ae042c09c4cdf9c4e0134008945f13b238bc07c953f02a627f469c803919bd0556008945f13b227f42d485ad270e365c6b281551c6a38bc679953f01f212ac69c84110072113c713804d19bf156c3ab924f0ef2065ca408d7482ab0044a2f8d971aca4e1c4ec89fd0b5216b40aa8dd91bae337c692859d01f212ac01c8411089e3754026855b0eae14cc3bc8d452902065c6ae41558022517c4ec91591b2e35949c389fd02aa011c6d58d0f0b3a33ac70b8d0c82ab517c00889d92a6638a46988ced01f2348c0aa87572ab6576e3bc9480aa67517c00889d90dd60d142ce953719d612ac69195ad2a66556c959955f821e55428acc6210c324aa4c6d86909b570044a2f8d971aca011caaf8d0f99da385c6874155a8be00443ab80690ef220d40aa8d3119da52046918d6a9b2f18ac2d486190b5616bc1158dab047a08fc11c82331b5a35fc6cb820730ca45626d5c22b0b5616bc6ee8231044a36aa6b2c0f1006e4e1c008945f13b227f42d585af1aca3774aec8d3907b6540c706812510f61df4c178daaabb3064469c4d65abb235940c88d249acb3594aa455d99aca5764aaf8d30abb335940c89548aabf1bac1a24d65a70e0044a2f89d913fa16ac719953f2a6e35946ec823f2abe3884906855729123542aafc23f032203c401b804d15813596008945f13b254fca9b81911c6603c401b938713fa010c2ce8dd70dd608fc6b295551c3e01343ab80690ef220d43108629288a15d46a7852f00a206bcaae84e30b2d555600885ab241a155ca448d4e9acb0644008945f13b238cc07880ad0b56556caaa8e1f22d213746b25555821e0134aa8553587ca337a71ec6851c7954862659168a4c3094c16649f781f238aa459c19d24c122c66b681851a65011602285a91166179c2f588b100d122ce02285a90b5627dc45985ed00d148e622484f7247215caa80c19d2bb150ae037918aa72303dc0788cdc9b4301340258da0a70f054c0a88dd8a56703e4aaa526189764982954c0390076347a927ce352abe389a8deca5b02ca29ba73ec11124ad38661d28a769c2f12acad64e15899e45a2709c6210c321a32708c6190c421a34c6486929c0338bc25d8e269bcb2364485816511a1374e1db8976909f050c4274db7870a1c226cfc6bd0b5216b420884590a4d361e31a86c923791db607780c50c4218a42d59169241a12e427284f70aae205c4c7876c9acb276402186210c521af435f85ab00aa45a490692b309ca155c08f4d4b8b5216b422b98ae9a571b24c414d238b5216b404d84ab270e57020cbc051022a065a684c7130b15339e99e80b295771ac435e805100aa158a437c37d14e104be25396268023004469540c78b5616b455d401596c202c463240118022374c9c880c7002a04bc0c88ce6825f031c00a9535032660c46f240c78022374c11d82371b6e636c6c34015802a384c0088dd3029a031c6a5810d02421df409787a510dd04be08680491c2600446e9814d007216ac2d687770efa1e0c8fd84391a4610f470884330a5e04bc19996e31b3d031e00886bf018e0ca20cbc5af0b5a00fcc5240c7802a384c07c8039018e00446e9814d1c02342402387572482065c3be80510c4216a430c85af0b5a0104c6d81210216002c08780331aca026c67380b304ee34643484e01832e1df402880111ba6053414581211aca042c927955c832f005470987a5032e21be07d80ef1c3236dc6848d9f0eb3090c1698e7c832f00e400a8e13018e00446e9814d23f6012c6cf80110d7e16ac89f8328818f10e4224843d31ba385200ac0111ba60f943ac4011802a49040638e011b6e385c07b95010296065c3d1877907c63794a1595e7255209dc6c3886f00220482a15ce011b6e03dc70b814b002a339ca159546aa0304140808ce71a1250aca2ec08b0165385e0cb80c70322339cb0a8e16a49f01d40d581369c3b0b54ac34e01adfe031a3acd6ff1b6d065e6b2810f002a1de4a9a9510818f00543d180390d7a1afc2d785ad31aa367c0258e19032e36dc117814b07ba38043ac82b9057a34240278e1d018e00fc07e80990066628c06e40c79c3a63546cf81971b6e08bc02580c70072339ca15924e9c3b065c6db98d51b3e00e402580150f463864117814b07ba38043ac82bd1a12013c15c87790b5e16b4ac380a100e603f40198ce70216520a3acc0c70eb61dc431486190eb20f8c13b942b1c3a379467395851a12584c6b2968306c612c4389839aa85716a42d7827704f62df46c34197832e3424a158ce7011600543d198d51b3e386402580c71c26490401c814b2a0206446c395e1045a1d6c3cd87712a42) (q (ReplayFast.packedGroup 6 0x52043be806513b61dbc2918459314e388c026815900a2052c01c80431c5610f4a8091fb1a2208acc5049fd8022352c2bb814b0072019c002852313fa1df47158dbd1aa6012471c950f1c4610f48fd823d047638ecc618dda93fb15dc0a58011000a148ca4d8d5293b7004400285770ef252042918d9f08fa22cca2289db13ee065c6a949f7802200142918d6c93b70044002852319dd2766a9a8cdc916749043bc89da903f08ac008800508b208ec8c58ddc8eeb16ac2d7822b044a365227bc06701f203dc6dd4155800a00442d584f71c2a05546b344f79a16543c68941558b5638549738e2480cf019c00880050a46367c23e857719de03c43ba8e2302aa13dc6b6477580220014291950f1c71055600880050a46019c67780f10c32367c31484b50d1238ec2bb814b0072055423e84410eea3444af087672482519497c823f1b4e63546ed47758022001429186191b3e18a403384b50d1238ec67785770086013c3ac955d1b4e45346a9476d81e213dea4094011399019e00880050a4634cc70d983100220014291806713fa34446b68e392902543c3bb8e23248e5402033c14b1c3660c408180111a960554002852308b2010c35e86bf009e02643ac91950216047c0ac98a7010e3684711822b04a2019caa8843d088238ba033c1d90022352c002852313ee386cc1880111a96055400285231b3e11f44598d2f1a3a276467b819d140a1dd4923881f0f2e076c03384f70eda12ec6964a05833a00442d595012852281469649d98b5e16a4a198011000a22cc68f8d4b1a5e386cc1892a902aa148c6cf847d08b2010c35e86bf009e02643ac981d232a3484692811f009608b40a898a71a5a10f4a4848b39c3660c408180111a96055400284590086188431486bd0d7e22cc0278099232a042c08f941702b2629c0cc80df09c2151c09e48b39c3660c40088d4b02aa22cc2d785a92866004400281030086116441f98769167052c028805513b222cc0869417131e62e2459c011000a148c6cf847d1a9a33e469f843d1165276600889d9000933ae21e91fa93fb00440028d4b13b3148c715479b888247ea2bbc011000a148c699415580220014291950500ca60c46998011000a148c0c98df080cb0044002852311610016008800531860044002845b0d7e462c1268328800b055400280651c6a08ccc6a8da480cb00140aa879b000a15dc11981550022517c4ec89fd1b46167403249fdb1aa055243dc62b0b5218642d798bd1af9019643d806500c208ac2d485af1a42365466d8d5b1a86064410382772a8e54b43cc8d5903b606840d18cfd19be367243dc06500c208ac2d485af31aa348466d8d5b040e09dc6ca81912a8e1e640ed98d51ab661946cd83d71b3a066431586bf0b5616bc43d93031ab60c8c1bb8d59079e067416a8cfc8aef0014032806104560554008945f13b218ac2d486190b5e54fc69c8577040e0c8c13b8df7032627f467982b32a8e1e640ed83d71c1a512c6ab98c10342345466fc0ff1c3927f60aa80050f3715dc2d485af286663546ca4577b1aa356a002c0051a62554c0aa8577008a0044a2f89d91c5203e44fe8d651ad61e6c6918cec8f370014008945f13b227f4aa98d311c5203e40aa8577008a00e43ab87791c6a3884a32879b19be0644a44948303b6354408588f383324c022bbccdf0022517c4ec80051c5203e44fe85a90b5616b48b4844f0972104423e84ab2aa634c427b8ced0aee064440d88f30eb5337e002801128be27644fe85ab1c66337c6768ceb241a155c6a894892a6d33ae0aa8cdf0aee0014676801128be276471480f913fa01147108ceb08fa0044a2f89d92aa654dc3ab8191248202d4005955099d70044a2f89d91c6638a407c85a90b5a104404195532a6e1d5c03481912912359492088072aa23544aad800b002655cc05a852f09da506266fc01128be27640028e2901f205544fe85a90b5a12acaa99537082201fc22780451aca5054aad40058022517c4ec8d0f000a16740aa801128be27644fe8d0d008a054c2d485ad19be00e43ab92410ef233ec208807f1aca556c6ae941519d535760c8812499f70044a2f89d90b3a11f42558d5d19d5337e002801128be2764a9b41398eae49044e6400582aa0044a2f89d913fa34340228cdf02a616a42d6800508fa10440418d75027215dc3ad855b0f3614bc67d8cd32a6234dcab998cd03b606649f24cfb808a054c2bb923b0ab6020c6b2852f19f654a40c88ce90a663354ab98cf099f7335cc6695288273517c00889d913fa055468685ad0b52001423e8d751ad21044041807f008a054c69195ad017a009c0448d97007235943ad855b1ace33ec3b8852f0a66563c69f81990271365e6968d1d19ee12eca808775103e13ea6b4c04502a600444ec8d691a5e00e42ad4d758022276495995ad11f50016008945f13b2343ca2f801113b227f40aa8cdf1a1a001402281531aea365c2bb8069103e276427e8d2e9b2f00444ec84ab1a5e34b425d95ad19ed35d6a2f801113b227f40aa8d0d008a054c01c8069103e156c27e8d689abb06444edd857016927360c395ba8aef00e401b8cd2808b63546d0400582a600444ec80430b5227346ae8d6909ee206c40f877b105e15dc02280051a5a00e4a4080691ace011ca91955d1a1500163fa9465000a10742f389da9ad3) (ReplayFast.packedGroup 6 0x22dc0209107007e010c8ad9747126227e450089a7937218d48d389d4926300fc0219747116e010488389310aee269c4d991a713a1269e0209107116e00fc0219747126215dc36286cd135e1bb42b489a6935f1b1492449a78082441c2bb86c500861c1c44b889110aa43a4918959b127b4a7c4d749318d9a010c4f489fb13761b1cacd88a510aa1bb49188569253e272a410c075008601e441048b780ea010c03c8589104314b4a57852a9003200410b481f8082010c4fb48019002207c410973d116d208603a804300f2208240fc0750082010c03c8931127a207c28a857d0a5a269c4e389b913aa24648d5889b26ae27e4883858a934f24c449e86c5103e14543608041137e26cc4d789b10ada1b4496d89a7220e26dcc4f935706824ed24dfc931127a207c28686c10a2a26fa4fbc6410b8526fe36297a7313e0dec1a0870b112e224442a91db24b227444df856d0da21bc240fc93100ea010c03c85290afa5c6c8ad881f13eb0e6cb3449d7a2b615da498c80113ae22de49881d5116d275e03a804300f25c6c1e6857d0a521acc42c493d9002007c03c893d13d226ec500971b085e272c2b686d113ae246441d882510aa2f1420c89ff296226242f283470de5269628794d08d5b0c341d483810d8a5f6435687cf311d2636360852a91f71acc295481f80ea010c03c881f27a6208635986e30afa14a240fc3c90086207c41088f18d8214a2410c6b523660f24136867100ea01cc00c807700f215f42c6854301be5a4c17590ef0d0e52c240fc26d003600640bd83789003073c0e488f08f57396c0c38f2a8eb3267c32489a28aef18d431e895489ef1b14a7644238c7a32321a8c08b01d2339cc1942d58d8e208210bca03131a5a340018313134907ce029804f0c5e18941774197889e60aa032c17506365a1a031c2912699017e0e78a7280af129c2c5401180ae03c402f8cd500c623ec0758cd100221d6466d868919e6019467485c9042e335c0cd8197000a0fac02780e70d7e334c0f9853319da117441f98db0651085e9738cf083e75744442405f81e2015c00888fb0d1233cc0758cd10eb2336c0328ce90b92065c027955d00bd065e00285a90b5601044fa85b319b1017e078805719ae00440758cd10eb2336c47d868919e6019467485c901ce001435886210c561afc2d485ab00be619466c85b3032e15dc6728379033e29dc58c81b90e7e374c60b419780ae03c400880eb19a21d6466d8cd9000a23ec3448cf30b66019467485c90b5216ac013819719ca067c58c81b919e1065e35f81b7018f4c04194405f99ae334c0c2875919b61a24679862b0d7e338c1bb805f004e031c67281b72602636c19240c78b560d440cf8a77141a172406c89db19d1017e3ac8cdb0d1233cc02785ab0aee33941a8819f11aa29dc50691950b9204d40638ce880af004407c80e700ae4acca9c80990eb237ac6d1805f03e6065c2bb83d71c0907ce2d785a92866362ca1a82772c31065e02b92b3009e00fc04c91950d7a1afc08f405f81f2015c00285af002216a4a198d8b03e616cc71792b30eb2368c0ee804f007e02648ca810b2a72017c07386b10c561afc3d087a50efa065c6a784f71c0a0b54343958701ba0384c298377084507ce07c85af002216a4a1980571b164acc3ac8da303ba013c01f8099232a042ca9c805f042e38140f987a10f4a1df427b8d4f032f065c68281211a5d13de02f806101ce0cdca4741f383ba01840f9827729f1085e00880572566013c01f8099232a039c35e86bf05aa15dcac3811e80af004407580570d16345a032c4cf13b5015e02b961525ce38e202bc04f007e02648ca80110eb21a242d785a92866015c07386b10d7e16ac0328217240a038415c82d5111a20044ed84f72a2e207cb8e8d7b1b1236144bb85c91c3113de08580050b5634fc6a08d431a9a59fc0ee83eb292629dc27b87aa93b716ac2d69262903f200404c80112a2e276c69b8099000a16cc027803f232a042c3ac881e93b702ec682481f80be04843be87a52ad636a2400c0110d121a2c72242178b5e00442d494330d120264027803f232a042c03284b909a2133c10b4577836e0b5406e44f7800a00f42d485ab03ba16cc3a3816f195d085e35f80110eb2015c0738005007a18ac2d485ab1b52363c6b88d551c4a38fc0ee821707d616cc2e49589163232bc40081b70e8e0de40b78c58842f06640cf80dd05aa3822032c0110132013c01f91950b5e16a4a19810b04fa01920aac3eb08350196008875900be01840738d8d1b4e35b40ee819b00ca038415c82d51c0e0cdc033c217025501962688e38802303dc07c8c1b272236ec04c827d1b7900160088067000a4e446a584f6800b004400285231b3e11f42bb806519de1db46b681551aa64fcc71c41558022001429189db1c76207c0328cef0aee5224220815493b7004400285231b3e019430c86291c7a12d240fc011000a148c0338dbd0c32367c3148065096a21ec40f977d1c7521ee115823d047e08e443d8dac82ab01942bb8011000a148c6cf847d02aa1db4678950f19d1055600880050a460194a8289db0f0a18646cf8629096a15dc23e85ab02aa27dc086944503421df4a9387690a5e57849068ce893ef0044002845913ee3894c538d5493ef543c6a693f31acd019600880050aee352c4fe819713ee))) (q (ReplayFast.packedGroup 6 0xfe01f821680eb085430040418c86198c347403f86b201d40e882f30aee1b34bcd88ab0fe600fcb34837b1262262201fc075075e19741ac85770d9a5e6c45387c12426228c3ec8277003262dc17981d1007e19240209669072a23e43ac81c903aa1c849b580eb169a3962020c8bf00ea0ebc32e83590aee1b34bcd88a70f82484c2d0863921ee024c321825705e60b1445587f30f7209dc00c98b712620a1c14280eb2cd20104021807700f21c843eb903f30fa120482a80b504361daa3ebc463007e010c38984b711ba1204400472183225dbc7a3457780ea0d641d7825703a22084bcd88a711461ee43ec8a010c9227e4b34839506f6241c4d0966d22210d66b3481d10aee256450081d106b20e4c4d143598d9a0dec03a865d03a200fc0208043077609748ee872123fa5ddc34f830b1102228c3ec936f313e0d644fd890f068205841f386ef05ee07540c38b4d116d170e0c88e988aef0dec03a865d07320e544a3825d0fc2251203ac01900e701d4039807700f223240ea896a891b0eec49441d1919a006440f81d1091a23944a1448d919a15dc40f81d10c7619742468955133e095c1c287d6891b23342bb881f03a218ec364848d128e0e04947448d8d92227c246838f11a91236364889f2516224487491c912f50746189989f0682010488b837b0aee006401a88ed115a250c4b788c50b8630ec9458899101602c4364863b2ec649f40ea860b0cb60bec17c81d1091a497c24748ed8626627c1a08041222e0dec2bb88ed12aa23e487580b10d325b42476c3af0cba0c4cc4f83410082445c1bd87030aee18ec3648d8724fa4cbc17986d712ae53fc4a648cd808223341c99116919b010c9b785770c76006445f88cd12c2267c32e83af0d924cbc36c897a919b010c9b785770c760064940892912de46bc4ad48bf86f659a2410c6d9130d170e00c86cd12e515de45f80190082010c41085c30aee25944d58949075e1b2431a966906f60e4ca2c89908aef010402188210b8615dcb34837b0726233430385ff0c6a267c3f08984919b00fc021974700322334476825d126d15de01f80432e8e15dc4a591a7129d24a612e8cbc917f207c31e8019008224a488b831306f6627c1a088bf12ca26ac17983af24f922fe00c803f00865d1c45f893792ce469c4b448bf8cba579445f49298c7a00fc021892913225d1c46649298c7a0e1412d88ed998623b23ebc3bb0fad23b600c803f0086259494097470fae196c4b348e592de25844ad86c92f4923364c991a7132d22fe01f8043134e26b245bc5e51cd2395a410c6450c8e2522400c03f0082010c7f18e87207609fc38990268e93440c93843fd85e2461200dc6c925c1006600c88b711ba07544d440198032006c0ea88ec811f566c3e1939880bb0c4cb46401b93a200664be8637135e1b1c40086cd0b4222dc37c8019003e11a400d805d0ad2023c23d89b30cb6566c8d488a7114a27a4333864310ca215437f82550dda18c42f385ab13c1023e03a807912fa26bc00d805d0afa14542b486c710021b3404786ed110243a41fe89e10b561b944c0816526c2266a1fed2071001023e2f285e727ce278202ec801008611a436685290a1a15fc8d588a90e460eac4c0401b88d225f431b89af0b42200437c82b9006a22fc00d85690ada15bc2b888210cb613b4acd88a71146202c409886523464474af784bd0982023c9388583030e03c41fe804d2c26144c3b8876f0e921d6c920825900b92086021893c8037006445b801f117e11ec400897d135e26dc01f801b123a26ec4dc882111ca23340c080b11326059c1c18e730e2639ea466c6430082010c03b8079119a5d9435f918b31a61c4c978491da1fa442cacd48cd90020e741e3984921fa073c49448bf900225f44d786cd00ea010c03c88cd073a1c8c45f88a511460f1c42a91a324e214344d885e50bce14a42be93e7039e24da466c46912fa26bc36388010d9a010c46688bf123a17944ca89bf0dda15a429488010a2a25fa4dfc801135e1b3438e8075008601e4441888123464cdc2c1850d02be14a42be968b2aad265696292fb2461247645f880112fa26bc36386cd123a49c499b91ab110222a490389bf29ea265248ec801135e1b344be850d0a1e265448e89c7240e26fa4e3c8a510aa26c24dfce19100124764d7897d1002179c70c48bf917e20044be89af0d9a1c8c45288a310aa468c3ec9271258a143435589b10bca179c4ca891c93631b1c02186ed0ad214a24cac80127ce25fe4ca816512fd2476bfc8a76919b20044d786cd123a2334391491d84da11a445191a30b06057c80e48cd90020eac0ea88cc917f20044d786cd22b622fc8d588a90e464a2440048bfa2b622fc23492710b0614340af816302ce24744a383c7136126e68ad894a936f1c1445b858b104126c606d8075008601e4294857d0b1e07124d7cc5b120d25f64be881f13b925f640f81d511f124c61d5834707cd22de400871d116e1d0c40088b70082441c03a804300ee24c44d7897d13f626241a6906892fb20044d786c50d9a010488389b912fa456c4d8857712aa26fc4db49b18c6a20048ad89b1129e26fe1c5865b299525f636288010d9a26fc31a93c3234e0eac4be49bf900226dc4eb91a6937300fc0219746935f00fc02189a7ae8e22dc5008041220e269c4fc49319002) (q (ReplayFast.packedGroup 6 0x3dfc0d08ee685bb0b7493c86309ab7195498a4d59a51a28d26abc313072a57a2608c6050d3a15fa426cc111ea50ef61de816b10992dc618a8206946728cc5b84d558d8a0e043854a3383aa28ca6a9c4eb0bca47ca6a8c3952f29353e2c693fa9a9b1b0c2928d4b87f600126a0c31b02ea0dca69fc6c70ffa52da69cc1951cb934ce0cb85289a630eac36c8381061a256e4ad962f112252a24d4c469135134be12682530651348e31d94cf258934862ce8f4a9a3f17ccae54d1dac72149a68bc4cb0b29344e14894969a23190c33187410d19343e08282951a1b5654aee476386ee525435f831b195d05a60c396ec81d3204c405915312a6447495283eb01d20d44a1b81690ec5342e07c86f10dda243c9ae4cfd8222069c0b94cfb99e21c8c39291ab27e1019e01c814b01ee1d32005c22f28ea1dc4064800b001a019a5cfc0e9173e25fa67cc249064933de22884cf2c0533ce355835699e322a49fe885303aa29924a4c167129133b60b38ce699d71bfc33091d099cf0e0489d96e699cb1414a8e4cdbab2a02fa66cc5d5227d335631f87b9101602c48944cd18df641d2664c47307f123ae4eb83f88f773ac474085c91d790a2601b803b007a23ac46d88bd08d218fc12d82890f76123a662c3ab2c6514ee871919925610cd619a853a93bf193413383932d520814884969c91ff277c0ea88fe835304440d4817090231b6c20c865708d6143c40884bc803300649194cc380326342529c01914a532f600c914a995f00649e249178032245a646c0192e71316e00c970898b30064b4c4c3b8032599a60dc0192bed305e00c960a907f006441f4b4d803244ca58cc0192959281600c9350940700649a74a01803233224ffc019223527f600c93be93f70064a2149f980324ada4fac019233927b600c92b893d3006495d43f780320fda4f0c0192381277600c91a093af00648e649d5803246524e8c019229d273e00c91368067006401940878032021a4e6c70302f9272e00c86472959268632e89a0938f28fc1798a28937f3a9c13d8fea937b198cb8849bbb0c60efc1dd8bda93731af4b158004936f1c04bd848f980321aec18d831904ce4f12446c26d0e065a4c17782e701420294340888d0d7e23e24d9c133038d26c635e86b30d725f6a4d7c01908ba48624d6c1a524c926ae0a3812a93530eacc1d494f809a253a459c0f11165269e360915e93471b1cc4449a18dae58c24cfc6d33029266e37d985e932f191cbff497b8d9225ea4b7c66512dd25ae316896a8acf163c2b349958e0627b24c9c63d1b6d26461d589bc9313189480b498788e26272462c1011189055621d8154930b0e2cb7a404388a6010a020c7410081260607596128a37146c895497f81d260ca2dac6450b691ece22087b292fb029c8da497b8dee4e7a4bac6fb277525ce36b932692df11c4b85496b8c3e4c3a4b4c6dd2429259e37294d68b7f19142df49658d8a25d24b0c3e52dd5256e1d5967092b3117c9654957807a55a2393c39f0e4d255614d9618929f03e4675494da182069478d494b87b6417a4a4c38725a9251e8b992e0928b3ebc0d08f1691c3244c47093991215250e0ce8edc927b05ac9f1920a926f1b94b7949298c2e1874271490f82a60544378445b88b6103c2fe4907a58a4b4444748f9859e57c2270c9ef2526094427f866508e21384afa8455231523b64f7929304a213fc322866508e25b04258810307f600148db976506110a9e153829305ad0d9e1cd836706510a2e0c2828a91cb151c9c748dd82ae04dc09e85590231200e2fb92828ee749e407180df0a16028c33395fe827300dc09c400f8ee6200c065800f083523561f5843b08012336221803d01f205443ab48c9806e03a43a648c5899e037a45fd2af0cf522de381831329fd22be20c8bc48ce7036c33983c72619159e00c86730dca10b42f189cf08f2087c8e092b7026a159a456c0f11399227e15f82bd200920867798eeb05763c1a40fc51902f5200600c86bb244a479a3f0cf5d03223a9a3ebc02b005e06023b5c3e52dc91d86080945a8eb311141ff47218ca609a405c82b08c93006435a86c1258e5f940194577835a4c0a248c14902590bde1ca9116858b1814386407384da0b9a02ec72724425a8a02cc01900a2496a021c54b00b200bc219403583160a2a00fd0af1d56120c852401da50e48448784019803201cc02e801d0922007402e8043058a251c9b7899f003e59a41bd928b113a1fcc44b88550fa2224446a89a10d92168445786f7006a5a344bd830b0da60d1cc0a83392c824f343b083e703aa0524117844d0a620bdc2ad401d803e0e041d0801d0d8a5a34185963d0f99007600e804326de27e400f9659130d007602e801d13e90b1602e82c5074212461d3897a858b207c179801f07160174162899f24fa25ec1a389a0858b207c12b82f3003e0e2c31e82c52af24a2c4fc42c59122227489287f306aa0f9c1858341313d086eb8387b911324fd203cc62f096501de53b85e52d91007e00e890f03aa27a200ec643003a007c38c403fa05e3a2c13f8fe4803f1d0401f401d807e1d041ca803f0032007400f807900ee19a43709347243e086ca5c4077858a192403b80790bf90d661cf8490858b00fc00c8399316e010210dc3cf30a61644217421784ba33120e8ce9904f63fa2049c6d110d5) (ReplayFast.packedGroup 6 0xdec1858a2514be096c1aa921711561932406c07714120c2c3a084c1101a2894532825b06fa1b341aa921711561c8a406c0770982000c0a78a368c9b33ec52e4351864201dc32187190e820d44260ca690913000c56843518642190c38d83131bca1934532858914ae1b3452f807714122974678846919f638348d5880d243615fc45392c50d4e296c1a88a3d21f2607c512820514c10d4650587fd00ee1b0415c885314b2247427684c12d6215a41a8852907f61222429c07714121afc35d8c1b0ace594c5318cb714491ff632e86550cb628f4531856714b1193619086430e36162419086430e321d0403b8003068a02bc3fe81ed14121afc35d8a8b0c9a28dc1028ac30b4218dc5588cf108d233ec8d5857f114e1a74c0d85b7149e1794b1f82ff0cce1a4408291ac8c9b01dc0a7d80d24f502be50488a519f62ac203bca0906261ad41858a5500ee29ec53c86d3068e053c2c48a6b015e289c0308a7d10a621fc45388a503da081442b87d110aa29d419c92fd29c20824bac8a76829f0c4c03b8a7b0c86531c38d8a7d064221fa057c2770626295453c807714f60d1c3218a7311a6235c5048315062e1afc35a86bb08fa25ec589887f14fa1d0493786630bb61c64bd9897d06f60c7474c8fc907ce3d447f49023015e1fbc8b388551ffa1934116814e96270c4c52a8a7900ee29ec1a3864314e6282436086bf0d6a0c2c35d83212b461c643a08a7d10a6229445187d110aa468c4cf81cf14e24b14938884f0d3a3cfc9e6868b1a4125ee23e831314aa29e403b8a7b068e190c3698a090d821ad418582f105e628fc333897b06421c643a08a7d10a6229445187d110aa468c4cf8339024e082453892c524e229bc34e93cd2c8215a42f285290ac6158493695210d2125ee189807714f60bcc51f866714aa29e41a3864310fe29f43a08719063a074243fc31314aa29e403b8a7b068e29cc3698a090d821ad41858853114e229442f87d110aa267c19c8127041219342b4856d14de158c209887f14ea1b1c97e96412d8e29da43fc6431626462453b85e510fd19361a386d3279a1bcc36385e5231229d20e8c2772f660742203c405006501de1898a0914aa01dc53e885311461d3c452885510da4d5c5138a75294e179453c86c52c8101de3268e2b079a28fc1898317062a29cc4bd873114aa236450486bf06161aec53c86c5068e01dc70d8897144e4b849ab864714d629d44ee936f0c62101c717497b8d6a47bc1898a731c6a0c4c71d8a6d0c9a295418b86b50a5e38f44bd8129141a57e451f8a71123238847198a269c7b04fc0dd91ee92f70c4c52a86df14e2143c5398705061625ec7d78a750b164b7c88485e5144e18f427b8a789c770c4c18b831514e6193433788d91836295450486bf06161aec53c86c5068e386c51396530c8e28fc3188269006601dc44b92e126ae29acb9f8a7480ef0d1c36987d110aa0ce4b208209042a01da70dd749147e0f3470d4e2f84d2305a70fc2b9079d19361898a730c9a28fc1898a5514120c5470f866914ee08a410a90070e5e402270fc31314e2193451f86b50e7e38bc5138e1f14da38cc48c8e3594de164470d4e33947e295441e91ab10be226c9ab8a75294e179494685f314ed387e18986b50e7e164c70f4e2f94e2388453685931c35388631e82570dee11ac32f8e2110ca20f444c92590d3a4d0a710c6a70d3653c2326c31314e2295435a830b0ce238acb9d971b14da29bc539846b0dbe143c438897b107a46ac53a880b113619344368a268c9b0c4c46c936f0c9a08141fd8e2114d618ec4a94e2b862629cc1898e1a9c3f29cc70dc1cf141928261898a0914aa386c35a839d074e0eac51f8a7d2e7a5c6c42c8a6d14e229bc5398a7914f615b436293cd25f62462504ce1b06162824714971b1c5e38ac1cf8a6514b6387c52e4e2f8d6a28241ce88589c5b0e7c5324e2b873e299a714c39f074228f2711c65722d9388618a83170d7e1aec4ee93490c6209bc60b4e1f8d8a143c36889751aa928261cf8a089bd7162c6f54e1d827606fa504c3a514d10ee650483b9076a28f2504ca090766282a70dce1b07460e7c5054e1b862628341d48a549c33143c97a89189c2f1b8442c4867870a096c31e886706a938560b591db224a4e0c8764e0d88d224f2704d2e9025527ee95689fa90031afc4004e07850e4e1416347a5a76247220fcc5150af214a20fbc34503aa2872030c7410f910036a22877d0ed21e940fc81f700c2003405949ff8a2a27fc0f486c29c0b112473e4deb8d8214926eec6290c42138a2dec5bd2c0e564a6edc4ab2829376608284572b79375e0a9924485a70b4c9604dd3822a59ea6dec14502a614da6ddc6df14d136de79681911ce936ae7b181851fa536a60f382249b4f066c0d08ee496032c345804da5837e070c06d8594997b59d465e4da382c23f826d0c59d1ed9367e07f80869b370ccc889416182c2285cbfa8afa82c305847768a7282c305840b58aaa9b2f41c42ce906e9b1f03c407c8e609b1b014c12380869b1706147bc4d3984b65fc2426c84d032634e26c3d0d921a52256186825b112936161df8a3e9af73a8c0c88f5a84ff09fc6bac5b3146535c65f783b719110eee1dd976118ad0eeebb583bb076e2e326b5c6d9067135a60b384692c69183e8d5860e9acf5694ad381809abb)))) (q (q (ReplayFast.packedGroup 6 0x1ff6a5e8d410ff9416e139803296e32dc4196505986c60e6a67fc62b19fd3fbe1608fee9fd71c04a238feb2da5275635f86bd13a9410e1eb83db20b540f660b832697f71b4436986cf17f540ee193832d0d7e0aa2005c3330015370e0248dc29efb369c7be503987ba418a732c2a12509380694d8f2f030e399268ace011a293d26008800512ae3d2281ac37f071a2bfa814c1d503922bea730c193032a3982813c0051a5a34940a889569e93380c1ed8dd499af1b0c1498721182d334ec668cd3030a335a779cef307ca0f8c7a4502184a21f5273bc1951ced39be73781911e49227e44f8820a033543c6ee50178136207a121c2431b5140160e481d512653fee30c862b05693fdea2383632f913fc601882209fdb0a4415186309fd70f2c0bd4fe98c3a4e5a7f1c6172f7d3f4eb598195032639927d8c3cb038d3e0e38096d29ef7114c21a429385264dca765d47b0ce25f3a37ac4ad11f51bce04d95968b671c04b6494b10b66457234cc6f30d321bd2727cecb0322393a7b1cc1706513d2ead781c69e7f0f941ed90349e7b264457383a515e50aa615495de8f5f18743d748eb91d600ca790c4470882430a72fc1592b5d05360a695509acb052c6b24e3d807200f401b8e5e9b87013471e4db1866204aa43fc22b044e21fa6bec4e708a63c8266ec005055a33746d88dc304fe35f2795c45325953c9e19883371fed3c8eaa685932a79275608f89d49da701247694eed9dda41641f190189e4319bc23bc4e509ce11dc2194ee580923b9270dc0f71c353c7ea3d867125ed3c1e0cd81a31fa93bce79f83e11e813ac60a58eb09de33bc481e843b20853bc6223844120713bb61f083e5205116ce1f9842e880700ec2d9844708053bae464924725793b96026804b1f053b4e02580471da53b8e77b81a11f1d3b7e0cd8f8e935b26b478581a11f412b0601c8ac09da316747314d9f888610023eac04f1b3d193632687d5034a068c7684dc795b22c5457d8b0f1b8e2bb276ec249049e0cb276cc9e1224d393607880f901d6393276bc1fb06513b3e4eb852b023e101a0fbc23703ed3b160d08ef49d6305440a28f1e9c3703ac07c8ef09627386c5898ec29d33092412783289d0f068c6c84e4981e203ac7244e7586623642739d28b0d924972734c2f107c6439a334c7010cd2029c61d4e5b887a431a72bc6e5227d394601c823d01ee052c9b84e43833a56da71ec0471db135d613d8d749c775c740704e3582ae56ba719c1a11f6138be0d08f269c5705140a98f229c3706840d28f209c1b16bc30c86bf1b37588c194479b809a1e6a690c2df28612c4e0d18ec8960b0aec15f8ec495d306b48e94adf8aae04fa4ffc3ef006526fe3229366921324247214009829652046b2877d00121fec1ff49b18afa14bc42749a788a650f24bdc1590af924f601e931292131bfc3808742920b1c042cc48d58e661d0a445c6190c5212ca07ac0f50e9a1d6c92387672b6e13b405a4887936e1d0a43fc87f110e08f41178ffa910f21fc7f68233204121fe118823f04763fc2429cffd045e408a424d46b11a920de2a889b0905708fcb7e44218a6655c4a3e8420901b090c11047fda74e00ca3f7c56d27291eae18d89a687870f0c57483bf15bd0f0e1e1987886931eac0ca888686774f1cc1e414986920cec0a486f08f5749fc3d547d59ef60684771464d833e06740cd8ed680170af40054649830e06147354575833a066c76f435783922c1219fcc83186a2eb41ac8bee85134c6405942799dee12ec82242619ca212ec75942379d9e12ec7b44211846e08ec7f2403f807e09e44df41f79ea23b3c7998f291e7a051c6cd41d189da167c424884710aa468cc1386f081e715b441b891881d310a4c4340af81d21f2426b80770e8213040e88003068a02bc3e8890512121b641898de50ca2282436086b5061616245588a8b08d233c4c2489a9127a46ac90d816d02de07dc93892c50a222a940798a970cb643f48a992a50ad210fc0a9857503b2104c41585630ffe491c3a28127083e3954108833e83a301dc07487c909ae194450483150d821ad418588d114be1d0453284c10d9a162452b8a5d19f633c4c248e0d114e22948d5921b14161f0442a9271258a1a7452d87fd01e6296487e9153254a15a420980c50aba158c0dd922f147a621c8ee8a6307c60f848bf85c90ddd03ce18a83170d7e1ad435d89e1195e163c13489ff0a461922074c80d00ee282435a830b0c861c641bd864d098203a45128a5f04b60d543ef91ab039e282c43e985314b6296448c8a5c81d31ad403b880d0c9a13043218719063a0dec1a88a090616214c07480f3259a21fc0b583570fbe46ac2c18469039e2a12079c6430d6a4b340798a0730a628aa079c66303a103a6321880d0e320c741bd835100ee2824185897b259a1b4c33182892f6603a40798a2f03a30d1c0e8926881d320f441d88410fa2485cc10835527261f34303860d04b6097c1308a3101d228a2079c46b0b06496448c816f0d3a0d1c58987cf0fa21f5474c87d90fde222c93d87cd07ce03ccb204b13868e267c4278f5092f721fc235816b27360d5a43fc1cf1555214e51b825b24f61f7c8d58853152e2ac448c846b154a482c43e8a1c90a74b3cc298ab1154a287428791608c9b190c38c837b00ee282438e864d0006603c51b464d8e32) (q (ReplayFast.packedGroup 6 0x268454f4cdb9a2e336c47c859899b71d0c86e48c991da345c3818971212a054c2ce908f213e426c34586850cee19fc2cc859509a223e4815909d19b6066425c8eff047a113475095b7248e2322868c67f19b7041466d48f98e06099c32388f90ec606d49b148ed9a2e1d0c476859521b9432eb5481b52d4d345e95b92b312e31d0c86b83d70b3a42fc86890dd1a2e16642ca90cb036a06ec0de84b91f5e14cc4b852ad87024ab295bd7b725671d0c84f52ad86fe2af2922d24518a94aae50c8a1d0bce286a617cc3909da30ba605c6771815471632391c49b13187431286928807001420189571b114aa631586190b5616bc114913f302e33fa8b6c6e30cde45b2952c52b2b9a0ca291cc66509fe48e494944e5ab0a0304b13809f09c94a6e2c5927f2b0a4a62947cf612bce3dc2944cc47250b000c600528382021254c2880e0a5033de40c88ec0821314240844ed7862a3b5a93fc58b0a465d1a93ec297284e125c31852658172101a931cc570006305279cc4a90d253a0674081911e71497ec348ad2a48b49146634f378ca6188c31695192e5d3b2663a80b116f1392e0b28aec9c8f2afc62fca5f02ca29ca15dcc5f05760afc7234c5f98be392a582cb051e6e0af4764523fa47e3cc40c38e66a47f06440c28e788f6319843d8505b823e279482d83788f6349243d8477382021dca81cc6632d01302e33f8630915b3ebc7ef8ebf028a0444456923f025925864b0903918152256663889519754976230845d0d2108761728667043e087497b525b88ba5812924c46108ba1a52713c005088e10ec71345f78bee4f9a922c165182538ee3809741258638ea8fec64523f948ee0118021009e01440bd8cd3131e22ea91cd5f309c532de2348cb6a4670bcc10b4c118e1a30443854cc58db23312912c63f10d1486e0e383630381486624a8692858b58ec1d28cfb2206228c2bf874f05894856322977ea40b0e843e651fda9321a4a8f3c42718b5443e8d2910f0e15477699b8844a223228c67d4fc98c6a28ca7dad2ab059d3eb6af0933d12fd25c678b8faf12e23f7a130c67104da090c1774237846e06441304f819f5a068478a418b9ece3abc0c58fd69ea32a6c54b8a6d02ca29626aed24712fd170e7a883e50b8515d68888f4685b30b6487e41f78aea3572005c1f7030a3e047e48ee900163ed27b4c885001e1e22759cf6903223aca8a7c111229d474608a9412a2bf28745108a0d02ca282a47cc6bf11f10b5636782d495d32ba49d0514ba716452a739c6fb2e29225631a8e72876b0ed444a4ce58cca33928a7c1452b9d232602388c89167064445950198286526a790d01922bd33fe3108cfe9ddf112c7904e2b829638aa2dec24d0b7933ae2d58cea9c1711ccbdd4c5b8cca4cd24fac36d13e900b60168c5a827303c409c4869874e21a2646c6e5191935ce705819f1ae534d68a78d349dab3bbc0d281a31da933be0c38ceea2db139c8b684e500aa306a8e6c3a707422b9a612d595184947061ca817ca36b0e8cc1a51af838e5a5408a8032a34328dc5138165144946763719728a333163c371973b036e560a8cac3f9182d46260df8547038945ce3eb8430a1cf40dc7c7833120451dae3b590e7206d3db637f83971ed945b6273853f22bf18a431084e49edb3db40c050ed8b1e139a7c2c5450a9a071a73fc703279533f60488cfc9cdb0cc41978f8498bf0af473f4c25a1da45025e6c62f03d627824ddc779288a22cc73643b393762f3462f83b318492f364dd8bcca2b7379448d5145854a451403e82069e7f3cfc80f83dd20c9456691b954d2b5a561423897f68b5b16b42d586290c4261328a7c1851add3f36b1481c09eb301440e088ba9e5f3d647e681891e5d3f360c98f599eb206147e64f719fba06147b8514d865a0d44193514ba86208a418a8324a26f09245b84f6b80a6079c2034eb59ed6064475a513382024c2225bc4b70c5e07ac4ee512b87360a94194512985ba45ba794cf2902b60c9a794c3271cf74c1419546498c9239ec7994e719ce206447944e4981ee3922735c195032639aa762cec51f19449ea5081c0a23b305c195511b88b2065cace84e2a2273e3c0d19036a22306447454f6d83e2511a75bceb703223db2885d6c3144e0e2c53d50fd83ca0882877c18503263f42876c653052e18c22e4c5c920a9439e1ed9022931f263cc5d50d98316063475346f58d62525c37a4e7b832239ea2e4cff30b924112869c65304ca0ac27cac3370666419a7c4cfa11f120cbc7ca50c38ce2038a734ce6921ce0f848114fef9fde3f5c0d18f809fdf067c98e4fd9853e5a6a770cee11dd206847c04f7d805600a4ad996449dc306740cd8ee09ea30f947a84edf9dbe3efa6d3cf6d030a3f624a1cf7d1b4e250a44fcd651e8d208644f88211fde40ca852d01d073541d67a381851f7d3b3e7678a070c7a287a767ca1d142e284c27b8a1e86cb0d9413982711d9d3d06259858a9cb341d472c81951e813c66238864f096938ce7198f18828f051c00550758322064c74140bf813602fa03cc61f00f138ee71d81c0a0e30c4c9914e779cee3a840c38fcc9cef062473b4f73a8d20c9a6d4d13f1b520ca275ecf7303223af2837c37f071a0e245a8506984a651a2831c5e32c8a079c8a34f4384e60382744ce8903223d0a5b8cb71064d101e4ee840711d5) (ReplayFast.packedGroup 6 0x52aca3b884d07760bfc06d96231e42029c88e45c388f20e0c32182ed2c9250549d386650fae1bfca55925d0afa056c6e780a7207911e69df8395277e190c2e1937108f206d43de8e670e2d1ef623c81b5277e170c9b88713250111e69df85c30f7a190c38b86870cf21a2c9b886ff05da52ac0cc93e3097211e40d993f31c9a3c8405397c92b2e042c68e929d1d6a3af42be883f0776112c0a082b909f6206c40b877b0f0e491c09180cf1d8636c476344798fae47e423c83bb25391ef69df85c326e20bc432186ff06f6057ca5594770a46162438993bb0cca3db417f80db135e1ef48c3815b05fe19943eb91f91a3e1a247069623014e3d8a68fc2ff0cca1f5c8fc8f210d1a029cb69948b182e5874194846330c2347c1d28c3f188e356c53b49afa95651dcae189af0d1911e606d91af2f82269c23c4f6da6e24f1a2e1d3bf0c860bb49e281b50362170c38b8f6d25324f2a7b6d3bf0c86170c38b82ed278a06d437f93f1205a399c14b8f6d26921bd29f8c2ed277e4f140da86430b861c5c9e5d4151ccd170e17693bf0b121c4ca0a92490afa056c2e153c5a77e190c37f82ed23f21f5c9e593c513724fc433296c108e230929f8c6430e2e1bfc2ca902d1cce026c14b8f6d235e1bd49f5c6672a794f169e582ed282a4f129f1c5951ccd4f2e9df871327614f1e1dd9186a78b0d1494e93c19e1a498a9dfc3830e860d8c9d89831277649fcbae53b1a4924bfc3b552b3892a302a947c5951ee144062ca923e87070e0cbc6910107364aca880c743211e191c3a1947722025d7488486f3306214ac25187b10d2544063a182ed282a5d72816c595251d0e0e1768743205a0e0caf3839b0fc140b63a1815f068a162c9d8978d1bf637fc3f0849d2ca6440481653b18b161d0c291947726de4ec4ba393bb8b2a4a029d8d8312c2a1ec4b4053a78b2a35ea9d0d3a702ca49149d08c00a74f30fc62a9345188d3f362c48713069256b47e6815903811ef664d8c57195a2de4287825b0f794c5eb549788a05b40b464d8cc7195a50142879316a7434d145fc539fa73e2a7c54a8a5f14e629248be8ab8a73f5e349cf8c3f186a2f5c6238a770dbe4cd29cfd39b191e32640a38bf8a7374e6c28781670b02210490b9127adce449a9cdcc01176a329c8be8c7ea72f1624555984315094e561859204a727199c17f96809f6f380438983489de73bcc0c28fb6a7233194b838baea70b1ad4a505373991e1b5c9c25175987e30ac9628c46a233228c8ba874f26e544068809118a70f0e94a838724a70b31a45b58bb52f365ea4b8353838dae47c48c985ff11224dea88ccc47187e5f345ce5101a2023264655911917811ef665685810f7a31d278cc5891e314dce9458ca4a24f5b845c64fcd8dfe162405e80c32b5a009c0f88fcd224d4dc6c1881032c92505272ed1ff2a8536de6db8187030a39729b3c39b062a07f41944fe19296420a6c5cd8b1fc1170e2e185749edb026c7b695e69ccf3d843898d7b9cce35ea9aed28b156d423e847909ea6a35c341a44e67832a064c7334f4ba1de3d72582cf4b03890aee582819105754d3e3609326a693199c1e84147861a4f02076c0ed028d4cf630e86250d194cd620c8e18a0bb2784475502d995a059c62b501fa03e41741f2902ca65f06749c251cd846208ec7f94add8d7a62cc002488b800a0fec4454adba39a2b741cf8adaa64f28141bc4d5d9b2251141d38d5d0eed2dc6ad18b70a63b1afcc63832aa6332d3c2b68b44a0670f8c1eb90328bf717ec2fc8086a61f0784c30436ba92a0dac139811f00654c3630e86250d21431e27f86652b6a542a855c43f089a42aa80dd7af20360f94818501f87c60f8480f4d17aca6345a7bfc4470876431a773c909292d2efe773819f177d3b9e7ea81a51dcd3c1e9868f071efd46067f1961a9f83187c31386909f73460481783d7206d3ede7e08fb907c23eda7e0c3e31f814c360cf819b1f3d33f667e94fb2b1926ae19889aaa60b43040d18fb29c5f38bc76652fb9926329497d8c6c9e133c240d08f9ea38756748e152fb8a1e5a8a1c1c383071e0e1c5a4438396ee0e0c62a52f9b08631ca97acc2b18ea05945f352e99c8e0d1289bc29b226d4b5615492cb820a4b2cb1352d1946e15b451652cba69a12a2961c5331ed1470e0cb91c2a57b065475f508f83263dd21dcc3b9211d46f68de8aa4a11f423c51f52bb8dae1b6452d52b9820a505276dc21f05dd23fe0d181a51db51eee01b87bb11fd4ade08280bea1ff43fca7c52739be229e292fd88504ea07a41924fc98c7a3f22885c6312b2a6212868c24521f938e653d925f159d37c636293ea92e3187c17448eda9aa542c34848c992e2232430c871b11da5e246f848ed92e2232430c871b1be25edc4768e3892e3232430c871b12e237c284ec6d70db22fe2847c3af075a2882464d795119141be1f083d724e61bc2433c3a51126228c3ec874f10cd413e837910a9e2b44fc0f082e504e93bfe84a859d211d3a862848507010d2d760418b5c9a2f19dc8684cdb84ca00ca5cfd0cf0b3a435247cc4ff2c025b0431382912d01232646492b291db166447c859491932324bc48d17119223b466d859521aa43740a983d707c642f482798590332165432382770e060f5c1f190bd209e0f1c33c8307258246b478a8ebb2a5606545cf8aab157e))) (q (ReplayFast.packedGroup 6 0x530c94344af8e82385c8eb8ab90b264cd454a4261802a29cc1a2856904c22af2256d4cd156d114ec028a5e84c35ff452f401587060984c54826107060bb4a3b80150cc6190ca6387410b1212b41e684530b26558c34980610611114e3a086630e02114c2ed44ad84c20e0c3a094c70b12198c00a870105da2164229c6b1235a192200ac26107061c041a2815f0cc6190ca6387410e3216241bd91f9002a06d41e685db268e1ac4053806104ea18c4231846508a62fe45d78c53192911966238bd7173a30ac5a48a770df64892229d1270fbe46ac5218b6b095e0bcc5da4015870609843a09477298e1f5ca3486430e320dec1768589282a198c0af8701068a15a442c8e1723ae1b2c358984b0b26558cb0686930c62399412a8453187e2fe400a839f068e3a3a229c45318565cdc5a48a77186a02c420c8e9088a7114c28785811076210441292170a6a1c9cbe88d1e88a731fc5b58c691802329c31f8465061a54ba130c38305da51dc13084530796198c26a901d0c3e09b413987bd01c249744bd81be88a709841c182ed0ad212b41ce83cd08a60e6c2d9939f0b264a6cb4280c31ced16ce331870105da16ac1a485ada69a0c62229c3830cc6098438085b30b261ec440482ed1296114c22e8c5b0b5a46b24a5d4ab28ee15f40ac81c101b256b44ea960109fe0a4414a961b220e17f23d8c3830b66164c331947728d2098438093210afa05640e087b1101349fc70047b18c8e56b44048471052e40ea2d9c383095a15a4323866328ee51a41e6839d04c21c04176939f0b564c842d988d50c9246b43d88e691a263cba3d8d1ad0c8e0a7c612927d1b1116ce17685ab268e1b84990897b1c7512b613083830e020bb426a84ad073616cc1a48d05221913562c9957d03861acc0ac89a70afa316c2c58d1c895b0d141c186472f1a198c130870128ee15a4a348cff095a16cc13182ff30224974a8d965309aa1ec4112913f26ce0aba3d8c6d10dc24cb42f285f308f231546558c131972143c2d086c7166d16ce2b4834519fe5e3413083830b664e7c9cd8d5a8b670bb4990857d02b206fc7be80e0895b191c33182ed0386071439f81592c5215f4013925d05fe038218cc0c322824b2ca4b84ad0c8a027c2584261870651dc4a583cb28d2198c66181b30b265a9c2d9831904da460c1778261227e0d9c1b843198706330c2c9894b079652ac0d981752d4e16cc7bd834528ee51a40bb82ed0ad20c243d882271b62101c138831903d607fc7234db18b1625822d9c66328ee51a4176921f264236c413691830d0e1a042d94db18dc2579c3318e5f1b6200c4a5e95b306ce50c42f14db18dc2487c110964513125b246d8932b0cfa1a142594db1a82a162c94e8e811c9e39bc16083371719330e1c1894b079651dca348e5f05da3184661929b2f820c244b04cc3a8ee52ac17683831296397c1e597ab18c25e24331873d068a51ec0bb817519861c042b4976904da36c47618e4719322fe464a8c93280a0d1cc5f4e479c8e321c65f89a319713b0e018864103fe18c4883847a9c8f1b14bb98899112e217c42a93cd181a2fbcc488c0e9b633dec20382250b160b9c34086311f3223ea630c3cb2d4d252e1c182ed23f21f5c4a581b5079a36c4b228c612b66579c1cd929b1fa536c62b487d723f20bb4c258db118b650542c58f6099ff326461f97fd17f1318632386630e0216ac37080a71fd5252e1c186630fae47e4bc6870105da51dc2b4946918c206cc2c995b31b6248bc67f95e70736391c11282ef0c3e2134b69872b1295391e331921f0dc24cb433e8f829b635e34b22939f1ab64e6c1cf8bf89ab72f5c1d38b9c98c351dca348e5f07061f5c8fc82ed29563184a3d97ab044a612c35a8d5b073640f26adcc612b2e1f5cc08976918b6162c2958d1d08224a94a534d1fadc2303a629c34706b1245632382ff04c63b2c15847b1abda323c64c8baf16c232543628c5304ae18f448a44af976a300410b8ca687070d141c18abf153e12bc32187b11c8e0e5438d83751a3d1ec6257864307062a7c55f834502be2aac3d88a731a970e549b68fc51a3f4e5c511c65d14911ec61d293fd1146468c43a44af87062afc1a28569157a1b145118a5e87070bb41c184af0f621bfc32187190e3659247e683490b2a030c05e866503e256523d8c4af0706356a257c383095e1ec47908a538c861bfc7ec80bb053e1624966809f0d1643fc6a584b08f63347c17694ab28ee3f6414f839b14a60c22257c38305da1ec438184af0c860e5c6d891010cca49742be81591c02334c7db86931d8e0d843189581102a07026d8c64305da52ac76144af8f621c0c1c18d1f0e86632c9d8836106be5e0c28f858b095e1b0c79c86610dcd1ec61c187b11b623c867db86489d8f06fc26881c29b631ec432186ff05da52ac6d88ec3818645049a685890052009c4dc8caf251d36c63d886ff05da07c414b8db10b1258049474db1ab5a46b433286670b2a5db23d8d4771a3e1d0c3d880572f05356e3a18f4b262e5e3268fc7430c911ec63a1839b0c925e0cb4082a50a4627dc3d844798d8a53a4a024383a8ee11e41c189afa8d24de23dec26d2ff5170e95e909e870711e417683830c861c64b2494150b8606d473345c38706190c23c871b0a461c642e1868705da5924a0a868b274e19943eb91f90dfe) (q (ReplayFast.packedGroup 6 0x85432c833d0a66173a3dbd78d068a1b143db8895187d1edebc683450d8a22543db470fa2e21c3a3dbcc47186a143c8b892588b67329c63f8419289a179c2f285b2870730fc6478ced175d087e61f8c9506b22eba10dc0190cc616ac37094a5068a086c6098347043e0f2ca7791cb06264d84b539327140a2ddcbc4815f02ee06cc39289d710821fcc9c08edb1781087e10d8c99002a00641a286e118260d1c655850f0b56198c3808c55073e1c9c0b3805d0fbe31cc8d586450e4a5b4c2c9973b245609ac7e3421b80320d1437094a50b56198c38086c50f6e0f2ca77831326c25a9c2869789264e146428b8a0502be05dc0198ec30706225c448885523b616043628c0116d659041a3863d2e92179410d821f2d9126865fc891917dd1ede1a286c52f1a1c2c00c83450dc25e343db973b073a5cf436285ab0cc61c0444b8891113a21543f98977187e5cdc5eb8b9d0da20f9c9c086ef05e22d242f286472c364854a5896c92da614142c584c522ba43448d68c2692ef44948ed87b512db059c4a5ccf32dad1ede36287b7112b1c2c362889711221f448ed870f191e30041cf9131061a5ff4298899e91271ed40b391268e1f059cb1b870e8f6f30fc623894b0f6d21d6a668c8090cf5a9cbc447b7a9ee30d2387c7091122476c0b385830b02184c355870e8f6b2ed49438c008b674b7c652421b975e2ed44d28bac82ff31545e08cbf06b2304a00cc019157e2a7c0bf821b0c86352a10dc01925d105fe00c8aab02fe0c4c55f8a9f0dae086c51885b3112243a48c9979b02be5a1c52445b3957a0ff64c2834484370064555817f153e2afc1fe83930436344c511421b992e5aa20bfc019157a2a7c55f8a7302fe219c518417f803229cc55e8a9f157e2aac95683a52206224c96288a3150a1d3c884935c803305fc10d82870436006464d817f198e16cc5bc863d071e0c4c65687b52d0e2f0c1a287430d8a2694c558c89015a27bcba385e507f6103c44a47b58032326c2d98cad0a1e331c5bc815f0b0246ac1a2860d913626122d9c019198e086c4bb8c9b02fe5aa44ef815f197632b431a86c9071a1c2444891db148624642318c890cca463a10dc01902fe005410d85b316f23b241c494c5072a41c47e28e9f17860d141798e832d721a1c75286eb2a823a322d9c01902fe086c3218c7519360e5c38c919b195a143cb5481ed072e32b41338c15068a27cc0af817502ee5a8c41e885710be277c7e281fd19762f0ca18803329c2595c2f287b71981086e00c8c75193605fc66385b316f20e3c656850f06261834b43821b178518366638b79071e31d40af96a32356226c9fa45b3803227cc0bf80150b160e4c46443fd802a162c4b6401982fe0ff400c8287872a592200cc3fd213a05fc18987030f6a5e24143801904da6144b43960108c6057c30685b31932356c65545b38c7a16cc9c18c7f0cb657941a2460d93822d82143c60d134221d46558bc10a1e095c179979b114e228c3dc91a30afe18141438187193d21d631e937b1a0a22423dad09d2d4e432c4ef96a9073a057c0d887232532228c8d18725071a4462392cc9919562dd4643460d96ee2dac592865d23e10ff684e817f06260ff41ca8fc5139e4dcc3068b6118ca473c5d7460da6e6341428787b50c1a057c1bb837304aa0e7439188a3234649c45d38b5707121c92306c8752f9646ac306865d11522c945d3872307120f74b5d49cf872a0d143218fc50626099cb5389df2d52273c1ce815f02ea05dc0f681fd28621c8c45388a310ae217c8d192fb0f6221d44e98c69176a300401994e12cae179465387b78bea0fcc67547b1991e490c63243fd82fe005484e83130b1625b4bc487b12d0e057cb4183fd19322d8464791e5283d0ff61e389c118de183432d87b723264e0c3da8c7307fa321a3dbcc6901621edc75549c196ee4e0c5b547b1a6e6268468287b1112217fc32e937b1781268664c8b6126d22eba4b6d6a72d520e4c1ce83c702be23244e089d3134225b26adc50f0b0a46ac45492b130ce2fba68fcec11d761c4c75147258cba0ebc39288a711461ee48d18d1f10ea143c98a92710c0a59ac5ab4c638a1e24649388c629a3f4e445b04d13803201941e39851297a07cc4ee4d058dae43a438f865d176a143c99b4c9f993e2244a0f8bc12f9a32aa64fc6d721d2464c64f871e98df1b5c38f87b1114632ac3a7941e87fb0ff4b5d47b7875630023d8d1f125f10986b8387b72765074e5f38c6f24662d5a0bfc7b1002a05fc62b8c3f188e143c3218d052c9216241bd83451a3e199c0e98c4f0d8e2f5c7868261114a228c455885523461fccb81857f09fe344a68fc58918ae1b5c5ce865d2f36229c3dc84d703a62d2462797752f95344e2358c349a0b05fc8ba91ab1152098662b986717ad05fe130837f068a05946008bf91e1a05fa308c6fd0c2133fe5da8baf175a059c5ba4cc38a1e602a65cc64525324e9462d494b8c7618d46159723189d1ec63d88260901317940f695e28f634e841a245b398f6443c6474383a5161c2431e8a3284c3498c1a240158ad20d141c18015153e1b4413083cb155612bc00a838304c215a41a28abd0d8a0f2c52f93cd11061d3c4c284d5ad4e28c2130c345002a2a7c36883830ad229cc1308643298e1d0438c858906f62aac5428a5f0a1e11a425783cd1492) (ReplayFast.packedGroup 6 0xb5e3d786530e42434c4ff84b284eb038413a82d698e73f2c0c28f5298d354f4bb64c6398d2318a637c1951cc531a60c981951da12f9e7308be698c716745fc4c219dfa3e5c0768ffe97cf2f9c7aa4bad83e22eb2229c3a508a5303e2ce8e049117276c4454bf99eae064474f4be783223a725dac1911d2d2ebea5e91f8975b099c3288fe31fd218c2031c10300c6525a5d3c527093214a25bac1d502fd2c963c4812a9447184c43849cf80fe02f24e0cda72d063ada4d0c59d212113de91884f71106181465848938bca104ca588a7690f311ac19d44379ef610da43ac3cb29de1ad4b9a4867a50e4844a0248618a1e25d23dbc6c529d116ceb4185b28f6b036c91747b1a02641ec78d80ed1f651d4e7a681911d291c96700836325391a8e1a386a28a6311a431f85a304ae196429844e58cca561494c84e48dd3168c32c8cd08d4f0d1c82f45258dae1492351c3a707cd1a861d783ab171510de91484368caf095c23586fb0cae1a8c35390f53005195e23586fb24b258cc41e86a1244518461d386592765180688f875c8987195c20c881310be130c882860085fb590417e899e8b9f507ca0293f516b116ce06080c32b0a009c03d8e1c8a63536cb8343838cb6059c23583828a4b1b3436c8bfc80bb059c02e44d586460ac2257c6b30a5101761cf805c80330e7c00c44ad8d8a1bb2232c1572941114e1d78c2080331b1400c438386fe440cc45938686a70e34887433f8d9a5dda19ec2f12fd909861bf96e883a7455c21a4019861a0984bfe4015803205fc54f81d30b260cf453983cb2b561d040bf8a9f0032074c19e8a7307960d14b938a5f002a2af4362852514920d1cba484d4867b297c2c9833d068a0d1c3a08643268e51bc38c8ab914920dec1ac433d94be0c3455e83452ffa1b141cf8261a2624f7429887cf133d074e00c81d3315205fc54a8a9f0032074c555846b067a2ae420c83cb068a143c37d8abd0d8a219c9768a8514be0d1c130944d0c6a12b219ec3cb068a1b44555850f0df623d42d586e11c2e2af443386c525b62a14b918ab70b424a2c44b889110f2476c185858502be0cd6993936084c3106436d87091132225c42f88252d9a0cd430041d382fe2a5454f801914e61bf41308ab90db6074c1a2833d14be2aac186850f123212bc41e883b10be4f7c37490e2867b0d1455e86c5255a2aac9768a85067a18f431a982314610cf6235850f0d8a55e444b889123b60d4c2c24261803205fc54f86e104c21d0432195f914be2924555871906f64a1c910891884c305fc55e817f153e0d1455586c508a5074e1e68a4922fa297a0bfc01902fe62a40e9421f874e1964130421b87e658320e9c17f00321d04321821b0b264d1ca3783450e320dec0e98c47259a30ac234806108c9074e44987df23560cf40e9850f17f20d1c10f41d38e82602c03092cd03a62e9a19ecca71802314c5da421b803205fc3a0821b187e30d4623846b259a45d441e87b91026217c19e8a770832195c87184bd0bca13ac688433d8e824b346158e17079a2e74b8380611691086e00c817f0e82086c5fc8c8f0e4e059c96687df23561ec210dc01902fe0d1410d87410e020cf41e695f90d620cfc28781670b0220f442092170e4e4b342d9433f98fe329c6008657259a168c634833f16d6602493d433f85fe48bcc0896532b5a44fc3d7433d97f60dfc44987b50fbe46ac4d08919068e0cfa10dc7411c2e0f341bf88930fbe46ac966821b191e059c3d8421b8e820dfc44987df235633fc96687dd0f72318c634970700c22daa0bfc019002a086c19e8cbf02fe0f2c1a285cf29de1ad4292838306f61eda292d4ef0d66164c1e595ab23c6036c8c2858b0d16149490684e68707304c65f8bc1068e0e0c3f893810c210e0e32c83a70f820e0a308d6a716ed173e6098019079632ac64c86db0cc6321c23584190cae18445e0826d0e4a20f4409885f098644142e74725990e32ac48c8c988c23195c1d382150c0221843a98383ad4e4ecc5bb417faf1a0cf462a821b197e0064655816718260c341a283830b260d1c43a817e87073264655850f0db6321c3928419107a20ec308885f104a438c3748534867b006419e86b507060decbc683cb0f6f4d8cbc44383802a0cf400c87b70706164c1e5821b2d4e32e444a4977ae8e483462d48958b1651c21c1c0190f6e0f2c1a286c504361c2c44c889710aa0e0c64a8bf9068e590497e85e519261904ae585c125be0fec0f68c6519aa5a9c5b047b5994e300463f87b5176a106432b82152d121f723dbc019068a1b14385889710aa224410d87b70b26198c44a8a7717ae5cdcb2092fd0bca313c96f94a70b1630ac1cd84e52db62d2244ac593224a224c43ac0db23c60f342c5922f0736426a3dbc3450d8a086c3858891224a0e0c61f8c8f0e4e2fe22d9c85f181e2fbc5f385a30cae1804b58820930222cd219ec019067a0f2c4338019067a0d1436294ef04360e0c6478c9517f231ecbb98347112e224442a91db25fa4964649850d2f010e0e36283832ee6225c448885523b624644d08c6319060d1cb2092fd10e90e0e6538c0118fe10641a3944d0b6617942f3858b194a1904ae585c12656422c191906a867b006410d978d068a1b145fd87b72e765cf41ce8383280a226444b889110be1f4442a89772e6e29dc5eb8b9d0de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a674c1bf0736162cbc249c189b605fc11b81090c92030cb1382ed19d22702735cb7509b739ac26d81091e6639c611b86489cd7136c11b81091ce23c3432444db89b6166c11b8edb0c912e960b08ba489b739ac7648715072a08dc08486492b0a04bc0608fd901865c14014802700f601f42cd83d3287e04dc8b584db1fde002a26cc4d91d6d3b266288e6a9d6f199426895f30d253ace2ac855126c139ae738810907360c4c2cc8e6b046e192425587209ce3162c735c2372f052e961a2841b25ea4a24931846926b508de11b8ba50b221b8c0be851526c12e965d2839516ea05f25d2ce6b02120e6c2c58b7506d25d5a11bc109046e2e949669682974b08dc1ca8ec9036a461c0ea841ba7820d1211bcec91cd604241cd858b062608dc2558721174a165211bc10907360da41898e6b0b163b240d781b3033211f4b0085950a5e153c29e929f1c56127c7268eb71d6639c411b843d09f2206c3fa87870836004c0964ec99cd605f41ca83690ec139ae70781092eba60c4af3943f0ed5383e0da93769a9714f42be4cd79f120cc46a54bcf86623eba5dcc6650b29114e229817e920b103c3e347618b1658042cd470f8c8a48643184521ac4a10d422a8fc085a718bc313862d0b364f3c2cc42a182124d3403d806b00fe189c30f862d2b2a18bc2be95a11e56465429e428f8c3e39aa0f9c5471d9504261cc81090e861c0433182a103e60a5c77441f385420e6408487430cc6191c1c9872b1f061c0446a828f0c62162c238847508e607cc2c897e1182e1b0c4eb851903fa59949b390d305a65f54ba041f388e611d42908315182e36dc02781f30de50a3e150839902121d0c331864707261cac7c1870111aa18bc132828f04c609a42c5870f0b225f844eb86c319ae0c5c2028407096614a43b08ecb2e811c3e29083170e1e1bcc6db470f809e4d5426e84068a431b0ca5f85212e8e165a379c31715b619340288adf080d0a861cc81090e86198c32383930e563e0c150829f1f7a23541ee8daa85430e6408487430cc6191c1c9872b1f063802084c10905560a7c14b82a10e023c6c74842a18e1e066437982a10732042414f858b0956127405c84a7198e241494f85470a7a150c18a8317063a3dac475804f001524161cc86f302120a5c155829f120a1652387c2a10732042414f8ec88de70a841cc8109053e0e4c0be858b036a515c25586f3225614a435d853d1c1e372a35dc15b28ee0d32150c109053e5e0c15081b52d49114e17696ee85433d2cbc141098e1e0a3c15082992eba04241c983990c92162c3808663060e114c08d868d0d760ca2387d75d02121c041c983990cc640e42c58495093e0a4c3878648974b163c5ba47218a7a4a7a387c72103022dec18b94470a8a56a40ad83288213042432444538cf60ece24a858a8213042417f839307320dec0be81b5230e114c5e783b328f22ee4362870f17491aee31897c90932008c5bd8461107d046e35d811b2f910426324864707323d2c0da81b32eba162c08492930b2a3cdc31382b106461daa79bc51507265a0424f85292d02141c32385450af65b4c79b8d669e970e4c0be4f338c86198c78697049e4f3874b824ee9a92e162a429d1cd10a506960d2819f1dd13c8632287031e721a4c13392ca9e37198c79c4f0d8cc619149658fc30d253bf62a198289db719143328fc325253b4634996810c8a5a0a58dc7032d2e4ae413384a895df1b34a0d4aeb95de15b45754af395e61b4c36c8b1a95e72bbc3668af29d9749744bd4ec98b364a4c2c54ec7a52a1c2c44891db0b065e1a75dc7030f7a1a043184ea5894a125463f4e53898e302a4d5c9ab1ca53a7e33a867d18fd3a760148021004e09a46574e97a08641fa64cd14919313a562288e769d23191c33196a1020a544a747c74319e53a368048f951f413a0e395872f1f053a0633c8e6499e73d2c8778cf29cef129ca134e6f848e43f2736c69528fe1a4a735c1e5044115262a4937c9cb7112c2248e5a9cc73f042e998289cc349942c54e478b2e57ec2cd4e3bae8e11c490692389c3b198c332859a9c37275c6764e0595ba525a482d2931cba24142c58029004e34d44588cae920b4a4494980bc85470a8c08189052d424e347f64db1a42a116cba349ed93da0de23fec7fd02ee00ca6d3c6cd29b21bc26bcc1911ec9356ea2396d48cdb53f432444318cda10c26a5c3371ff92b961e3826d24590dc657283709a7b099c9a64d13ab5a4a4c9f58f389a1b5854682ce6b0fc133fe28a939d0abd33ce0c48f3299db103c2944ceb9eea3f7c0c6909e99d31674be38fda998f34f40c28d7887e70aacaca89ff07e600ca163c65d058d2dfe59d8b4f164e085c5bf4cbfa53245ca658d5630a16115c29442219962088265dc61f24ed32c640182288017386c75890750016369a655c6ff03e2040c6554cad8dfe040cb4d81f1235932ae03196a09933190c37f8c98994f1454295449b89363e6264fcf271cda3e4264dd31b2dba08a264cc677192f04146864c958cee4b2a649d22f269a48b2647c3e520492e4e22983b328f22e4c0018ba4976b2ed47a74c21a0ae30848124c87865e3e1a641cfff204a0af477e4c81889a111484349a19342425a63fc7032ea931ee002902712ae064467449ff852e0aac31847af8a3a0c6c08f4549937214f229fc5490a7d) (ReplayFast.packedGroup 6 0x31e00580c70212048c331974f0b1619140678baf1dba0b4cb539163222e1ef4c30862f12090b4e76e8701014e060408d959729c60c9ca348ced174e0a74c3040cf8246042406380ce84530d3473440cf8e02198c005974f0b1619140538baf019e5a9c9bc9163222e18bcbf3824b040e16fc2078db10b2e14840ba88eb00da0d32067c7010cc6162c32280a700160604b698e830236538c3878cbb064e092ca3480ce8247031c00581231dba08a49bc82bba2c650fc3de42298016031c0918d050e861a2c5f38edd0cf2190c426841b02360c9ca348c6282470754114800b1a0a1d0c37f80c7024621345d7817f08360c4c9bc916302ea445c0bb854f04960d34317820700da00cc4fc8c708453002c06381090246432c32397b91fc60ab41008269040a1f5c08d8181064e34143a1945528d250945bd4123801621340af89cd01da05f42cc859b062e538c08e94472d4e4de48b196770a7a153ca1886cb287e4c24b57896b1cb213ac27f82bb12f214a435083c307f611a42c1883d2356202c4549339090d04260058fd281db05f4a059162818f06d44e6800b1fa605f470e965d06264de41b791170496031c66f80ed30c219044be86310216511c39b834d287e5154a34859927d21d840a088150a5e153c25c87191c9a2f9c3438e5b18c613ec40d877b105e048c2b98c6f17f103b60da89cd05fe191c4be94470e6e0f52063c24b036a05f41b789cd00165ee4103864112fa18c4a238737287e51541ea956d102a0ba466c9836801703b400580c70452294c08442bfb1aa0bba084c395032e334a063c0ed001618ac35f822930ca042414f98310176429401381bb018d0426005822930ca03b408480510d7e12c474c83290b16055c7504229801603b456e81f38c4218640f941098d621af435f86b705a64fcc6a640ed80161ac415f80ed021207c43a094c710b2383c669812f28aa3842084c0ed057e002c3158109049e08a41ab84b1053e60c4081839b06120f248524357801608a4358868b24de383c6698335853e04ba114d505306222c2084c0ed001618842d486190b5604242f486908213002c076810911aa0d0415f862b0d7e16a42d5837b04520e4c1bc815f2d2e54142c584ff15ba15a40ad95a90b22075494a834506ae501436288971d8e215423586992f263292114c00b01da0424191862b0c320e6c15889b9094e3422084c6210c32042434740ed80161afc218800b057e0cd43a088d50c421afc2d486190b5e03b434882290726136e68c832887b301c4a1542298d7e258489584b081db0afc19a874111aa002c11b8011000a188431586bf0b561a1426d80ed07260de409792e70b160bac23e84ff111621fc4ab8e031baa0f646dc40ed846e004431586190b560e6c076859313b6162c23e84a7056244fc6ca8c7a81db05f4114981119a655344c78adb1ba235246ce8db501da341a26dc335057e1d0446a8960845316ac2d792a9045213449ec44b1800a0fec31486191e810cd600586bf066a10c6c328328866b632c00542bf801600141fd86290c320afc19a87430d161c4c2588fd92a090cd669d8185032235dcc188cf485a733bc6b642bf8016632c3a18713137108de0a281511a89065e0d7817c82135df434940cf8d6651c429480cd893e162a054c6631cd9002e084800b0dfe48d2005c0cd009e02a40058109019e1cac39981970e260e6c1898334832f0424066958501523802067c109019a5614054800b1f6e1d0a066c0cd001614540678313072a221a067c0cd0152002c084839b0e261c440678237032e4df42a491890a860c5418b83d1221a199c03597052b2a101a11bc5150e5e26dcb829595062a0c5c4c684052e3245020cbc59b192a3c9c70e851b1cba5804aca8c1705a5033e0058109073602a47db40cd8152002c0668313072a23543a18663203a1cac9ff862f26c24c9c037805100a601acbf085971d76193449091ff1a122082066cb75001604241cd87410b3102a6054800b0a2a033406781b50e220e543898549063a046c33c8960819f002c0548515019d02a600580a9014206cc40f80cfa3820336084839b0e861cac73f40a981520e5400587111d0603343898109019e579c1768526819f02a41ca800b0e223a0c06687130a4e02a41ca800b0e221c4c084817d036a0664176947727e63a0c0668e4f253a011c68e857d0282056c3a989610d0e1a2c33c83091d7a393475a80a7057208fc22581810b2a042c25c80cf1dd61dc43bd8787024626aa066c11d17725f22054cb7502120e6c00587430e564d84a23836920b2165cb4880a9252e05ec25c8e532c0260a465790171d3e02242c586410d02065c7268e4f0e4a3af4744852d1d6a38f402382bf019a112c11e8f2b0ee205043ad400b821208dc00595850c910a861cd90a506265a1c7a1400b89b608dc084800b03760a8475985590aa21b0c18e839b259a19247ec876a8543002c11b810905424b3432480c10186009c03d813a8543136c0dd8051046e04241cd90a508622814bc186490cda148c15044e382b2269cad484e28863042426d81bb046e16cc324400b9ce239ac0058109259a14541cd93610a8a53f2005c4db001616444e0400b846e136c0df8199021239ac2c78ce9072a5e0c324871501823f6406196272e0a00ac014807f00fa50fc8b583d10862)) (q (ReplayFast.packedGroup 6 0x1c4c34284b1016a16a42d783c2816b1afc896832880270534009868b029a004c05a82be866b2b740f9c10703e50afe0838add08ba20fc2df414d802602d40a6823783e24c720a6c013016a16a42d78d29286612c2091c6bf0b5216bca9d9433065502d600980b50246053470792e703e2619435f83290026041c310862b057e5aba0f9c45d107d05360918013016a0cd408386b10c4218a435e86bf0d6e2b742c4925b2ac627a42a384e28247004c05a810730ca1afc2c5850715ba20fc1944109800a0fec31586bf214a3a643368e0c816b02d4310861902121c4c3464109816a004c08484b10c4218ac30c98310d1a2354852410980260a7c25840b580260226c678adc8027004c05a861903e218842d486a10d22011404440b580261c4cc6540458d7e188a009c0130d7e0c9c56e8013008a188430c815b24ba02d4218824b2a9502d630c86210d2218ac2d482af011304bc26a404580262b742d485ab08c256646e7401395ba543c0848e270016001401e85ab1a0201140448d0927e6383c23e8011046e548c05a913f1b2a4c4c4ab80131baa053469640b5846e048c7a4408995ba0424022950f1c4e002c002803d0d62188435e86bf0d6e1864c3b869103e6148400882372a4627544f4808924b61dd423e8757248202d44ec440380ae1a42022c00b1a02543c310862b0c32056c191804511aa1d0c92e869103e615f4c6a80112b7216446ca82e71cee162c969845308fa05f420685ad08065e5a084cadd08c2462c2d485ab2b3207cc126822b2a1e632c0848e0f09b5042635f86bd0c5618642d7811f0212398415846a183e21afc2d485af1a320caa336c24f0d621af435f86b7289650b44f4462388620c9a30dd541064917a681a8a1f07022832211c385084516fe6fd83e11bbd09fe7fd80050b5237ec7228cf504fe364a2d6c14b028a346a2a4ce3f1b8238947288d368a430a9409744db89b6342423e8f4889b7052c26d451b821604ea26dc1511a49135666e83e3000a16a46718d831aea37da243c59707961652229c62b0c3213548524431800a0fec30c85af0496588a20dc1bb27c9048e09198b5046a35fa1e1c2a51a310a8e12683248307359c1b89296824762d46d6411d809601246a141098d7e16a42d784da819f0aa488540638016031c06780630626047408481bb06e504767598ae880c7002c067974f0cc61c040638197069204242c880511e5e018c2c58645292e565476594fd0d82275c0f0832a82135d3c1a486630e02014446e8f2f064e0c5418b813715be01ec73085ac819f031c06781af00160f0c08480c7019e06bc005811d1e5e018c30b86790e323a3a08ec0c7019e06bc005811d2c923a3a08ec00b018e033c0d78109023a15642a88ef3287e568c8d696110185047600580c7019e06bc7798157270a39ea084c0c7019e06bc0058348819f031c00580cf0e0623749bc40cf818e002c06781090786002c06380cf11ba0cb41938317026e01ec09180c305360472091c00b018e2374193831715be033c0848f2f293e129c24e98290b35047600580c7019e042446e8ef2821304540c140cf82fa0d22063c00b018e0424331811d0246033c18996a906ee0dcc991809d0e6653e47904123818e042408e800b0cc61c0409180631e5d048e063810900165d3c08e859105461c040918f232b0a594c24e8f2e8247042438080c70cc6002cba7811d0b220a8c322974102461a4a151c6630e0256b48d6858b2e82041422940cf818e042408e800b2e9e198c380949f019e040c03191ad0c8a5654a7c82ff05461b8ca5f83cf062a1bcc326903520fd033e067843102121c04063949f023a002cba78663083619143498733287e1934649903515b631ca20dc0cf02121c0406386630835033e21881090e02031ca4f811d00165d3c3318e690e66193481a8e970b161274a4b8fc1090e594cbeb96df019d121e7378adb184110c608487010cc6031c005811d02470b4c797411d8016198c08e8b1b02461cac39993612d4e458caf3806b1409048e18986631da22554195411d8136198c38096d51ab6538c39589551da25a5c8a88d0e8213031c0058109023a1c0c18996a906ee4c8c313809d259653e465d96490e850476084800b0786042421880c70246018c332811d0cce121a27dc29b09e9121ea9e95248863048c08e8109018e002c21886452c92129c3a186931976199c68995248863047408480c7001656b40df83d10cce46b4a1f8ef2883750fc8d640638206018c8d6411d8212031c005811d0e060c4cb548377293e189c31792cb0b32166c2a79828823b0424005811d07871bfc747411d8212031c005949f07a619345798f3d023a59240ea8ba486af00acae342d3820a129c8d641238212002c797411d8e8640d48414109818e002c04d811d062604240da817506e2432c461861f0c4e34f4b4b96190d2201ac00594bd06261c0c4eb840726c2153c2e986e68213031c08e800b222e25549bc87032b620c4c04d881f024658542cc859b1c3a1c8445b854f1252042208ec0c700165b54a718955018e026c00582d30fae5b54011903d023a0c5cb0a83570dfe186c311988086af026c00583572c925b621abc58b0e864a4ca7e853d0b290b4e00597950e86423a091c5271a3a056c6a540c78016031c1a44109ab9a1a42067c1d51b8d) (q (ReplayFast.packedGroup 6 0x29446054cdd99ba2946a7985910dc65eaca79887d29e60e742c886e3147e28f418691350e82293c5288ce9a7ba5ff428a8ce38f9e15a4bd0899e99bb1d046054cdb8a1e385266cc6c1064d334e33c86308307060c7e04cbfa57636ec5544caf8c8a27242da414d84e20534103911688675c9cadc8432994b09a466d44a19d9a067479840ef8942124c318400f81de12ec0074c4d8382070c1e680e0961b1b14a754403961a29f42018c4c815349240544c9ba5de3c0264cca7d073e29a223bc66508ed195e32d8656992f0a741954c958c8e1a8230dd6b930c2186a649c15f26b531fe4f0986f00652d5631e863b16a931eec30911698e3029431845ad8b5a29aa56dc66315b65eca637c37b0e31318e5388ab100062972612c15f26bd30866868cf2981729445228a3f226a28f4c028a4697f32874509801914152f9e8cf960c97731454b8f4baf8f7a19ea5d2c13100652dfe093899e800b001475244d9800a13625b8c0051d652c6e0028c989603001474e42d3800a0b4a574c005192d046e002811a8e1f00143874add800a38ea56dc0051d21031e00280c6957700149c249ff800a4aca4fdc0051d0127de0028eba80c7001403143f3800a0fca4fac00518fd14fe002853e84eb001413a49ed800a27fa232c00508c927a60028ec28633001418c49db800a3b9a4ecc00516e127560028d1691f3001447c49c9800a43fa4e2c0052471270e0028fec9383001496549bb800a302a4dcc005238926de00292d49357001494140cf800a033a4cac0051e71263e0028c24931b001473f497d800a5a824bcc005225125ae0028e6492ab0014b824929800a5282490c0051fd524160028ff6855300141544293800a0a4a46ec0052da519a6002866891870014bd642dd800a0b7245fc0052f9122c60028d0e911b001446e42a7800a0a9a445c005117d221e002899490ff0014c28429d800a0a723b9c0050ee521ee00289b6907f00148d6482f800a3f0a410c00526c9207e00296be902b0014657480d800a46da3fec0052ec900b6002802c814f00140534775800a52723b1c0052ca51d8600292c08ea70014b00472f800a4d82390c0052b291c560029580859f00141674711800a56c237ac005288d1bce00295a28cf7001433d4553800a154a361c005297d046600281188d7f0014a4f46bd800a51b235bc005292d12a600284a88d6300144fa46af800a45ba2a7c0050a9d14f6002853c8d4300148aa466d800a25f2318c0050c6118ae00286c28c53057cb7d462382c61d72310c3b714cd18660ff89f68bc3507c5bf45cd862627b21f5c3eb083d16fe4408d0a8b5f0ebca6445ad94ae059454545ab876e36122d4c6cd0db229922a4c409040d1486533837b2e05138e17986a314d1136e31e863b14511356a5e87fc89631b3c1a585eb0ddd126e4cf8e7d2799114e36686c521f6598a05ac64704ce02d2218d1372c350ea61d4899e884308242f0440382c62c02106c20d0b990f7e8d9840c81ff489c00280ff1f690f661d28a54878735e475643659e023b141ef8ef8844320341104335901a326a0e9d0e503a50b2e8638694858b4a648e142bfafde59ca147c2cb051d0ac60c3932e84ff0e041624237813e126a0f8c4451efd060e146930e81eb011c07a414d86d20d920a4d2c713f5048e3698148823b199c4464109a35e071205ac7030ec502260278f5880af1abc37a4045887e1082009cc5f0689001600289b8802304340d09416800b0014036806b004201c4044801303e201142be8589228248ec02b858f2ac60042022c01303e20014044806b0042450402b804480270014009808987b2015402886b10d7a16a42d592c729563c4c4e489c3138a179c71f401381120014010801304fa015a044c0050b5216ac489890b11fa240c02286c526ae1b3c2f3856929d1015e002806d00d601bc038862b0d7e002c0c18d60808b2aec1ec805500a216a42d588e9121623f448185e7249d004e00283d90c421864008800b02461a42008c04f00aa37741ec85a90b56242c47e890311ce179c68a4005800a004c11b80050022004c022868b096101160448e1315ba07ccc6d827e80270014c3286bf06520014022801300220224310861900ae1c4c19a868c80af022435886210212416439f87431c81011600298650d7e0ca4002833503e212c4008c0050b5216bca198d29000a040c2d485af2866004c35886210d7e186414f812f01121a34389874307360ca49e996ae800b18ac2d48619016a001400882b3008a1352008c005016a188430c8011008a07c42014011800a02d4310862b0c320abc0978690800b02d4c6587130c321884009869100ae1ac43a197ab000a41640a640058d62004cc6587130e865eac05a82b106461864310869100ae0044002803d0b5616bc1c98201057e2b7422e83c32e3a06b40d8957b0b1621fc7588cbf023a11f4713875712ae31ec4dd9026878716a42d583c32a064aac0e795488787540c2d485ab03aa07241a28b110bce2c3a15fd8cb0e2602d415883230c32188434880570022001401e8cd30b162b7423e92151d42540c445814102b2111c43d89572a4634b44dd87568563632c38986190c4202d4009869100ae18ac15886b10e860e6cbd58363029b334c2c592151116152205ac5a90b5602d412685fd08c22b7205acd293196) (ReplayFast.packedGroup 6 0x772021c14528a100260ef95c8800f07340038fbf036a414a003c007010a002401ac4a720a1002601a8ef701d6001c042904708fa08ac82884ab207e110c0048f46806b010c0038085006a0d0403e8dcb2b0a194c09c80f52a7a137c4c78e688273127482840f580860d046e586bd05c61daa003c0430682001c3b580bf837a414a003cef7000e3a2c042847d006a010c1158081033205441588765027212e427890470c8a200c8b4903f088e111482a904d12b2414a042c035008601f404281991b9602fc0038ef701ea142c25184b91d1656dc16c876e81eb03ac0a8815f045601f40429047087603d415284b928521dc43ad80391e8d03d674592a101e90a9606180bd005610bc29782a51f1e155c82942a581d60444a93878907c2518481782a51fc9128ea1384cd107d10ee2218449207e4afc82640bf806a33dc82395ad1d1608ac82981b9017d0b667a3810f290d02fe7c782d92bad00d61158043208a128c7df80bf1d1641440268035087e10ea01ac0f1006e05448fd877d006a3d1a05fd051017e162c05f807d0f92030a21dc43b209a148c81f44a3a0a606d40e6c04306821daa05fd051017e3a2c23e9045008608ac0a880f1039a411c24f8957207d0736822804d033210f409c948d1f7e491c0e695b70583156c77b41cd8ab609e205fc47d208a010c25384ab208e40fc0a880f90456255a021d023017e411c07c825300860b0403e8085010227447f9804b04560734a0a889f1f7d0736811824b04a6010c8289055039a12acc3e41cda046094c02182c104963f9401d807d010a02044e88ff3009602fc82380f90456345c3ab87a32ad502fe0218085017e39dc82840bfa046010c16581990972092c129903f05823f9401d807d010a02044e88ff30096415411592930cca542405f81cd281e3efc77b94290ee21fd43ad9589028a054c8228f8f134e4132165cdd90cca128a160d0550896111c2209047207e41146ec83ef0595010e811824b1fca00ec03e8085010227447f9804b04a6415474580431a2e414c0dd81b5037a3e3c7df8ef70582112c22684470882411c826903f208a150c07342c181e208ac03e80850e9a575c09c9247208e11f472184b90a150776a408f4680873a2c1258fe5007601f4042808113a23fcc0ee82530456066481b80431dee13f41608f8e89fb0664115807d010a02044e8825304963f947f981dd00763a2c81b80431dee03c482a814509fa4134a0487890f3a16ee7df855b8366414a27ec08501023d1c2ba89b089a33bdc160c1b920a5010e0788ff30096415404582c12b221dc43d694a304320cdc2e285c91f1e010c82681532ca10db626887728473117c6c6422d847e1e6a0e6c0f101d63a2ca078ef6827f1bd4b6a40e789964caa006cdcb033204fc77181cd027e3b8c7c790531dbe4b9c82382d9033202840739113039e0db47458e0f2822467c0858f47045a08e482a95110efa13f423e8483207e564c006422d827e3b7c7718f8f20a650447a3810b03324b9c82382d90142039cacf400d847241541158e8b1fca00fc116800d1fe616c416f8ff129a908e611c82331fca34847f9436d827e344c77142d9889210f4221904d208a40fc26e8543265504fe09f9052839b1afc2ba413f8332346c09f9075282615d209fc1cf1a32413409f852f0aae41147a38039042210fc0268d17039a156a108c0f901e203ac8238e8b2a2e3bda0e6c199027e15442ac81cd1f7e372c11585d12046214c11f821103be415431582230ed60db416c881f118618742dd89d905525ee22e8cd1b11e5073668c813f0aae41142ac852f1a3606640ce819f1dee40dc98085d11e8e413421f804d1a4a07346b24d25a09a10fc087956e8ba3408c1158853047e08440ef822505be41542e894b8827f346c0cc813e9a3734648268199004e042c08a90751f7e06740cf8ef7206e039c69284d109ba411c822859d009a346c9f2813d1e8e413403d80dd05be214cac54d1ba09a11247a3810b1a35349608a8fbf033a3bdc83a8f470216009c68c904d0332037c03d8101208e1674224813d1a3714bcab74d198332239482940e781ce03e406f84d1208d345e0a58f469a2b1afc77b4d138332372c35f44a39b960414251883e825f09f40978e77100b191c58044fd900a13f2687c23301e934366d08f6e846308c411990789a13190c3fe4c6b95162fa468488a30fb21c9c6354d09b0ce2fa2683d0d500164252680c6d9278533d61ea89bd05d133be32284710cca4a4c39089c329f1337691f93771af513ee08184fa8f3b044419b812a81eb022c02380f1006e03d43ce4c71814e05ea633d2ab1d9d046608c9164850b18f4975964305091ede3db898498cb01449534be39cf2067c7564b59823204fa5a9c51510f52a062c8801494a3118c43f4a4f8dfa45da1c1c58f0b220d3c001928924c62fbc1c18012949b2d6c5ac8b2d00322d02523c671079a2f8c5238c66949731940ea8a8090cf0e044334a47873e291a524c5f32d89291e1c086c5068e1b4cb7c830d27ba2d4c3e787ed04c6483c19c4a45a6aa31c40724a3f913a1fcc44c87b9050a4c2c1f34a3d949e21ac51f8003147929061c092dd0afd21ae5238a4f14922944522856d19ba28f436f8a3f061a44d42878cef259a290443592c50b42168c41d8a4b149a20942f9921c99df)))) (q (q (ReplayFast.packedGroup 6 0x61c057935e830f2afc1bd87131072355c539415b8e8201741a2817d02be2aac55f86cd1aa21624542846902b64d6a0b9c6ff0c8620520adc3c114bd05461ca942282333f3c0c98f3081eb072402e40cb823215349c7408db1361c2202eca17011a2c5c02e8ad9071203d41a28aed068e1b4c0a88afb02b62c544c286c51132225cba4885515c61bbc1e485e528f62c442f38b0f2bc6572c96f80ca82b7054457d808d162e03d402e8ad9142e1d04966934723ea2c2c5818b1115c61bec298415195da023458b80f5068a017456c8a1724f61f7c90b91ab113a261458a8741259a53745858b0319862c1a07ac063142d01760468b17142e0d1458581510dc62bb4583850f01ea2bec00c805d162a176458140f5811a2c5c0a880f50e5a5a9a07ad3f701e905465858a1700c60d14323808d162e198c38085db0e721cfc58a839d0d8a0e34a0288971122227442a91250fe62bb4393970315f61a2c1338ae907265ee207acb15142e018c1a286c52ee622743f9889710aa0e340468b170cc6475c1ce8aed068e59041f385e506790236046834501ea392c57d40f593be2c3c1338703068a191c38e893315da03d458a946327ee0e5c2c483471606466cb2e81ed04262c44330815105fe4f6c4cb8ae90e42586c4eb85d50e5d05461ea96a681eb03d457197f3239103d650b838d0e3a4a2c44c88570e0a0e4c3a1966e811b285c56c8345011a2c541c786c525d62244874986715d902361a28a1700c603d450b808d15f624cc1ca891720e235ea07ac08d15f62b6450b83890d9a2c3c31c80f515c6095c179979b21d6229c1a08313072a279a07ac08d15f6190c333839510425974a718b7d26f1032e1fd81ed19aa2c0a046ce4b0689021600a8a16806b26dc30e897c80232124090400d85be077c98d4007a0a200d48268f47001a411c0468e8b01e207340038523207e110c24188b31032414c07a8597097213e2006c0851f7e00d48268007001a519c7c7400d806a41340088e69001a11740e68f47017f056c4d84011806a41347a3845d039a00344d8905100220734003800d010a3efc50784a5006a413422e808d1d16372c03d815b0ed60d8c05f8ef701421dcc26982dd01b900460428fbf00223bdc9739052802302147df8035209a00447c793f320a500460468e8b011600d482690511e8e13ac07881cd001a37246e2852300225114144903f0eee18fc2409247019625fc911848a817f387c7d6408d800e372c35f90511dee02147df8035209a58548239053011a001c25c960904f102360428fbf2c2a411c01a904d000e00340e690530a4640fc22193f31f1e05f47a380eb1422023429785431ed24112046c59905da19bca0a880d2bcd02160038dcb010a03c40758150810b414c0af90751e8e043c006941729021ddc92387830f1e1df43b48039000e372c042904701ea02fc046809102a3345474540bf806a41340038d17001a02fc77b859709ba41144a78151008623947c7415184560d0ca34902281eb00d4826800d0a5e151c10740bf806a413400680072a02032c82284b92c1102168288035209a00340038dcb1b8a13ac22e859f06da212c4238ef723461f6404880cb130205c40b984b924b20e844cd8e770d561f341408e8a806b00d40e68007001a287201ac035039a414c0068007142e22e42b6856f14263d1c4278f8f042202147df8b71032d02166b295bf1cd100d67a381cd20a600340038a17117228742b6856f142614544278f8f0ab200d4a408fbf131a05f201ac0351d1603c401b9053000e345c6e5877d23f60d2c4469022806b07342b4800d000e285c50e859d0ada411c50982cb253d001e07a8ef70b7603d477b80071d1602143c882a51f1e0664088808d030e05c482981bd206e0e7c6c88f46800f001c8268035208e16740a8403581ea3bdc05f8007209a0a947c78533208a00d467b4151841602fe07a8ef72b5a001c82682a51f1e066405f8fbf181e00d482340bf81ea0b02042c2a51f1e06643c281510f0a02fc81b82a51f1e06a419b8ff3010a1e64003904d028a03d477b81991b9614bc2999053208a1374a9e82db05c2077482380f90b3a05fc0ed41dd895233da0d4c2a51f1e03d477b8199008616ea042ce8b0f0a0a947c780f51dee06642ba9053036606f47df9037008602341cf81a9010a1e4a003c0f51dee414c0de82a51f1e06cc7df8111033205140ee87850256439c003946883bb1de407a8ef720a606cc0ee8fbe817f03d405f8ef6854b134407ac2a50a5e3d1c0e6819901ea083e4278f8e81eb083c07a8fbf000e06b4158d4690ed50a9610780f51f7e0a9472f8f8e854b03d47df9053036a083c7a38127039a001c0cc8d9128d2439a107c0f51f7e414410790472c2a3a2c82981b5206e06bc7c781cd033235747a3420fa09a073407581990b3a11246eb820b8a5e00520e6cf47032640bc005905282a322147a3413983aa14bc0bf40f581ea02440af81991e8e41d408781391f1e07743bb878f20a605c40dd875482733d1c087815f20ea02440758199010a1dc43c980cb02e204e4aed8784827303d412e865f02be031409381bf073a043c0a58039012203ac0238199229e010c36f830d29021df409c917f2cfa1efc1f08e36827314bc25c820b041e47ec3a58439082a0fa4217904481eb26043b880858ef6) (q (ReplayFast.packedGroup 6 0x4bcc13042db97b62e3c5fe8be9180e299412e8d68850b07945c881e70dc61b2c142859303ca2ffc5f58c2301a62f740cc8c1305b615b44128c0904c34b1442091f7242e09846c88f78850b07943718bff17d61cb416d882503ca1b8c5ff80d317ba1b2c2c9819905c21f7c8d5828485c3308c5ff8c130ada0e84604826123ee36447b242db97d620ec142d2c51811079e049859303ca19bc38091cb2afa176c609839d17ba2e446119897183e2fac37e825d0b4619640f38c190d8e179c31b82850ebe11a4604428590ba21542e592310dda104c5ff856926fd079e5c88beb17ba0a140f3862b0c822e445ee825d13160c5418b881502522cf41be863f0f9a1f743748c08825304a49b741e797ba14540f3428586161b0c0f3cbff181211a44388841242e098453340938cde1b8404986410be6177ca1885c08127164c9a3874103ca079c5f58c1318461b8460c85a10d8e302404984250bee10b49f385152b06157434281591979024e0f28bff258a024c41d830b05c5079e2c993470e8207942798bff18b610a4209929901b2304c61194a5182e5c8c60c8c09178a2074363888105c107962c9870503ca034c14281e7170a2e3c1c086c5171a0b6c5c38c5b2de2104c5c48825178a2e2a16dc2850e0a07940f38b8901a62e141c08d231715079e142870501a60f3406d91e3245e079c5e38bfd17d2348c60341e7850a005438283cd01b648bc2c9946f2e7a1b848f1828501a619bc0f38bd305fa291c19e889b17ee183c52d41e781b648bc0f383810d8a036c917833d112e224444d882510aa476c3a8923105b61794917833d11321ee45998c0516aa096c2f38c032bc65c4c89f868b05c9079e595838b03ce2f5219ec6c525d643c45964285ae361c140f280d3170a5c6c5c786c5070256e41ce895d0dc61c046aa8891224a1b0c1858c1b06aa108c12a89b91639079606981e5050a2f542c986e30a2a4b1cadc839d0cde1c04361830b062e306c60386c507020234319863b0c7a18c45f28b3323ce3292142c33d17b60d0414294048683164c5ed86e30cde1c0444b88551132217c3628515258e0ae4361815b183629dc32c94e50bca179c5ec864125be18c45e882550c761ba219ed5b9073a097437187010702339c0b38a65280a2244892835506161b0a0f2c0d3050a079217ec38117a50b6e2b68bc510e2167c209846309d6471a0f3cbdb17a65014691889717a22094c4c8c5a83cb0b6c06981e503aa29520f2c2db03ca164c15c866f0e02339c0b38a6514b61b14a0286d10ada2184691850f112e11e41858a4114ae21542f282e108c625dc65c89c32429079616d80d303ca079a142c381071a29520f3cc0717aa2fdc60286c517f609741c0856d08f217942f38c03050a529c59941e585b6034c5ea8bf70702301c36281e50bca17cc91897dd180507962c98c0701a62f541c0947b073a1b84936820903ca079c31986472c3e55e459980c511320bcc3e082c283cf0b6c2c980d305722f540f286e124da50c460386c507022fdca3d866f0b821a4460191672516079c44b82e390aa0b820f2c2b90b2607949a342e18dc21b442b692310de217941a0926d05bb50c419442db81a60d143628bd704ba0e8452f82d9929230020f2c6e10b261c04342867f24da52c421484c5099e26ec0f290fd010224a40e086f50cd10a161c582f30f6e202414242818cb20a020a3c39f028d0a26238828885971b1c56242c1982e18aa152c65304ca18c2144c6530c610a0636e82151d3509e603b86c284272ac4a8a8aa481a719bcba6801503aa084c0698a3c84270a2414040d38cde5d342c983cb04260a24b5384db0b160ae406990330e1a22448ed90bd074e297452d92c514ad034e1448593079656ac2c5866f2e9a0054b53868b04f22e7c069947706110a261e596a70b265c9c337974d1971084e1e596a70b2619bcb93974d1972084c55986fb07965a9c51c97271596299c54684690c7e21a42068281a30a036c13cc593079656acb93866f2e9a1a2c00a858b1afa2e7a109c66f2e9a2dd2108c7dd114e1a92107c55f0a2a530498f420b82d64f249108d3883db075407a41dd839e072400941cd87622f7a05ac0b50b3606a45a940b58b1a02d40318013039e457a0d4c063015d04a62048ca4816b0544a6381512e9e05445a9871306be57ea009c1a9016a1f245188013010a29cc54f8a5f02520c3493d87db0fa20ea41a241a9816a5312009c0b5002601740c38abf07624b345428aab08d20d14366935b02be50340b04187815e2d4a009c0b510fa02d455f94c5002502d63a08abf016a004a0add1b927ce0c5498d40b5839a1d0455f815b002a06a451e8a5f2392228c8d188a510aa1f4445387c1030e59245428aab08d20efc32e852f03320d141a380b502be161434e86ab0a260bf46d340b594be23d405a949514625e7c3088ab8839b1d0455f815b002a06a451e8a5f2392228c8d188a510aa1f440c39649150a2aac23483bf0db214bc0cc8a95068a0d1c6628583234a1bbc37886ab089a126a0d4c15b0e822afc0c381a915721b540e68a9503ba0dd40af8601155507763a092e8839b056c00a8741157e061c47a801301b6163c1e38065297a13542138ed88353056c00a86ff0dca1454057862a830f0e5438994c725d1056e3a08345157e317c02e815b1556) (ReplayFast.packedGroup 6 0x316c8ff801d08e219bc38082890c8e2c041548297018a0fbc88e40c58e0200743238b010eea19bc23882a50b26316c1548289052e03144e1921508aa4dbcacc903a818b10a4a718c3a804b17ccb64401d8b2619bc380801d130e478c94c86450ea6316c06c815b0e82034c13a81e9018a00748f1859325320364380866f130e316c322815b0e82034c13a80312d5e5154012921482b700742c9934704c10096219802504d50316c42839b06490076062815b003a0decba7415b83ce031200ec21702b6164c062801d012619bc3a093470e7a0f2c5ba8a79068e29dc003913d2d7255047fe82151479085e00e8093042e1b8413d834503aa0be213dc093073e056c00e8347002a0f9c3f687d9250e0b9210bc5930bb603120adcd4f018b0074049870101a6031413d971b0dc6085ca24834702b60b8210bc27b0dc65c6c04980c5073e164c069801d042e0b8c17e9217224a22743f583e7068e178217ec39f24f64a1c1a042e384f60b8c967421784f64b3cb8d80c5003a024c10b82e3885a4f9c342919921d9085e17192691796085c66642f990d60bae10b8ac885c72ca410b8b8085c30e041be8b292a1a2e0213dc27b012603141cf830d01a60074170834724d20be482782c307ce2ca43f687d924090b8613d8093018a034ca24834521c2482490b889d03aa0b844368ace85c3031404980d3289209ec8709209242e227417c93f5170509ee2c9866f2e7a0f34a3786e105f90316069809304f6031417182eb168a0b8400a42eb8b26024c069827b018a0b8c17586c5068e0074337838b2e920b0c1ce95ab2e4e0bf45cc82e117390bf606d8b050106020423b868b25ed0bae61482e118550b8e13d80c50d8a024c1a380d3003a56e4b8d839d05c62e54ba48b4085c70d1c82782c387ce448487840c584f61bdc069801d01262f1c5a78c2d189218f423482e3259e56e4b8d839d1742173c434889914ee1f048dc842d27ce082434282c3018a43b2171c0d31a46310a170c6c505c215b49e688830e9e261487882f884f7034c62a81d514f5087696286fb08d2095c8bc405ba8ee0bb4184401d85c65c9cadc82d501a60bc4049801d00b62d445c18b6917022ddc1cf83470ada0874594904f06b108762c997272b72036cbc78f1f043a3c3ca3b906080b700742c982e32b565c9cadc82d501a60bc4049866f0e020bcc02d8c55188a2e8c62e856d01b60bacbc78f1f23c20d1c10e862f04de3c54787947713aa3f9c13d8e9280b7164cabe86cb2b72024c186927b073e1f6c3ef87d12356016c1a3833904125e3c5e082e583aa28f202dcca118ee4b14659401d812600741c58375003a0bcc1c582e305aa034c17882fd2e4e29dc2c995b9012619bc5cc8c4301b60bac02d82e51e3e0d1cb0b91b10826495462042fd8b265c9cadc80930cde0bf45d080db1e3e020458242fd94ee0d1c3628985112e2154b2092fd279a17942b68b9d189e036c175805b0b8209bc78a401d85c656e416a80d301260be400e8b4f168a2d2436282db8ada0b6a17cca4d14950076049839f07020c342c982e32afa1b2cadc82f105f20d1c00e86c500324f7459087cf01b65fa417242f987020b8cadc8b671a462db2171c2d501a6024c1ce83cd05c60bf417c836d149a0d7c186801921c20cf41aa435f812614bc5a786c506be43c21b6c2f905fa0b8c1e6839d05aa034c2c9809309720db45a78b45163e2d0436983470d8a43c437188970fa221549e696410ad2179428a8b430ac208549ac436d85f20bf417183cd01260db45258b67003a2c821b6c2f905fa0b8c1e6839d0b26024c3718341067a4a1a1a0c30d164e1b1467442f985fa0b8c1e682d501a6024c17982f905f60d041b68375a4f6485c44e941e86db024c25c8b951742258c4af86d3068e1b144c28899112e22445ce880b10aa476c9e69641121e11342f2859d00d22e5c5cd87e925fa57f4938851108010d0617982fd05c60f3416a80d3012614bc1a08ba10d8a26141afc89710aa4f342b68014868349ec19ed217113a173a17ec3cd073a0b54069809305fa0bcc5d18ba917960c3493d825b0c7e1b4c1a387db0fbe485c3e8885523560ce44cf8127067a2ecc5db80d31746330c51e433d8412034c5d186fd0b261b8c28a91b9176e15845e484690ad2168c30a85c70d310bf617183cd073a0b54069809316a22ca45c18b5b061a4a1c36983470fb61f7c1ac87d123562e0419c820916de46e49628b6885c70b54069904e85c314bca24838b07021b145268b4926320b6eba192e082b7056c36142d58b26024c33787412e9e4d1c39e92cf28de0dec1e5801503aa28f41798a27146e314c51a41e58dc2418a049c593012651bc0f282d50e82304a16ac593012651bc3a085930126036cb8d81e518462ffc8f18beb18120a162b692c51076476c41288452e5a2f120f3c5933159024e0f285930cde1c0404981e708e213fc322929918b609843a080d3183e304c14295b90dc606dc16a84b3096a1454291856085ab2e4432c8c230826033c8838515183215842b482d4850b2e4460f86591846316c209864508e225dc5ff80cf0ada0b548838c1884c34a64238866f0e0227bc39e9293259e0944a1689c312ed079e2c981e70d961b8c14287412e9e19bc39e839d07960dec0cc801505b6075452a8a5714ba296c51e856d258a))) (q (ReplayFast.packedGroup 6 0x8434283130c8a127c24a89ff07f209cc138803316f651dca348d9a80a3141c37180250d0a1cb4b5386b30cc61c0496f80550042149ca3b897b0299009632286630e02009402880530e72475c1b0863101de125447d4053804a0e4c380866300a2270428484ff0c8a11f402983cb06c20d8c4bc87370c621cbc2438495106e14bc4a188ac80a7008402885070a1213fc01294c50cc60c4c32295fb24de01bc0328053010e34bc74c972e80a70204029406580a257ec27f859680a7487cb12839306261c040cc805302ae0c8c063800502ea0192063c2a1037d019601089c108fa0da497380ef096e089c15c8ebf1f5a3c5a029c6b306260ca40298369000a015607788fa80a700841c9831306f227941508273040e06fc7058ba480a30c4c380805300a214f4a6e40518cc61914346805308c21a4c12880250726531438080c700aa0f2c1e4836100a221ac3a98a151422287c7108a0680ab008433186450d1a11843498251004a1c04417839323ae487cae180550bfa116cb5c8619096601944ee40c780de0f24b5c857c80a70c4c5a9802500a6361c32286630e02031c1e58361271a18c2063c6450cc61a4c346825124de487c359845b0a5101c6552834714b50156322882f00a9014e32286630d261a341288025072601c40448015153e021402891d7271a014a044c31316a501c632286630d261a341288025072601bc1e5805d00a2018ca6e406f8016475a028c70107920d841b1942d2d721d4c09e848703ed0096012805080db3eac2ce8fa680a3008433183130c8a1c04028887d0dc621ec4fe806b8a3a31c2028c0210cc64a4c322868f0d26117c380805123ae49bc90f9403297a1acca3980a726f25664705803302ea391a028c6630c8a1a3c349845f06260f2c028914700d64de4676959880d71aec19340518d6601448f7402580420c4cb9886630c8a01aca4a96a906ee0884b5c861b0c5e5504012832504920c2475087c72b9a1a32035c06d0c8a198c38080a700d61b84490406b80421c04331864506de18c423980a706265cc48a5806b2cca0c141fb903d28d22e9a036c3132e625a9c189806bad72550419340538e02198c322863104e614bc1b091d7243e014c05d805595ba165a029d1d70a5e6252028c6450e02165c9c69293138a1d4c43f827300a20d8405d921f15b90146380875304e20a3c4f784550cc62034949864500a21b846778adc80a30c4c380942f004a186a027c1671122476c892894a80473084847402185fa01ac036806f00aa02240388d670042008c0bd80c705521c14029804f00a200544e9838d06a626d48ff86730b1e46e42c5921b03024002063c17905fa27ca02ac04f00a20b8402a805d03ee031c044405585c205e4154808900da01ac027805100de01c40f48055073a031c0fb893f124624ec3628165237e249431e96a9123d0156170804f00a21934491806d00de01ac0388179127e022402a80c71276059449282610f560de469e923e84c324ec036805300a201c4496857d0ada09ec7d48337201907a615482e102f201b4035805500a6013c028806f00e20a14326893f1272248c2fa81e90cc224dc36c893b0bca24d4496863504c10a1604482a905c205e4036806b00aa014c027805100de01c41ce80c703ee2bcc49f8939127617d433089370d8a17944968b4b246106064f197e3130505e617c965518ca529402a804f00a20cf40e081f702f2017449c893b0ada43144958181050a24ba19ec06d00d6008c010804f00a201bc038817b1f62359a0bfc17f00b90bf60ea80888553022415481d513d50be6031808885530224802806b00da01bc15480711ace0b82171c6630c610b86044804f00a2018c0e042a980da01bc1ca834d26f10a968ee859e82f3013c02881788513448c38f427b80aa01448548f9f0a6642da13ac6d72ef507a602a805303d109862b68b0c83d317cc2fa4181a3fe249a0bcc1c103ee24b2044c06f00da05e41a68089229a244a0bcc089122605e41cc88c082f323440bc81e911b2060493d87dd0f820984a5283cd1206184451e4261a2b607a60448395122505e60c08023004205e402888bb009e07dc0c081e912361ccc77041e98112244c1ca8de4830307a401180210302013c028864d2fc222ea0f4c1e911765a54bf0815f11de242c130891b0d9a09d430088e684eb014c339858f147a5f34474426b8cb621e2130d4a50b22164c48188f511d2239c36d856d266907a6027805103d2193210bc3b91e11022638280891236085c481920711461d3c47091ff11ce23bc8d386350c7a23f488488c0842f022448d8661121624dc36288e9268223ba0f4c199252d022610b870503d20224474804f00a23ec448588d10032236210bc70511ea07a4a528903011223a436d859311de239c20c890b0ada38620f4c8bb252e013c02881e88113008c010804f00a2022445d817b03d3193477088d503ed0226011802103325e442c881810111079e31e848d147906c6964870c82b711ac34f86ab148103569f384612372091c372866b2de614542dc8159010e056c273967501aa259a0adc5150b7205649f386e50cd65bcc23091b9048e141404340d9803a0f343da40c58b26316c8ff92990e0219bc238801d054a0a243238b01018a5d1c22783ef194a10cc60b81b70362275c08f40c58b26) (q (ReplayFast.packedGroup 6 0x48f2203c06b0d790f1650683c1143e28744338a0a87870f0438083c50cde01742038471081a0f0c47c929309fe33bc4b5927f25690f0e1e08a1f140e21b444891250786283493d8a0a87870f0c1e283c1143e28542c68a1310da22448ed951502be21c4305861311321f043dc863d0cde101c206847d0972501c5058a3d074e0bcc703440d943e17a41c5880d140d101e1e183c50782287c2c68a13142a283c69192d90bd20e2c3648a0713be28621fac6c509ed0f161e08a1f078a179450e86c507ea590450543f58782287c50e86c507ea220c3a7935726860fde50c9109140d0fd61e285e514220f0450f8a0f00ba162c50a926b2c9e4b5c3448883000e287436283e50ddd0f161e28a0f07ea284c50e83f387820fcc50f43f58782287c1e28a0f0c76284402e858b142a28744a893990ad22264405895307f64c7a1e2c3c514220f0450f847d25be2864364863500ba285450e935708d6226444b889b29e2204c42a87510a22198cb9791f324de13ac2cf856f0ae207641fa94b12d92104c16884bd0cbe28f21faca1d14321b2445c8a1b255612c449e8d2a878b284437186e1143a284c50d83c5141e4b7c50c89a30ada01721e2c3c1143e287436286e314264b6450a43c3a9ba284c9a38a1b07ea284420c83c3219a437c90683c487eb0f0450f870109c2283c50e94dd14260fce96d8a14878b572c95543c39426286c508947323d10f061e08a0b0dc6284c3a092cd141e28549628841242e53140308a0d24f6281a1e0c05d0e82198c39d8739073a596c966837b1c1e283c50a80b514264b1441d884123b6215490b8845143a01842b68a070b3e13aca628d11141a179412d83550d3e48c2094d43f09ae0e642c4897d056500860108128858300841604173804205ca1dfc02119490e260108c7e86eb008426a41f3804207ca1b6c0211c350dae01083f285af008416b435f804241721a0c02106d50cf6010934e866700842fd432f8042232217ec0211d410be60108bcc85cf008481e42e1804223aa16ec021080d0b3601092608597008440042a98042159a150c02113950a3e0108814850b008448b427b8042306a130c021182d08c60108b4c8443008458c41e9804228120c1c0211405060601082cc82f300845004167804227f208ec02113f103be01086b0818f00841fb408780422782035c02113b9015601089d68067008401940538042021a028c701004a0144399872b0e5e19140298055004228143a980150b2d0156010802500a2018c32287330e561cbc029850d2d4e1d043318701140a145c9a7851922c61d4c318815f014e00cc1bd846313d2015407780c7023a290c03591ab1456183454c411d94ba28bc55989850d8a5d0a035c6d1148620ec4128855115e2f1403584132962179491884ad0595031e5588ac3159e031c51b40efa5a215b45588ac3159e031e54b86391349015654e8aa700aa2a42035cacb155e01567e494d080a7008439786630e025e4403585cc80a30c4c38080510d86198c028873f239619149e98701004a0154a1f86af25325154029872f0e820c4c06383f5085e178ca5890d128621794343914306560d8c18c81f719ba3b3a063c6450e5e4e2c0108313140a146431889dd03d60c8cb2e406f93b612a45cf405580a601449e986630e7e472c01287410e02015403780210e5e191450285190ea618c44ee8a4508ea27a4b2681f72d52319c76b80c705da147c18c8e00818f00843228753148a07dc02e815d1d422e7c7028cdc80df015402893d30cc61cfc18986450e0201bc3a9863105ba2622037c31306c20c9a02ac05106261c04361405380a2198c8e583130e021b0c5ac4051804a1d0418986630e021acc371872d0dc25a9c0288cb900a601549bc832900de0bb40658e5f02b20a84582406f8c8a14a45d38ced2b9a060c3184055ad4e50fc9f281571c6a2c1415093aa80a70144012872d2d4e1b8437186b306261914331870100a6515435d8ba719da01bc43f86312b3252f430d8fc080a7009439696a70dc21b8c65c86b30c8a198c9bc806f1ef6008401286e30cc61914359872d26f201bc17680530a4651dc3708313065244fc02a96a7197201443a0834f0e3a332482d95e706d2031c3438309057204740cc80ef1c7a3b94758816703020f143f2877b2032363c7bb8eef02f106067b283c31b2105e63bd875b203208c479d41679f3e0f143f38fa51f0e3e8c118894e829b075452d40ef81de05347c38f93065e3e7a0a6c14d1e76401c73a8ff8829b0ccc19b906481df0f0c5da8331190d031e34882e70bca5da40e781d51d9d01be01083130a522e9c20289f520b5019685b859d21610156012872d0dc60054b48805d2d4e1d04bc486e119721acc322866300aa4f9435d8f0f1e0e2e9c08e89f51935015602980250e5a1b8c00a969100ba5a9c3708cb90d961acc18986630e0201543228ba726f221fc318836926aa2efa02ac015068a1d04bc486450ad251dc29183292c46179423c929480a71b8c028947105da014c69e948480a7009437187010cc61cb402896a70dc232e421b947128ee51a417686b3062619141a7871d203a0c64a598e5f2a3e36a41948691040e0c24b4882b903323b9475887bb217a327c1e287e5219e436c83980f910550146012872d2d4e1b8437186b30e0213fc283843500a2) (ReplayFast.packedGroup 6 0x29cc86589851461121e04280d1090e2afc2458a5f0db20eac1a286c5116e2ae432a8b632ec617942f38a31294e2ada245d2e9090f021402e80d10dc65e44b8e834514e628f4241c86714bd11e602e847783aa006a22dc46b0a1e29021f6d64114d10b5639783d284bf5c6c00d420b8c9605a20f7c3ab14c9055654c93e7159503460098abc812f15b436286d10a5e025c1bd9405112e21549e68a68812f1c1436280970bde0e2c51d89df158e5c5cc2086f0812f1c143a1909914d21aec353404194de296c186839f00822a9c1c091bd15522a74665825f154a0c341cf86c510ce1b4c1a396f927ba21ac51687cf079a5fa4c084041954a46f45548a6f0082116c51e4041a37a2aa43a08a6f14b64b3454e8a4b008201845164041873e190c331874104ee082c934825f05e20b54afc83cd00821a4cbe986e101a1005e31c86c706fa0e9412d86550bce46ecbcc95752882228c1f688510fb24c442db936b06aa05540f780970622005a230c5890cca13fc2388f1914a616d222dc061145a0bcc52d92691549113e337880c888f35041ba443b872a3f1221bc3992c91096617f82632f79025604a82590f290fee3a5954e87530e5410142e78a320c6c3154203a7560ea40c1831305ee080c1738901064d0b9e189837704e6060c20482e728960d021d4d49506265aa417b82070467092c19341a783da10520b4c471110d017e0b484370466017c61c80d93125017e02f843702d210ec6228233075215b40d383fb039e29dcb678afe887710dc21d41a780be1d040d3843bae3605a4c498232834f017c0b48233034e164c3a09892834f017c0b483a9046610dc0d38c44886f1d0402f43a98e82317213cc27914dd08ce02f81690e8231520b4c23302d230fcb8d975300b905a60e783a92e3618ec57e93991132225c448880b0fa221548ed84370b1a05a221bd71b15fa1b1437187012f562b9c1ce93cd0ad21454361856106162dfa1d4c233187a11a462193991122476c44c880b0c76160c1d48c31302629ba1d4c23301b2073c57b42338466075411983a914da036420ac1cf00350ea6119843914f108ce539852f024707240bf405f82460ea402f946f079a105490f823314ee2a042b6974f001629b41fdc4ed111e203c2cf405f84661c0423e864315b6017c02e81d5050d017e1fd806300bd0fee971974f26ee192402f43a987f630dc1d484158b2651ba1fdc4b907f508ce0918437082a312c1198c33188e10e6362856d265110de20a823302464b6c21b8c54882b08cc1fdcc371892048c2978345120e29dc37093472bf2165a119c23301b20ea6c2e8afc84670ea41198c5487530ea496d81228753036457c81c914e108ce091823301b205f423e858b0ada14bc86b8fdf271e3ebc0cd8aff25b62be2119c1230ada069c362932925b630ca0d3c4371895048e09181a72e364b9420a989318a9069e0918c4514de069c005974e834f29bca3790288247048c1a28c432e36073c57e41238c7619c436283a92e361b8c967873b073a0fec4ce899917ae311cb9b805d186a4b84369846929e2145444c889711221aac40987d110aa476c19c81232c824f343ae8233089a13bc0d343fb8c764e6444c88911016476c0e7816995f22bd423484ed0b0605a400d43a98d8a2f4c61f9399068e225c42a96410bca0ea457b81c914dd0ea69cc889710aa2264405863b28de0f342c9921f186229dc4a992fd07f6572c62041a7a79a0ea42b48127034e158c20984be886f11f461780f3187110ce355853688531b149da934288471f0c99f44158b2205f405a42e585ca2e72206c29709510abe13296ac81d303a41df81788487452c89f8263055e090c19544079dda167480d43f789da03ca1f9c10112f10f0e3318c948783199cb3b831304da1c0c3238c9505fe58fcb2f934b010e031c4a0862b1cae0ba206ac42d01a90cf6313861f02021aba00dc287143e097c510801b112243a4c338a0a850f097c8af825f1442282c1438a0f02a2057c4d48a14850f097c143915e8037006c4368a0680370cf4507863b003652a4506401b867a283c4ef801b14310cf6436935707ed097e12f83c30782287c1c585e9080e281a12fc3c30782287c12f8a0707e60cf41ce8733143a26144489125081a21ac9e98a0d1416096c1868354881b097c50383c1143e28744c2889d0fe60bcc3518a0a87e7017412f8a070782287c3718a1d1426282c362856d2e864baa19ec3f32afa163419e8a1b0782287c12f8a070c7a017450a870d112e20945098a1d1d9e61ec5e2433d87e655f42c68a13142a0f0450f825f140e18f438688970a1e1bdc19e96cd0d8a287219ec3f32afa163450983c1143e097c503863d142a1c3444891db0a1e160419e830d14150cf60af8a0d067a1cba1f9ca1104be281c1e08a1f143a261444c880b07e60f0450f8a1d0d8a097c503805108190fce1e08a1f0d8a017412f8a070c7a1c0450783f32652254c509856907f637ac361440d941a5be4505425f8786097c203d6a70e5a1cc4b5396a90e02191c1e2c0a71241097e50683c5147a097c1e08a1f0dc62fe212fca1d0e02097c315850d0782287c4b28a0a84bf285433883c1143e1c0445a88b906160c5c18a8a091416101c507863b143a5014362801912ca225cbf593250a22144c3e88855012a097c3a3899f0246))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0cad695850ca6125c1488715059e54f2016c175036a0dd2006c471081e4b7c01686b90a525d1c27f84e52b0a0034c1491410a860d5a016c40f005a01ecba3934d0ea500b6207864b25be4e8c016845f0a02014a016d2df0bf2103c3259745220e07fc9d18053016e0db4006c64b2e8a561423882ed1dfa1392004c0310a910006006802d0002351c693810d008e37b403484910f0a00342d18009097201146f384cb1be500262d285a70002351c693810d00ce01243a380091bc6003422b8dd919c2022c6f78d03093e580a034c52f001a00246f180011a8e14cc6f980e71bcd011e00480c91bc500366f7800d1bda00242918de2801b37a422480f90b3a349c6f9803900d2338400680470a5e00046a3810d02fe505a023c0011a8e2214048878c801b00046a38199034200346818807246e011c26e8de680d300046a38039032202fc06e81a11a0601a404840dd832200046a3810d007201240a585a70b4a076c3cb87830e8a221404580691a0502fe0a5879f001a076a048c14b106a15ca034c0091bc600046a3852f0a6655946f340478b4a168c299841e801300240238ded0b4216942228400808f011c6f48069005b00040168d4680d3349c0238de9027611740008d4700d202fc6e64069808e37a41f2836b1b5d011e2d285a10012367a016c19b0342357c68192e71be500360008d470092052c0cd81a10346357c6818de119be36bc07b8069045e08f411a8d991bea00346c040098fd21e040008d470296526c69340018002378c01e85a70b4a00240cc8d271be606e40dd81af1a0637846af804701d6024408781850f2a1d1c3b783a11ca9002606e80091a4e00046f1814b088a0b643fc87e9105a1e042b994810a5e474c6af40099a4e00046f185a301f637a409d80091bda111416c8df30fee1fa43ff8781290254446af810b23a62b7c29783eb1bcd002669380fb1bd204ec0008de3029616848b2938f0a96042c0088de6800300046f4802d001203ee2ce80dd9bda23946f940098012349c1458d5e801300b46938039020636bc0008de901f6052c981946723a637346f6852f0b3a08ec22482c3106620c43d38843129e47ec0fa833f1bce012c6c08df500123662000c0011bda03262918dee8003115c0818daf000200b406e815701910376693813b00a649340808d5f0302340a016c103005a36ba033c0391a4d00b66f981bb00cd00060818daf005a00046fa825301910006115844d0002366412280c987ca3732000c19901ee052c0008d03036e019e1ee8de08003012c2d385a3057a08643d487ad0e9a1dc400080c8805b08ac040807d08ae040c6d785a70b4a493409b813d1abe009c08581170a5e349c01680391b9a0b344e88df51b32113402580dd00ce340c048874481bb169c46287b31bcd00b601385a30b4200b46fa824d047236046cc87c505720af406e8d02805b009c2978ccf0b4a168c226833f10c61ffc20f802d1bcd040e081836b8d1637e21acc24f06b10b0e0a58572827706440c28ce11abe58546f7410382760b0c6938191030a33846af8def0206376a161cde91bda1674009428b830a004a0c0c19d003504eec708dcd1bd2052c2d385a502b211641458df504a240840c08d030206011c670803701160b0c72f813b0216349c1a483fa8587151c6f9428b82b203e40a585a70b4a08fc225828b1b02092402987d50206340c6708047006e523404582c30a361d12145c23f00760b0c72f8d5f1a4e07d43bf828a86b3115c083805883eb169c2d081f4867f168c2d086eb047e11342f842d98b4a168420042c38a96379c026814b05861104ae942c38b4a168c297854b1bce110420f414b8296349a150c21500ba2efc0098db70d7e1c0c0b08d62832706240c98f2c84bb1b8cbd5421580c6004a0f2c08901a301740e4801281135c6c0448b8d2e36164437185db2f220d145e097ab173a1b14bfe8515073a0c349ee8ce28113004c2c886e30e020224bc880d104ba0e842ed83450d860c2c9ca87db0fa221540f28c130d8a0b620f2c51507420d1c369899f06b20ce409382090ac215a4bfe975b0d310346009971b0b221b8c3808bd7074e176c331834518aa1b141a385150d865d241858317062a2d2432380d111860c7410a8a7703ca32341b58269014e18c461384750b1508564b493ad189e1794af140d197ae0d1c1d386e30e02034453b914b12d208549d68ff5189e179437995e281a3191c5eb83470cc61c040f28c8d085609a43908631054211d417882c318550226009837b071a0dfcba7837b18aa4d4cbc44013802603440428089147a0cfc1a286c507922afc3a1933f1df622942f288552c82297a1e4c089147a0cfc1fe83c92d4d0ff652f808514e603443568344867f02140688a31067e2afc1a283ad8846261219fc089147a0cfc539826d14622aac06883c9203a0d140af89851122476c1d68a9f2aee1d7454a43ad9556022451e80d125b6290c5288a84867f28c4555808501a20e8c0b58873242e22741fe4089890629cc04283ad01122afc32e80d1068a1b1436697631462099c19f80130e861c0c15c81991556463454287530b364752044c48314e603441a286c501122a7c0688051150a4b64555408989060224539448381a2120c1a2408580ba0214243858f152a2a0455f80d1068a566c451874f0706) (q (ReplayFast.packedGroup 6 0xe140b5913b22720d6c8d5869f1136264a0aaca3b02a7007409d414b8e06197432a865b147a2abc549864513e105260a48099029628940a98a3d14ba18f48d38a550e0609b43a98a5882a7197453286c5308a60f20a5c1490db2052c8d08a2f146e1b1487d919702be19140a9826d0cce05a41658a2b06ee0dec8874153947a16ac8e48d01114e3f2442f92df2e4617946ac414b8db2052431e814b147a16ac8e488a30e9e4d5c9a1869b0d8a43dc5588ac308d62a5cb91800c8297052431e80990756054c0a5927282a737c4558414ba34e34046f886c9152e082c56141498132004c2c48a7b15661c0c0a48cfb114a22ac42a87f3029609b456786cd0c8a199c43f87530596118c24a8a9926b646940af852106ed052e2c480991472052451e8acf0cba162453d8ab3002624344888103154e299c2c48ab3002633ec4528855114e217c0a58153251a22dc56541538b122acc0098cfb114a21542f286eb25be2b1431c92fd0cae05520a5c8b715961e9408585e525be2b12081c6cd19f6229c42f8cf11052143cc1f8275262a15b45e2846f08da14dc144843d028a044407c897302e21e4c3fa87870eb6107409585eb020505262c481490b122b3c1ce809914f61c0c559826d0c8a199c3a982cb15320de40af826a829316ac53340998026162404c8ab3147205240a58cfb11461f64b238a668297162404c862082931624b614099869e162404c904f027b0edc18686d912b5026609e834f0b1229741de801b14b2289404c81e7283e050c448804121d20aa49038a6282871b5c287933711221c342ff8605262904f62c48d3114ba0d3c04c910e8277105400940f5811203d209cd767054102ce07186650d5d01361fc803280970134025900a8133026405941378db25dc201ac105006904be637904e825b19446554121832631ca08bc7251fa503761b080dc821f1a044e440c98e020322086c4ff1355042e363920282071b7410640fd8e062eb207dc47329750226044801481ef18b419e40f18e060b9a021c19b0085034e43a80d281ab035492840eb823a0522073c62f1cc503761b78340819316348b640bf93da40ea05bc8b1138102ce52a8a67070a289204cc099070e61aa04ccb2b071e2f72048d0bf179e41da045ccd71d19019e9a6831880af3f5c0c68f66809304dc09e851d022e21ea008ce01002234d435f40119c025614797829f00ce00441ee8dbe8023380402481b92b0a3cbc00896a70116005402b958509ae56b48959367022e2aec03581590121015eac282972b5a055c23280570c4a51542be8091ab0a0a5c5cf89bb21b9022e7008049013256b4653937d0a2a10142a682c080cf00446d540499e5e002c022c011038500e613086c280233804ac295ad013203f401c81bd036e5aa401183d11e5e38040088039037a06dc16f958504ee63148078045030a3c92022c185008a50d479a40458f421e0c09c914e8073492c35f4023818a3132008ce011ade1afc0de8fdc801f01140078039256a02fc84684510122019c7818039001e42640088f9b1eba04340248dfd2e96008c05b95111b2214bc2b5909f0eee1df4995842f2e023a5492387690ff642241f483431d4e56dc1ff8401011612044bf80b330e61fc49c040bf80ce003c84c80111f3614cc05bcf5d00223e6cba58023109d02460338f03001e42640088f9b1eba12e405b8091211a14ccba58f68816f003c84c843f211a024626590a080cf428401c800f00ce423495a800f213200447cd853325ce3f447ae80111f36008c05b40678072003c7ae80111f36019c04892b525ce3f4405bc19b109d024603384dd001e42640088f9b1eba04340a1852f2aca4224090877d0ff64ad408084512baa142c1f4847d0eb1019e0078067256900e66ff8013214200e43f0871119e5019e973845100cd00e600980390a5e0044ba5817e8073004c007909900223e6c7ae810d0122495c0cc80392e95024600790990892008c849400f801e428201ccdff0d7e1f82007c039017e02dc8498f5d00223e6c781974b001e03740488d90817f02fc01c8f5d00223e6c03480c903aa213c6c8852f01bb0d0c35d905e819300447cd8f5d021a505c02e81b319e501a60e481cf002500e605f80b7212600447cd8f5d021a050c0248039088601a205fc0b701f2424a01cc039289d003e0088f9b1eba04340a1852f0a8604b48468789087a003a05bc0b71fa211746ff909f025e3a9c7ae876d08fa596c2c540679fa23d746ff806719d502de01190a125ce0044ba5801b036a420c0088f9b1eba3644198905f03e63ee2048c1d502fd004600890a080d34224291909e808b03c40228ea680cf04bc86c40118022019c20d908302ae0f74aa0902e80cf01a40488067003502460e780b680230244033852f0a8e155c84c908d02a610fc7ae8011017e15ccaa2882c817f426421f804d02a64ad4734905f1eba00e484c868921465ed411f93f88023055c7ae85472132155c846843f009a054c297809100ce02fc0cc81af03763f448418dd7021e0f7495a902f06b208c484490a3002235942f69252817f151c03380b7256a4c0c7e8801b033a4c047818027056d02de0338012812303e407880eb21263a9ca8b8f0280d306ec7f0406799e634140d791d0808f0444024819b01f23822022cdff01f203dc0759093205e) (ReplayFast.packedGroup 6 0xbcc5168a39146e4b6c51740f18e060c4c078862b030607a48b1866301da47bc3368683000d03b6331867f0789037e72480ed01be07c41f18c81210903b611783e32005037e56083e31eb503767158e2f1c663b149ba823d089a2b0201ac31316a600d2066c313192a031c01fc1fd065500d601f8313019a0ddc01a870301ba19ecb3097b90402041417e941481bb037401f80350c4a4de4a84834c81bb00fc32380cd0e0619dc3458ae92f7100fe18980cd06ee458c01a820b0e0600fc282850901ba26ec9f4821b0abe06b492640dd807e041c03e8035298a0d3407b403f81da00fc06e820b062603341bb8035249a458c38194ff255e157c26393e881bb1c0c066867b06260ddc8b18035041626f41ea924d0c62037c0d081f501ba0caa01fc0ed298a0c4c066837722c600d4105870306e206b4b4b855f29fe1144445800f03ce014c12590dd1d8200fc2c58195029503b618980cd06ee458c1058703137603b41b881ad0abe22dc95740ed8e0603341898377006a19fc4dd87430e3627fc5f3850300a607d40c882f903f605ca066c1e3019a09b41ea80cd006a0c4c9d581dd032203b20eec34d1cd21d0c0edc1dd08f1064611994e2819b099c0668447062600d40c8874303c65bdc0fb834d03b5078e189810703e61ef20c8c27104ce187ca62868505ee0024125937880130024b1141418c3e231a066c31304da099c1b780cd064a078c1d480f78e8639a2066c0352a82187c313834d04a61a3c12582f70e8500d61898035298a082c381937d0d86033425740dfa5ce0284462855e81bb0c4c1bb91630e060b440ef913f2f861b9410386f5078100d603d820b06261c0c33b868b0d0a19fc9bc8157065600d406e916306ee26ec05380f71f8a037c17481df227e04749de40f7a8620f549d7837104310376040826704e2588c5ae8743093e1c6a01ac67f26f21d0c189832b0d0a4f9c89f84ff02ae1a2c33b81410102082c381803501fa4a7c28a80092a1607fc11587af02ea03748b187152321037610583130e0609b406e80f71da6392410b80630a9e28f400d83b903223b5458990ab05ea2b0210bc2171af60a1a10bcd7b042d08ae381828f04e600ca10cd2af0abd0836018802903c211ec4dd420b86263ca20fbc253054507d61228241064907ce1278cf883cf0c4c19283c71cd2078e08384f483b7003c9bc904e837b1d0c827800e836b0e6c00741b399320eac1ec41b1947a16bc1d38a68835f225c452933a8347592420841a18c2e25c20c8c01b2606064400d930311fd06767d789450346337c85f419b8e020b8a0c2c119030a12820c8c8f71f3905a60fb801a82b32efc0e2801a8297056451d80790002531c51c814b145605a42078a370026064c6538a2c8297198c38096852d82052c2c68733021e019c00982ed25a241220b4c00102b228eca638a3914661b247e48079145653dc5168a3700a20644513415982b228cc0b48285147105a600081591466103c4df8a2b146e1b34b918a3525be1794362959b0a76229451688550a2a4cc20acd1a10002056451589bf081610144b796c10cca11c42d886450e0618c40a5872100ce09c40f4810f00fa00cc90a831b0bfa174c315415982b2196c51b8001307a228c3a793571472355c8d0415982be196c03c846b067628da0a5ccef2d8104de53c8385159d01e603c8ab5156228bc09b84ff000211c48ef8aad0c72052c1bd838b2c922aca0a5c4ff08e2477c556864502b229c49b6814b2bca2aca0acc6c730da0e9455982112c92215c2304137945e2a4c03c8ab50cb604dc559964906f60e5453897df14b904de5178a9300f22ad455886c5026e297203cca2f0002531c5598ab1130a2244892807882ab01441cd4001800228bc2c48ab315621b149a18891224a052455a807994ba49ec0288a70808f007400d4001808e0524000807914762b442c486c52686225c42a889d0fe61d0c1c5815510fe138c51e4155892a4cf42f283ec80f316240a48ad3008f0144000c149002616240238ad30002010456786d10ada01e400d801d1532246499a8e1910762b2c20988552e4652c456285e50d8e48c203cc50f14f628e412d916114cd00062c4804702922b4c0008a99003a4a52000c589209e11ac28a8589008e29ec51c825b02922b4c38080010c6618e45628663081e4b7c883887b03c60c2c190831700d60554007863100361a1403c971b019d000653d8a390002299a0aad20b24424f52000c46b0002006c905922107690006b8d8a3d0cbe293c1cd8000808f05240b484c102d20554009819b0c7a0e140ac80410a1e067436294050da20fd42b68193112e22444ba81b111c6209442a91db061a112c8fb86f12a2a05141a58046833b01044d28a9682b3056400d825b070a18f4b8d8a3d033a388454b419dae3628f436294052ea222641648a58833705a40aa8013146e28ac0c981911459064e36283f529ee179496f8fc88323289409d971b10ce28f20c6c25f1479060631e89a482d305540a48a2714fa29b453c80130c7a1b14a7b8e21008228f4b8d841482ab0524009815502d229f453c801d0d8a006c9a18897104a01dc5a98a550fde01020b4c14902aa12e4009847d070a056400d801d15a2501404b88991552217c28a858f01aa2b3400686cf2e422b1c695957f0b965de451e415984b6))) (q (ReplayFast.packedGroup 6 0x20e2cd815107a607340ac8fd50312420201dc6ff0d6a1b0418980af05aa04fc018c1cd024100a63e4839909ae194437f80290076020c31893d704d209943a08031019e0b4c1958317023602bc043953d00c65db2043c58f071100c632880290dfe020c318826504d204743e483990062163c672808709fe1a2c3428503055a529c10080530af604cc699855e810f00a4018858f0f921bfc32880830c62099413493d700761d041e88b930732471c1c483170a7e0194426801280631bfc3288029010618c49eb803b0f921d041e88399010e00c406f86b50dca1514031801301d65154195829d27a256647e040eba96a0a7420340df810e194401486ff010618c41328269023a06a43154031810e1bfc3288029010618c41328269023a00ec3e4868b01be2374018862a81bf1f2434294a70052020c9eb86510dfe18c4134960f00761d041e883990d6a15642a281bf0fae22fc1939455013f068c5bd40878dfe194401480830c62099413493d700761f243a083d1010e583c08381c4810f1bfc328802901064f5c01d87c90e820f441cc80870d6a027c45f8135064e50fcbb4409f87a22e4c0e1854d013e0194009409f87a22e4c06f40878dfe194401480830c620994134811d27ae00ec3e4874107a22e4c1cc88dd0c56037c05740318f920e6401882ac8107189c01d80290f920e6437f80870e821d8c4dc89bb010619e41e891812c2254f40e281bf00c615642a883510c55021e01d87d7073200fc313802903321f2429786ff0e821d8c4dc89bb01060cd433c8b9307a2460409f96d5013654f409a810900c6155451e8f5119063d7c42783e31f1500ee01487c90732135c32886ff04ce5aa43508009010619e48c08589282a50fc9bc402987321894014843b2d4e5aa4865803f02ea05dc0d6808700d6323401c80ea8053135c2c4802900730e6435a93d10c4a18bc32886ff064e04a4a2a824f28d203c2014c6250c5e1f241cc86510dfe2374014809f056a1b0c018cfb706a100a632886250dfe23741cc80290c5e1f2401c811d07e211cc315936f2ac20c7c1a881f9040223c42bd805300623edc3128399020a10c2018c7c907321a1c031901e805300c40148038806f075c0ec86ab0d3e14dc29a86f102560f9401d8037050622f2095c69f062248c4378812b045a1e220faca9b159a106455441f3985a31ac63c41f1a2922ba20e6c9911e7a0e8c0e641eb84ba1d0a0f4c39d2d4a0f6caa0907681df5a9c07796a883cf0e043ec874f240a1a7c38541e38b46195466840d381a600720efc65128c60e5c13385892d3907760f6813a836b1a5422a85d7048e588473680310445068636d9334832b413c0da4191838244543b0418f87021b1437e8603225e55e201fc315007d05ae0b5838119b62244abc86070c0a161a0c1c323271607aa0b9d69f07ae0f7480a416980f649320b2c23713d9050618e862a81033f149bc96b71cb100d60d6817702ea0f2c1ce8fc50626066437f964903aa0d140bf94ff1e52157c209803505ee07fc67f8032806b00d4179808116f261d45b941078fae042205ac5990b1e02d207bce73114e481a076c345166a05945a440df9faa063c84040dd981a075453040858ea645a2041c6750cfa18c2040ca33181a32d410f8c6c806b2f0c5de9875177500b601a8313010a1a5406f80ed010203dc195802d26fa14b419780510b7900b601a80df010a32ec189832b22c61a5401680830cc226f4ae6929f0029020e08380ed01be00d40428cbb0102020ca6287030e1e39b49a388b701b9041e10a802d806a037c042802d256903de189803519760ddc34a8d8913be191cb40985b1fc64d2c33095cd013617f45bd845505c103b61898035010a1a54697822881bf0c4c01a80850d2a34bc7b940cd8002162a042c313064e07cc01a80850cc65cc406f834d28aa5ae44ef8647019a1a348a385fc81bf0c4c19381f32d525ad2042c313064e07cc04296a906ee09b4b5a408586260c9c0f98085057503762c5832e810b5314381836f01be03b4042937d27d21d4c2c54085806a03b418983270aee337c6c380dd01da00d46c38313065606647e2808509f6341206fc0df01db0c4c19381f328d1037e1b78313064e00d405b8d87002a361c2bb8cdf01bb611c02e40b786e2166201ac3130e06082c01a80ed0012531405b810703e62ebc1d9832e816f0024007802d87c6001a004c0ed006a00243a180b706260dc413882732196080c0ba802d0b2a132c1af8409064e2df419540b781da00d42cc8009a6f203b410587430cfe1a14345867706261c0c195824b016e03f406e81990752029c0ba80f7001200c40f094bd041a07fc0ef950b13761c540d684b9098a35ec7158ed31c92037c8208f8d1de2412c77a92c31e8903de076820b006a0cbc3a18703028227fa06ec67f0cee0c4c1958703016e092c076874301ba0dcc7db83f3289605a206ec70301da00d43a1868b1ba605cc06e818313760dbc07b8478830718bc83640dd8cfe19dc189832b0e0602dc34580ed0e8605cc724820b006a0cbc342826d2cee34244ff8be7098a33746e180dd003505ce93c8d0922650026004803281ef5aac76a40f1ab3a12ba076c0ed00a25d3c105889481db1c0c18980510c56060c0f49163006a198c066973101da4adcba780f10b16170c1a783df138e) (q (ReplayFast.packedGroup 6 0x295c9628749003e20f48578eab1476446c3dc848504b65c4a021c6430d2257144b0403d8e8214bc009802b007215b485e85950d16140c85a802b0a5e4bfc4b040398062143c37d852f001228dc1be825b007232fc56886a904221c8c3a4885711462a2c3ec83550d3e4b340008285158618e401e8a9708d6613a01ec0090dfe5b0433284ff08e232ba01cc009146e096c1be834f14ca00e48b08046806300c453c80090062289c0218a3d05e6234c46b802b002614bc2b6803d14fa1d0485d805b000d010e01888d311ae004c53c8043298e00f453e4043802600c453c88d311ae002401e8a7d00be0004535403d99e2040c8d5860b10e100c628780130056002405795eb27da0e5497883730e82458ca5e8a3d02be18bc13985812f9a20ec51d8ad1104a0bcc2b681cf178a006c20984471a820b84291840918f640c2015c03d0056004c0188cf123563544511804280c3052c5144043807a010c1bd9794808700f40158031002633c48d586d70e46229c3dc81dd0332228c3ec88a510aa20a4004806100ca48241aa804314c9019600992c50df2002453c8a6b178a104c4b78a6d08d6196c14290f30b4229d2030c02b002600c467891ab0c0a21c2021c56d006d00f60188013005633c48d5850f0afe11bc48c827503ba066436b872311461f649628829007a47dc1528535087a044400981d9001213e440d88170f0e1e3c0218171069e49ec8d0403d82be1c7400980090ada0ea40f9809914f100c60048a2f00561b5c39188a30fb2229c3e08ab1006228f417988ab0fe6229442a8825007a1a8c52e403d801228bc00986d7114208242b68a5d07c241bc30886990d3a2abc2f298250a6900c60048a2f02760f1c43783c714e2297412d9208805700ac55a8ab1001228bc009803d147a0bcc0ee83cb14e249a452e402b805600c4030815f07520f4202dc00900b50186015803115a2057c0308151080501861e38e3080631d040098031007b0f3420a4031805e0024321812f147a00c400e8c510a1e004c0048039000200f45158a6d2f46296201ec56d0da2143c32f925901e6386441e84ed09761f049098a28807329e45328a37152e096c904922124b100c601783ce8057143c00485811082485c015803114764dac53e40318a1e16044209217107a00240ee801d079a28f43e086fb0012190c3a0812f2dce289c52a8a6d0c2211ac32f8a7730e6499c5248a74805700ac017c3cb03b900ae009850f0b0200ac51e883b10aa20943e8883d0f82002451d8a690dbe1844566866115a215b45e28347279a104c34c869f0bca108419c402b878e1052013c17307c20f6c64740098062004c21b80270ca21bfc00495ad00c200ac01c8ab515622a742b683990f92592c58d891d015e2a4c9e888050cca02f402a8cad306e01fc03e82ed0c5617f401780e702f100e6018801300c200ac2348027197e10dc00495ad015a00f4962803923562b444548cf12f360e749178a3c807b2aa402096a92d4e057cc1c4039873202bc9e8801308d2143c962856d107a20ec8d591db101620944548845178a14e429b859f087a051407c84ed00722b1cc338a608073215431b8d3f08ce042c24785ed083a00f4ae9402b804e00c465f8013086e292c54588df151e236c541856d0a1e0e64c1f9337054a02bc44093d11a161b1c543400980c2009c018803902be10dc32886ff00ca0e643e4963f015e4f44004817d0fae00ac2ca960d0106189c13483bf2b2e538c1e88115051a5da447682ed0a51020e66982b2801300c405783992c7e1f240138cbf002600e40af82770e0a1bfc1a7826701fa077cb9a800904920c1c33c829d073a561c4d784631c9a02dc4d083910fc61da4041856d153a4d6c55440839e22517475c40658062009c5528ab115a207bc13a4039804e00e4030859500ca00ae0138031008232fc0098437073258fc0578a3d27a2318c25c850f01062a2c46f8a8f11b62a1c2b6802a8107143c93891ab11525e6ca294039873219440ee80270e320abc37f80390d66146428b8cd900aa0884402867908ca064201cc03100c258fc05780830dfe18ac21b803100ca009c05786ff07a21b9c33083e329ce00e464b408384ee3f3c751943b0ece1deca408f5a80cb0e5c101403b8d764532018c02703aa005407a859900763dc4018803b004e075400a80f50b3204641d48160807700ec01381d5002a03d42cc817d072e35ea01dc02703aa005407a859902fe10dcad6803b02fa50549b891d1072e01f403d834d06c900ee013801502fe3dc40c28031872e1c4c6d1402f805e027a015c2a50d8e4cdc2df402987964d8a013c0290f920e643a0803b2c7e009c0328317062602bc1ea817b0061009e328839900761f243a080290dfe00ac0138805044203fc33c80a7010501961cc803b2c7e194415787c90e8200a437f811d0c560f54b53817d010e019428286850a0602cca5380b51e520b14257408781ca020a032c029073200ecb1f87c90e82194415783d52d4e05f409c81cd0cca1bfc08e80b507120194065811e80771f243a080290732135c37f8515010e2014332827d025a586c01d862b06561b941008205052a17f435b89ce810f145401491590f921d041cc808701060c4c0be4087805245643e487410732194437f862b0dca090c041817d2d4e099c17b829b19e9) (ReplayFast.packedGroup 6 0x457840af80022b3a056c00118ed029e0008c8a813f0004650409980022aca04ac0011471021e0008a66810700045534081800229ea03fc001159501b60008a9880cf0004546406580022442030c0011965017e0008ad280b700045fa405980023332026c0011845012e0008bea8093000456240478002162a021cbbf1e0e066402182bf00921b8cadc807b21861cfa021c0011ae62efc0cc86bf17c6010c9d58349236a3f547b294810efa1da4a1d8277209d010e840819f1f9d00f600080bb053e0274852403b8002413a01cccbb013a61fa01acb350063000459e8035003e22448ed8031166500d60008a25071a2cf2018c039165e00d43318a250062188c3048ad52e9a2caa01cca25006a00740e48ad4806b2ccc59f803515aa000459e8b3b08a6289201ac001167e2cf401a8b310a2a2cec36286cd035e215401c8b2f234e46a4acd8fc9165a228c998874f2ee6052201cc0010a2a2cf42c780d51672481c451918d0e9e2cb49ab800d146500d60008b3f167a2ccc9a28b3a80632ccc0008b31167a00d45968031165e064c59d403580022cf496d8b3a806300740e78ad4803f507ca028b3a802f0e4c0164009832a0006000800903aa03d2004c00103b6190c00f8719007200c4b248017001200ec7334009ac920004004843b20e2080cbce8081006a213200fc395007a47e4004801f2d06026caf3945700fa01ec1a68329050a451200fc0010062399c000839506f600e4018801f00124b3468f81d501da02c497a403d8002076c1ca803d0e26162401d8648807b00040188f708073005c01c403b8062190c00486ff2b0a5a0c4aa86672ed900e6000812300122de400f864300023054931936d116e16246608c75043e07b421d8bc28063018c000401f868a005e0ea80018072005c0008009003e0d3c8d0401f803e005c0008009144e01840188a24803f00040048a2e802f00040048a3a8003005c004803914d2007c327800126da122453e401f8072005c37f801f155229a455a86fb00262a3c234863f015e53fc5688acd000621a401d8a7c8073007c0c398a90081005e00f801700822a741ca96491496296c018c9a902be0ea200bc017029e005c37f80af0e3a00c4a7f8013007229c455791bb114e1f04308803b947a10ec20a403980721bfc057871d006216a439188a70f82005ca7f864300760e54b248a890c2228f421d87fd02a2118c649403b8e3a00c453c8a770b5a0d1c142943914e900e637f80af0e3a00c42d480130e4622943e888a719e246ac00b94ff0c7e49c44d486ab0a22144c0af9821082a06641d488d314ee02540f14017815e16a438e803114ba005c52a83952c92295c87c8469147a4d6c21d8c24802f1bfc52e80af29fe298c53288cf11961c74018801f04b632dc52b828514c218e407b801680570eac5fe401f803e00e401583dd000d00e63a08031003d00ae00f802b006100de2618827115d00c61ce81b1195206ca015c741003e14bc004802b0cce198433286632ace28f42ca8435075e07d4866402b8c86007c1ce8013001200dc34684eb0072475c0158031003a00ec01e839f14e203cc536403d94ba03cc52c403b9c5a29e201cc01f073a4fb40d94037803e0e7401b8a3d07420e9c9f68a54806f1a24128801f073a004c01580370366487c2fe951f28aa0f6c6cb40378056007c0d9868929be0c0c19980090056190c097800f003e2824128839d002614bc42c91d70d661b2c018801d006e065c8fc822500720ca435d806d1a1a3a1c1cf833714e229dc7dd8a6c806f1a24a6f85f906060ccc321852f086a314400f8a0904a20e7400486ff006e06e4baf80d7059e00e4b9584991f3100e6191815d011615a452e8a59266a298a01bc1bf00b204c46d4832905de57340f0862f04de0132018c643073a1bfc723801b02fa13640d2402b803e0e749f6401f806214bc009801f156a00ac01c90c10b3206640048a2f156200dc9f68a708073007c0188ab50dae004c2978009145e00ac558856d007200ec02d813b0876066401b8a70807700245178ab500f22a0c31f82ed0186004c39188a90ea2229c37c803b147a0bcc12b865d1b663a14432847f0b3d00ee55a872311461f640048643145e199c09d843b24ba29c44bd936b02be369201cc01f001200c455a8ab1002615b436b852f0e46228c3ec88a5104a28bc01590b70b2a166425c803920620bec1798a3d0876036c5388f0506fa096c1aa936b19fa10ca01cc0310a5e00ac009801f00122ad4558856d216e16640cc86d70e46229c3e08a2f0dfe0bc408786870d163aa485c90ad089600dc538843b072a458c51e825503ae19741638d0f24cd00de2b686d70e46228c3ec88a510aa209445387b906fa096cc07803706a900c600f802b002614bc3a0974f156215b452e90bb068e1aecbc5401f802600ac29780090c8600c401c856d003e1c5c86090bb039e51dc176852300363d9c966851f214e075c09280c30eee1de475792470076385c00e86bb1ef636a46589067009642cc1a588cc8077000c2ca8d9109723e84adb81b91e15007e01c80130ada00c4015852f00121d0400f8713007a00ec83e403d86fa60b467891ab258a018200fc03900621d0400180130ada143c015852f00121bfcbca837b217a16542cc8665007a42d417680672d82010c343805b01b6)))) (q (q (ReplayFast.packedGroup 6 0x4674020802503ce220c41181990702348c02580312cb22a2c8848ac280970664532809303ae0e04362856d0da250145e2845b23ee21840ec88e302550096558803114b900760128013003a01c403c4025816e00341c08013003a06cc03a401d816e03b405b800d070201c451e83cf00d2066400e805b006228dc1798025009500c61a38019006101e60068a3d074202dc1c08075819a41fa038c009016e00341c0801300e2033483f81dd2e360f74821902b0d161aec77f4071879a077202cc03b016e03f4004800d019a01640ee83cd01b25c6c83f8041073e021c01a8a5d0302296202cc0cd01fa38a483f873300b101a651e83a129a6021c01a8a650c7a0bccabc86c5011a0c2c51f405b80b602bcbd1809480b74a1c90b889d1f925964abc8ac280b3033484d404d84fe2972006c01314f21054026805b00b2003453e80810126031416d8a6a809b00340268a7c80b702043628a7880b329e45368a71001a29f40408103009b0104371870104f100360408a790d9a0034536805b011e29aa006ca79010200345359399112243a453c86cd01021b1438e93fd0e3e481c32e8a77147a0164020806926820132034ca790ada1b3404086c52732225c42a869680b30aa48da801a809b04140268078801b29c4040800d14ea1b249ab934111220104874920714ee10b453c804d019a25ba006d72300b2003202dc08114da196c38f88a30e9e29c48d29343144e016653c804d809a228c3a7808122124d5c53a404dab3629b438e84ff307a197451e80bb2725012e1a78a6501e20baa015caa5009a016402d8fc50016012c015405b809a2ec4015809f00b2013463080d316ce31f47108c9080b332445fe809f028e310a026c34503962c22025c00727a500ae04f8ca30056310c1c3813d17f900ae04f802b11461d3c9ab9421193a277c5b3402b8626328c04f985517625a1c0af8c910a4a00ac9d44031affa1b4c3628381073e0c349ee96f9031e1f3c3f6899f06720f9c089849103b208bc3c597510f9500a68d1874f182100962f98106803f0c5c18a826107de0b72003c6e300e200a43708025003e01a4003801b14c6034c52e81a114b1001e0128007003e01a4017803100960dec02880471a0d012e01486e1009a034c025838f016a02cc0d0805a809b02c41c7804a803f0094017803100521b8c2b68a65009a0e3c00f889123b6301c2b689192a2a2fcc0b1809315d5012e007872b212d001e017805900961b8c003938f05da51dc37087010d7601d439b84771fde26b497384d901521914023819c80eb47d418492a2800f1b8c9c782ed28ee1b842cb91f5044e0c240719469000e611c3d8404b80b20094018856900521b8436580d3009601d46028c0717da1edc21c89a30bca02445f240758c7a01d45f98bf10f6e4b6c2f285e717c2024696f80dc80eb143c0d094f10d8a3072025c0b50166016c28789071022388c6a9804a80b31b8c01280310e560bb439480590d761cb4a3b80291e7e21b44fb889108c6476c43881d514b9016601281d5010d00960178024806f59e4c03402583aa01440148025012200dc26d8707260e601a012c0750122009401b805903aa2ac43708ac900521b8c96c8a8b089e194c0e990c9152d01660ea8091006e1b8437186b5159228dc9a1889911221f048ed8611147a01649ff4091806e00a4362802f00a2075451b8a8b0716348c558408b8d7641ca017c02f2d4d01d6028804680b3057c109402580b21cac012804680b31cac39b86e30d6a01649ff94710d76397c04840598e561cdc37086e30d6a01d41bc933300b2404203ac72b0e6e1b8437194710d7651dc72f808a80b31acca388d1d12f500de06180d300b21cdc39a80290dc2029c056800b06d201d4057807f013201b42358036815b1cac0164075801602bc03f809900da28f403a917b115d029e02c87370d6a4ffc1b983790016099c01486e100a201fc04c8095147a039c0334061868e02ba02cc0290dc6042c39680c300b215b40288047217a435435d83db20e5016606980290dc2016403080a7120e0144056410ba3ae0f2c06140e78c7e0872014c0290dc601c6091801280531b8c01481d5010500a608786b501ce01c401481dc80e3042c35a80e72e621b8c088838b10da22743f9807082231b8c516410b8dc21ad4073973122961b8c1c6810b001e04443968b6527122c82073c6e306f60e4c08c80510b9e22743f981d500e3039c51680712701046602881d50d6a5cc41bd86e30b9e225c42a93ff0dc21b2c5528aa300e21b1497e81cf0dde2a8400d85e52b96190400e81771f321ff2088c86d11321ee440586e300a2292cb839201175600740e48ae0821f1b8c0a6410bad4e0e4c396800e82133bec00441078cc21904ae585c128625af42ee41059856075453541038a1e496441d882507ea2f14457889281ff164437187010a2a1b0c160827b084e4664274408b844e022a07ec0bb001d025e02f809715a103e67d7813321ba06ec0f490be81ef011c28c85170ca60efc31840f5a9fa011a000c00103d5033600080cc81e700040aa40f1800204da076c001037903ae0008e3881cf000460540e580024d9a06fc0012489035e000912a819f000482c40cb80020d9a061c001252902f6000890c817700043a140b780020e6a05ac001183d02ce0008c088163) (q (ReplayFast.packedGroup 6 0x21545eb894705ca02ecb2085e50211000e001801581120772001c34501be000c62b8c47002a114c23c8aef06a60b94bbc8c34802b0d14229817f08f2163c1a98c348007000c1ce8013868a037c1c39285009e5012001c34501be0e1c00994051122476c892800312da4a12001c34501be0e1c00a8383280a22448ed83bb2ef235c400186091801004e0be8138801b04ec00680170132005c00c805f008a02540098a3d05e64f8445587f3010e02bc05d893106f600b2009c01700260c4cb4383c702be021cb3b837b04da005c00c805f0756619c4d48cf100ce46ac43f84630b0a1aac03080368033005c0618019001a014400b80670106026400980d3015e0fdc036401982765e44006401783ba005c006802f0035005e00b8019001a00bc95d802b145a1b144c2889121d25e6c54e8a3d0c524ee200dc0170036050c517886d112243a4c338a5c803300640068027005e28ba00cc019004e005c01483ab0db221b444890e92f3649d48ec8a3d155e0aa45494029804e297200cc479001a009c00b802f00320eb455840278a2a005c009803f003600c4014910f0756228c52c9207004e298a01fc0170b5200340178019002e3214c38401783ba003400b805114d21914009801b0176025c0178ad1155228ec36294050da60d1c44b97490852215451e85692c821ff42f2805909264cf200bc0130036003400b80bb00825e44069800721961cbc2e784db0a1a22448ed803f14962a0c4d28a7e807f49c454e8a9308722ac200bc00d007e005c3628ad0802f003401f8017147621b444891db112e2154534800d007e2a3c00b8ab5019a4b145548ad1279a15a49be4045805e0032004c009019e00b2011ce991a5e1a52010c0570cc6010438080210dc251ecb8e8023016e03943239645120a07040258329062e01d4074807105ae0112025c32128620a4c153853f1311008e3318327065a50c4b64867d0045008602086630e02008419386b5001a3f4c1a480470c8a2372011c11b0095008602080570cc61c0405b864700d6096419483170236070403a97bd0046028c03b80e100fa0084a8f40778082031402240758c8e27ec13d87608047070402086632f7a586c051810100460112035c041016e191c331870104020a4c14c82052a3e586c03a872d079a241403581c080eb071c48a806a80af0104331870123d647bc9a386b5064e0ca405b829305320814c00924900ad01c603580712c1d015ea3b85fc801f015c007401980320252038c0a3137501ae05284c92c1d00be00b8647072600bc9a580ef017500be00b82670726458c17f802f079602ea017c2670726458c01783d4808b0034023804480d3129c02340659e5e380420682ab03e101760318040807b60c401e405b8a2e03ea021c6451329009e2c780d4800300040e186630e7e1ad401381571cf5009e331873f0d6a0c9a000c043018601748eb805b00024e3c9f2801b004e1a2c4d0405b8086070c23c4059819a4c7a026ccbb0cc21c3a025c349001901264f695848083001c2b2403f800e0f2c93740378756229445587d10fe635ac1f3820905e247b201ac299065100c600d8029222100764a680a102f60454982401981a200640f684790036007401488a314760ec467d40258e5e02da00cc025003211e400d81a716c2348c5ab803100a22d22018c0190a1e0e8c0b58344804b069c0f24019806a28bc00e8b6d004a2d1c43380192e662c8a012cb6d0d8a2dacbc8803716bd007651781c915ad006e00d838b071a0e041bd801d00ee00945178a3714524e6444891db258a28b401f80070062059a01fc01b003a0e34012838b145228bc1bd8a3b03ba4fbc7e281b0804b0dec01296a9000e1cbc01f80c7078500c60af9242803b006c00e8051004b02ec00b401d87160e340a5401b871a00360098059003a0134036804b0e0202bc006805b00821b8c0188099009215a428a86c3010e0c2c18a8317004a5eac5dc85610826049c4cf87d31026073c00d971b035a06dc51e865f0502454c03f806701563162012c0250095012600980af010e1b8c38086d3068e07443618067062a0c5c329910900d6012436393cd1112198c0cd876310be09a451e9657191a01fa02dc01300b20074026806d009602bc006856d0da2016c03f806900921b1c03285e52d920824043830d073e0d1c1ae980680cb0074057801300d2012436385a1009a01b4368856d00ca02f400686fd0dda220c44091a3103a0264235850f178a290c8fb988d166e21dc20b816d02de0c3c3a58dbd164901a600e80af009a01b402c856d00b65c3c03f405b8da2268c02494a70bca438c711885f0d3a5c92026c04b02a6012c380804d0036201400e80af0096024c1a380c50b2619bc02d80ff0081016e0238013015e14bc2b6808b008e4352026c199003a030a025c01d01d500c61d083a30319009600e859101850076009801d00960034568827f1561007620a801d004a0bfc131800d0702066406c83cd2e3647b4020820900b62a5c5328ab1300a348c3648a8b15865c8c7dd8ac8804b00c41e7802480970034001804d14d100c60068a3d003a066403480312cb22b0cb87804a80d30e841c08a650126296452e815b3136501202dc6c50062296422d8a5c804b009451e404b83ce216c018965915925b2c56140258cc6003400e84150332) (ReplayFast.packedGroup 5 0x2403181c70aa6049c4d98005005a0da40ba8177116e004416e81831dae0bf40074011808e03e2007c06309ce0042002c0030002001c02e80bb005a0da400480630cce003c1818301000a26cc1778053069a10946d4401180c602ec6c3968f068a2fbcc0c8c88800b003c00096190cce000c003805d0176002403181ab01b600142af88b722d24a7a002d75d000600b400080470af615e4002800a801f199c0008003000e017405d800902ee0c4c5728073230a06ac0078011048a0904194401181760ac2007c0630006157c10781b5021a33da003c0030e060004007800700a259348cf86f5008e00cc050806300225eaa001c1d50005003e007817d0001003e05d800e802300041ce8479022e3e0404d81692281003e000800f06c600b2007c479000227340078063129a1afcbae400f800200b41b489cd003e000400e84788017000438196a7062600b4ac2802328d21f540658695009a57348fe40018002004405d8cc68003002c00080471c010006007800b0c8e000400a86310022005c574801a802b004400796a90cce011c00c400b8022003c03181dd2d5200043a980150cce31a400540158022005c00080151c0202ec02140158002004400b80bb0e1d004600b800f00c6191c00087010cc6066c00a80110042276c91f402188ea11cc130800f2d5200047978e0100ca01bc06b9069261900460078063002a198c38080471e5e38040328011107e2e7cad082ed019205942954017801e018cb54830705fe005c38086630042011c41f8e0080430004007864703ba5aa417f80170336198c3808305018a11d4239819104c2512c01a935080332e4c1e88daa802f003c78e800b172600f4090400f801e02dc03181dd008202ec6c5400f80024edc01d8f2f0692018c07e89090cc61adc023400b87a22e4c6db4001801e0004005834900c656140e281dc80170004313862d016e09cc00580c1138203cc05d80388017077402e80bb0c910006007800b0c5e189c316802f04d21d8c5c981dd00c60714bd5800100921ad41498e010652011ca1f80c501c1003e31786270c5a003c0ee802704ca018c00c8f2f06920a4403480bf002e41a4b0d401984d218bc313862d052e1924700872d008e03dc0a080c500320b04010941d00b5009e00781dd00ba0f3405b8349016e4d3404e943f24bd003e05d8cf306c20f4413180b68017003c05d81210016077402080b7052e36da007c00f217e011cb16818a803f166c3a98046803702ec6c440198c56007c2944017808e03d405c80548027011c2d9975c800700541a280df24c6005400183a50025000e1a286c5002a000c08292e1112e))) (q (ReplayFast.packedGroup 2 0x1c0c9dd8753002500160018001000e017405d802d06d2018c381800503565614005855f0a2a22dcbae8529010a011a005c0052b0a0004003800300ba02ec00481772eba000c023857b0af2043400540058002000c003805d017600240168063038e00142a08f850049001600187030626001c000805d0176) (q (ReplayFast.packedGroup 1 0xc01780030002001c0bb805d0176018c016800906d200140078b0500f64504005400f800e000c02e8005000202ec016836900125614005c00300ba) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38862 : (runProg 6 (evenMask 217) (s38862,get4 s38862 0) p38862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h74 h78 h90 h91 h96 h106 h109 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s38862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7593 u46 46),(R u1 Z4 1)⟩,⟨(R u90 Z901 90),(R Z4722 u124 124),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1736 u42 42),(R (R (R Z5481 u91 91) u109 109) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2722 53),Z6570,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3858,(R Z7738 u47 47),(R u68 Z171 68)⟩,⟨Z1096,(R Z4840 u78 78),Z1096,Z1096⟩,⟨Z1931,(R Z5732 u112 112),Z1931,Z1931⟩,⟨(R u120 Z2900 120),(R Z6814 u46 46),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4031 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1215 120),Z4978,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2060,Z6058,Z2060,Z2060⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6998 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4342 u91 91) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1504 32),Z5185,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6361,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3420,(R Z7187 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3716,Z7641,(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R Z4750 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,(R Z5502 u91 91),Z1790,Z1790⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R (R Z7767 u47 47) u64 64),(R u65 Z212 65)⟩,⟨Z1117,(R Z4870 u78 78),Z1117,Z1117⟩,⟨Z1962,(R Z5814 u124 124),Z1962,Z1962⟩,⟨(R u57 Z2920 57),(R Z6844 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4056,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u90 Z1319 90),Z5064,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u106 Z2167 106),(R Z6118 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3233 u64 64),(R Z7044 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4410 u124 124),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1555 32),(R Z5232 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6422,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,(R Z7264 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R Z7670 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4772 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5553,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6706 u47 47) u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z3980 u78 78),(R (R Z7795 u47 47) u64 64),(R Z279 u78 78)⟩,⟨Z1146,(R Z4889 u78 78),Z1146,Z1146⟩,⟨(R Z2001 u47 47),(R Z5846 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2944 121),(R (R Z6882 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨Z2219,Z6178,Z2219,Z2219⟩,⟨(R u120 Z3292 120),(R Z7108 u74 74),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4596 u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1572,(R Z5296 u112 112),Z1572,Z1572⟩,⟨(R Z2608 u122 122),(R Z6482 u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3540,Z7343,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3792,Z7700,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R (R Z4807 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),Z5586,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6742 u74 74),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z330,(R Z4004 u78 78),Z330,Z330⟩,⟨Z1174,Z4928,Z1174,Z1174⟩,⟨Z2024,Z5989,Z2024,Z2024⟩,⟨(R u121 Z3036 121),(R Z6916 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z602,Z4198,Z602,Z602⟩,⟨Z1475,(R Z5158 u112 112),Z1475,Z1475⟩,⟨Z2238,Z6254,Z2238,Z2238⟩,⟨Z3359,(R Z7139 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R Z4654 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5443 u91 91),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2662,Z6533,Z2662,Z2662⟩,⟨Z3596,(R (R Z7396 u47 47) u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R Z7604 u64 64),(R u1 Z11 1)⟩,⟨Z917,(R Z4734 u78 78),Z917,Z917⟩,⟨(R u106 Z1746 106),(R (R Z5486 u91 91) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2726 53),(R Z6590 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3862,(R Z7747 u64 64),Z175⟩,⟨Z1101,(R Z4844 u78 78),Z1101,Z1101⟩,⟨(R Z1946 u46 46),(R Z5737 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2904 120),(R Z6825 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4039 u78 78) u124 124),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1229 u96 96),(R Z5026 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2072 120),Z6070,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3180 u64 64),(R Z7006 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4362 u91 91),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u32 Z1514 32),(R Z5213 u91 91),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u106 Z2391 106),Z6374,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3427,(R Z7226 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7646,(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R Z4756 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1803,Z5523,Z1803,Z1803⟩,⟨(R u117 Z2747 117),Z6654,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R Z7779 u47 47),(R u65 Z219 65)⟩,⟨Z1121,(R Z4875 u78 78),Z1121,Z1121⟩,⟨Z1966,(R (R (R Z5820 u109 109) u112 112) u124 124),Z1966,Z1966⟩,⟨(R u57 Z2927 57),Z6851,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5071,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6130 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3242,(R (R Z7052 u64 64) u74 74),Z3242,Z3242⟩⟩,⟨⟨Z717,(R Z4486 u112 112),Z717,Z717⟩,⟨(R u32 Z1559 32),Z5256,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6438 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7284 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R Z7678 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4777 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R (R Z5563 u109 109) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),Z6719,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z302,(R Z3984 u78 78),(R (R Z7827 u46 46) u47 47),Z302⟩,⟨Z1154,(R (R Z4895 u78 78) u124 124),Z1154,Z1154⟩,⟨Z2007,(R Z5860 u124 124),Z2007,Z2007⟩,⟨(R u57 Z2951 57),(R Z6892 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4142,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,(R Z5108 u112 112),Z1404,Z1404⟩,⟨Z2223,Z6198,Z2223,Z2223⟩,⟨Z3321,(R Z7118 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4612 u124 124),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1594,Z5305,Z1594,Z1594⟩,⟨Z2623,(R Z6491 u64 64),Z2623,Z2623⟩,⟨Z3548,(R Z7352 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R Z7711 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),(R (R Z5680 u109 109) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),(R Z6746 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4016 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1178,(R Z4954 u91 91),Z1178,Z1178⟩,⟨Z2029,Z6002,Z2029,Z2029⟩,⟨Z3066,(R Z6931 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z611,(R Z4222 u109 109),Z611,Z611⟩,⟨Z1481,Z5163,Z1481,Z1481⟩,⟨Z2242,Z6270,Z2242,Z2242⟩,⟨Z3376,(R (R Z7157 u64 64) u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R Z4666 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R (R Z5451 u91 91) u124 124),Z1659,Z1659⟩,⟨Z2670,Z6545,Z2670,Z2670⟩,⟨Z3613,(R Z7521 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R (R Z7629 u46 46) u64 64),(R u1 Z15 1)⟩,⟨Z930,(R Z4740 u78 78),Z930,Z930⟩,⟨Z1761,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1761,Z1761⟩,⟨(R u53 Z2732 53),Z6602,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3873,(R Z7756 u47 47),(R u1 Z186 1)⟩,⟨Z1105,(R Z4850 u78 78),Z1105,Z1105⟩,⟨(R Z1950 u46 46),(R (R Z5793 u109 109) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2908 120),Z6832,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4043 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R Z5037 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),(R Z6086 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3199,(R Z7028 u47 47),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z663 16),Z4374,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1525 u26 26),(R Z5220 u91 91),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2446,Z6394,Z2446,Z2446⟩,⟨Z3443,(R Z7244 u46 46),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,Z7655,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z4761 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5533,Z1814,Z1814⟩,⟨(R u117 Z2752 117),(R Z6670 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z248,Z3950,(R Z7784 u47 47),Z248⟩,⟨Z1125,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1125,Z1125⟩,⟨Z1971,(R Z5826 u109 109),Z1971,Z1971⟩,⟨(R u121 Z2936 121),(R Z6865 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z520,(R Z4094 u112 112),Z520,Z520⟩,⟨Z1347,(R Z5093 u91 91),Z1347,Z1347⟩,⟨Z2193,(R Z6150 u74 74),Z2193,Z2193⟩,⟨Z3246,(R (R Z7065 u47 47) u74 74),Z3246,Z3246⟩⟩,⟨⟨Z745,(R Z4522 u109 109),Z745,Z745⟩,⟨(R u32 Z1563 32),(R Z5282 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2560,Z6454,Z2560,Z2560⟩,⟨Z3505,(R Z7290 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4782 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R Z5567 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2788 117),(R Z6730 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z315,(R (R Z3992 u78 78) u91 91),(R (R Z7839 u46 46) u64 64),Z315⟩,⟨Z1160,(R (R Z4902 u78 78) u124 124),Z1160,Z1160⟩,⟨Z2012,Z5954,Z2012,Z2012⟩,⟨(R u57 Z3002 57),Z6901,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4161 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1450,Z5113,Z1450,Z1450⟩,⟨Z2228,Z6214,Z2228,Z2228⟩,⟨Z3337,(R (R Z7127 u64 64) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4622 u109 109) u112 112),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5419 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2646,Z6498,Z2646,Z2646⟩,⟨Z3575,(R Z7361 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R Z7726 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R Z4818 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R (R Z5690 u112 112) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2847 117),(R Z6763 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4022 u78 78) u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1182,(R Z4964 u91 91),Z1182,Z1182⟩,⟨Z2035,(R Z6018 u47 47),Z2035,Z2035⟩,⟨(R Z3075 u64 64),Z6976,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z620,(R Z4241 u124 124),Z620,Z620⟩,⟨Z1495,(R Z5172 u112 112),Z1495,Z1495⟩,⟨Z2261,(R Z6282 u47 47),Z2261,Z2261⟩,⟨Z3385,(R (R (R Z7167 u46 46) u47 47) u74 74),Z3385,Z3385⟩⟩,⟨⟨(R Z885 u26 26),(R Z4671 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1692 65),(R Z5459 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2690,(R Z6554 u46 46),Z2690,Z2690⟩,⟨Z3617,Z7576,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7637,(R u65 Z20 65)⟩,⟨Z940,(R Z4745 u78 78),Z940,Z940⟩,⟨Z1782,(R Z5497 u91 91),Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z6618 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R Z7762 u64 64),(R u65 Z202 65)⟩,⟨Z1113,(R Z4857 u78 78),Z1113,Z1113⟩,⟨Z1955,(R Z5800 u112 112),Z1955,Z1955⟩,⟨(R u57 Z2914 57),(R Z6838 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4047 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5042,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6100 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3206 u122 122),(R Z7034 u47 47),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z705,(R Z4393 u112 112),Z705,Z705⟩,⟨(R u90 Z1544 90),Z5226,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6409,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3470,(R Z7254 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,Z7660,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4766 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z264,(R Z3975 u78 78),Z7789,Z264⟩,⟨Z1129,(R (R Z4884 u78 78) u112 112),Z1129,Z1129⟩,⟨Z1977,(R Z5841 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2940 121),(R Z6875 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z541,Z4104,Z541,Z541⟩,⟨Z1363,(R Z5097 u91 91),Z1363,Z1363⟩,⟨Z2213,(R Z6162 u74 74),Z2213,Z2213⟩,⟨Z3258,(R (R Z7103 u46 46) u74 74),Z3258,Z3258⟩⟩,⟨⟨Z749,(R Z4542 u124 124),Z749,Z749⟩,⟨Z1567,(R Z5291 u109 109),Z1567,Z1567⟩,⟨Z2585,Z6466,Z2585,Z2585⟩,⟨Z3531,Z7333,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3784,Z7691,(R u4 Z145 4)⟩,⟨(R u53 Z1030 53),(R (R Z4802 u78 78) u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1859 68),Z5572,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z6736 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z322,(R Z3996 u78 78),(R (R Z7847 u47 47) u64 64),Z322⟩,⟨Z1166,(R Z4914 u112 112),Z1166,Z1166⟩,⟨Z2018,Z5974,Z2018,Z2018⟩,⟨(R u57 Z3012 57),Z6910,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4182,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,(R Z5135 u124 124),Z1471,Z1471⟩,⟨Z2234,Z6242,Z2234,Z2234⟩,⟨Z3352,(R (R Z7133 u46 46) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4648 u109 109),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1611 32),(R Z5425 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2658,Z6514,Z2658,Z2658⟩,⟨Z3591,(R Z7387 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3837,(R Z7730 u47 47),(R u68 Z167 68)⟩,⟨Z1087,(R (R Z4823 u78 78) u124 124),Z1087,Z1087⟩,⟨(R u117 Z1913 117),(R Z5706 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2894 120),(R Z6776 u47 47),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4026 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u32 Z1193 32),(R Z4971 u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2053 u56 56),Z6034,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6989 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4252,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1499,(R Z5177 u112 112),Z1499,Z1499⟩,⟨(R u106 Z2270 106),(R Z6292 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3413,(R (R (R Z7171 u47 47) u64 64) u74 74),Z3413,Z3413⟩⟩,⟨⟨(R Z890 u26 26),(R Z4682 u124 124),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1706,(R (R Z5474 u91 91) u112 112),Z1706,Z1706⟩,⟨(R u120 Z2704 120),(R Z6565 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3633,(R Z7585 u47 47),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7594 u47 47),(R u1 Z5 1)⟩,⟨(R u90 Z905 90),(R Z4726 u124 124),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1738 u42 42),(R (R Z5482 u91 91) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2723 53),Z6574,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3859,(R Z7740 u64 64),(R u68 Z172 68)⟩,⟨Z1097,(R (R Z4841 u78 78) u109 109),Z1097,Z1097⟩,⟨Z1937,(R Z5733 u112 112),Z1937,Z1937⟩,⟨(R u120 Z2901 120),Z6819,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4032 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1218 120),(R Z4995 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2062 120),Z6061,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4344 u91 91) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1508,(R Z5190 u124 124),Z1508,Z1508⟩,⟨(R (R Z2319 u46 46) u47 47),Z6362,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3422,Z7220,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7642 u64 64),(R u65 Z25 65)⟩,⟨Z966,(R Z4751 u78 78),Z966,Z966⟩,⟨Z1796,(R (R Z5506 u91 91) u124 124),Z1796,Z1796⟩,⟨(R u117 Z2743 117),(R Z6638 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R Z7768 u64 64),(R u65 Z213 65)⟩,⟨Z1118,(R Z4871 u78 78),Z1118,Z1118⟩,⟨Z1963,(R Z5815 u124 124),Z1963,Z1963⟩,⟨(R u57 Z2921 57),(R Z6845 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4064 u91 91),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1325 90),(R Z5065 u109 109),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u106 Z2173 106),(R Z6122 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7048 u74 74),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z711 16),Z4414,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1556 32),Z5233,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6426,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,(R Z7275 u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,Z7671,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4773 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z5556 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z6708 u47 47) u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z280 u78 78),(R Z3981 u78 78),Z7797,(R Z280 u78 78)⟩,⟨Z1150,(R (R Z4891 u78 78) u124 124),Z1150,Z1150⟩,⟨(R Z2003 u47 47),(R (R Z5850 u112 112) u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6884 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z548 4),Z4122,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1399 32),Z5104,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2220,Z6182,Z2220,Z2220⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7114 u46 46) u74 74),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z754 u80 80),Z4600,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1573,(R Z5297 u112 112),Z1573,Z1573⟩,⟨(R Z2611 u122 122),Z6486,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3543,Z7344,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3793,(R Z7701 u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z5656 u112 112),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6743 u74 74),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z332,(R Z4005 u78 78),Z332,Z332⟩,⟨Z1175,(R Z4930 u112 112),Z1175,Z1175⟩,⟨Z2026,Z5990,Z2026,Z2026⟩,⟨(R u121 Z3037 121),Z6923,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z603,Z4199,Z603,Z603⟩,⟨Z1476,Z5159,Z1476,Z1476⟩,⟨Z2239,Z6260,Z2239,Z2239⟩,⟨Z3372,(R (R Z7141 u46 46) u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z4656 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5445 u91 91),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2665,Z6537,Z2665,Z2665⟩,⟨Z3602,Z7504,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7617 u64 64),(R u1 Z12 1)⟩,⟨Z922,(R (R Z4736 u78 78) u91 91),Z922,Z922⟩,⟨(R u106 Z1749 106),(R (R Z5487 u91 91) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2728 53),(R Z6592 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3864,(R Z7750 u46 46),(R u1 Z176 1)⟩,⟨Z1102,(R (R Z4846 u78 78) u124 124),Z1102,Z1102⟩,⟨Z1947,(R Z5750 u124 124),Z1947,Z1947⟩,⟨(R u120 Z2905 120),(R Z6828 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z387,(R (R Z4040 u78 78) u124 124),Z387,Z387⟩,⟨Z1235,(R (R Z5029 u109 109) u112 112),Z1235,Z1235⟩,⟨(R Z2078 u112 112),Z6074,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7008 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z657,(R Z4364 u91 91),Z657,Z657⟩,⟨(R u32 Z1515 32),(R (R Z5214 u91 91) u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6378,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3428,Z7229,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7648 u46 46),(R u65 Z30 65)⟩,⟨Z970,(R Z4757 u78 78),Z970,Z970⟩,⟨Z1805,(R Z5525 u112 112),Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R Z6658 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z3886,Z7780,Z225⟩,⟨Z1122,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1122,Z1122⟩,⟨Z1968,(R (R Z5821 u109 109) u112 112),Z1968,Z1968⟩,⟨(R u57 Z2928 57),(R Z6852 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z514,Z4080,Z514,Z514⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z5088 u91 91),(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6138 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z3243,(R Z7058 u74 74),Z3243,Z3243⟩⟩,⟨⟨Z742,Z4490,Z742,Z742⟩,⟨(R u32 Z1560 32),Z5259,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,(R Z7286 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R Z7679 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4778 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),(R Z5564 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),Z6722,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z303,(R (R Z3989 u78 78) u91 91),(R (R Z7829 u46 46) u64 64),Z303⟩,⟨Z1156,(R Z4896 u78 78),Z1156,Z1156⟩,⟨Z2008,(R Z5861 u124 124),Z2008,Z2008⟩,⟨Z2999,(R (R Z6897 u46 46) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4146,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1412 32),Z5109,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2224,Z6202,Z2224,Z2224⟩,⟨Z3323,(R Z7122 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z762 16),Z4614,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1595,(R Z5310 u124 124),Z1595,Z1595⟩,⟨Z2634,(R Z6492 u64 64),Z2634,Z2634⟩,⟨Z3550,Z7353,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3805,(R Z7714 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z4814 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R (R Z5684 u109 109) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),(R (R Z6747 u64 64) u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4017 u78 78) u109 109),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1179,(R Z4957 u91 91),Z1179,Z1179⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨Z3072,(R Z6967 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z615,(R Z4226 u112 112),Z615,Z615⟩,⟨Z1484,(R (R Z5165 u109 109) u112 112),Z1484,Z1484⟩,⟨Z2247,Z6274,Z2247,Z2247⟩,⟨Z3378,(R (R Z7159 u46 46) u74 74),Z3378,Z3378⟩⟩,⟨⟨Z859,(R Z4668 u112 112),Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5452 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,Z6546,Z2675,Z2675⟩,⟨Z3614,(R Z7530 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R (R Z7631 u47 47) u64 64),(R u1 Z16 1)⟩,⟨Z932,(R Z4742 u78 78),Z932,Z932⟩,⟨Z1765,(R (R Z5492 u91 91) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6606,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3874,(R Z7758 u64 64),(R u1 Z188 1)⟩,⟨Z1107,(R (R Z4851 u78 78) u109 109),Z1107,Z1107⟩,⟨Z1951,(R Z5796 u112 112),Z1951,Z1951⟩,⟨(R u120 Z2909 120),Z6834,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4044 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5039 u112 112) u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2102 57),(R Z6090 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3200,(R Z7030 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u16 Z664 16),Z4378,(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R u90 Z1531 90),(R Z5221 u91 91),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2447,(R Z6398 u64 64),Z2447,Z2447⟩,⟨Z3445,(R Z7245 u47 47),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R Z7656 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z4762 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,(R Z5534 u109 109),Z1815,Z1815⟩,⟨Z2753,(R Z6678 u47 47),Z2753,Z2753⟩⟩,⟨⟨Z249,Z3954,(R Z7786 u64 64),Z249⟩,⟨Z1126,(R (R Z4881 u78 78) u109 109),Z1126,Z1126⟩,⟨Z1973,(R (R Z5835 u109 109) u124 124),Z1973,Z1973⟩,⟨(R u121 Z2937 121),(R Z6868 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z526,(R Z4096 u112 112),Z526,Z526⟩,⟨Z1349,(R (R Z5094 u91 91) u109 109),Z1349,Z1349⟩,⟨Z2198,(R (R Z6154 u46 46) u74 74),Z2198,Z2198⟩,⟨Z3247,(R (R Z7067 u64 64) u74 74),Z3247,Z3247⟩⟩,⟨⟨Z746,(R Z4526 u112 112),Z746,Z746⟩,⟨Z1564,Z5283,Z1564,Z1564⟩,⟨Z2576,Z6457,Z2576,Z2576⟩,⟨Z3506,(R (R Z7291 u47 47) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R (R Z7686 u47 47) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4783 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R (R Z5569 u112 112) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2789 117),(R Z6731 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z316,(R Z3993 u78 78),(R (R Z7841 u47 47) u64 64),Z316⟩,⟨Z1161,(R Z4903 u78 78),Z1161,Z1161⟩,⟨Z2013,(R Z5958 u74 74),Z2013,Z2013⟩,⟨(R u57 Z3003 57),Z6904,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4163 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1464,Z5129,Z1464,Z1464⟩,⟨Z2230,(R Z6218 u46 46),Z2230,Z2230⟩,⟨Z3339,(R Z7128 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R Z4624 u109 109) u112 112),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5422 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2647,Z6502,Z2647,Z2647⟩,⟨Z3577,(R Z7366 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R (R Z7727 u46 46) u47 47),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z4819 u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5691 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2848 117),Z6769,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4023 u78 78) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1184 32),(R Z4965 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2041,Z6022,Z2041,Z2041⟩,⟨(R Z3077 u64 64),(R Z6978 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z621,(R Z4242 u124 124),Z621,Z621⟩,⟨Z1496,(R Z5173 u112 112),Z1496,Z1496⟩,⟨(R Z2264 u42 42),(R Z6284 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3386,(R (R Z7168 u46 46) u74 74),Z3386,Z3386⟩⟩,⟨⟨Z887,(R Z4672 u112 112),Z887,Z887⟩,⟨(R u65 Z1698 65),(R (R Z5461 u91 91) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2693 120),(R Z6557 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3619,(R Z7577 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7638,(R u65 Z21 65)⟩,⟨Z941,(R Z4746 u78 78),Z941,Z941⟩,⟨Z1787,(R Z5498 u91 91),Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z6622,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R (R Z7763 u46 46) u47 47),(R u65 Z206 65)⟩,⟨Z1114,(R Z4858 u78 78),Z1114,Z1114⟩,⟨Z1957,(R Z5801 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2916 57),Z6839,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4048 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5055 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z6102 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3209 u122 122),(R (R Z7035 u47 47) u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u16 Z706 16),(R Z4394 u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5227 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6410,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3471,(R Z7256 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R Z7663 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4767 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5541,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),(R Z6694 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3976 u78 78),(R Z7790 u64 64),(R Z275 u78 78)⟩,⟨Z1134,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1134,Z1134⟩,⟨Z1984,(R Z5842 u112 112),Z1984,Z1984⟩,⟨(R u121 Z2941 121),(R (R Z6878 u46 46) u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4112 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1364,(R (R Z5099 u91 91) u124 124),Z1364,Z1364⟩,⟨(R Z2215 u47 47),(R (R Z6166 u64 64) u74 74),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3259,(R (R Z7104 u47 47) u74 74),Z3259,Z3259⟩⟩,⟨⟨Z750,Z4546,Z750,Z750⟩,⟨Z1568,(R Z5292 u112 112),Z1568,Z1568⟩,⟨Z2599,Z6470,Z2599,Z2599⟩,⟨Z3533,Z7334,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,(R Z7693 u46 46),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R (R Z4804 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z6738 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z327,(R Z4001 u78 78),(R (R Z7849 u46 46) u47 47),Z327⟩,⟨Z1167,(R Z4922 u91 91),Z1167,Z1167⟩,⟨Z2020,Z5978,Z2020,Z2020⟩,⟨(R u57 Z3013 57),Z6912,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4194 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z5136,Z1472,Z1472⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨Z3353,(R (R Z7134 u47 47) u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z780 16),(R Z4649 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5428 u91 91) u124 124),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2659,(R Z6518 u46 46),Z2659,Z2659⟩,⟨Z3593,(R Z7391 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R (R Z7731 u47 47) u64 64),(R u68 Z168 68)⟩,⟨Z1088,(R Z4824 u78 78),Z1088,Z1088⟩,⟨(R Z1919 u109 109),(R Z5718 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2895 120),(R Z6778 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4027 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1196 32),(R Z4972 u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2055 u56 56),Z6038,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4314 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1500,(R Z5180 u124 124),Z1500,Z1500⟩,⟨(R u106 Z2272 106),Z6350,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3415,Z7179,Z3415,Z3415⟩⟩,⟨⟨(R u90 Z892 90),Z4686,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1712,(R Z5476 u91 91),Z1712,Z1712⟩,⟨(R u120 Z2705 120),(R Z6566 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3637,Z7586,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R Z7601 u46 46),(R u1 Z7 1)⟩,⟨(R u90 Z908 90),Z4732,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u106 Z1743 106),(R (R Z5483 u91 91) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2724 53),Z6578,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3860,Z7743,(R u68 Z173 68)⟩,⟨Z1098,(R (R Z4842 u78 78) u112 112),Z1098,Z1098⟩,⟨Z1940,(R (R Z5735 u112 112) u124 124),Z1940,Z1940⟩,⟨(R u120 Z2902 120),Z6820,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4037 u78 78) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1221 120),(R Z5005 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 Z2066 120),Z6062,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3158,Z7004,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z653 16),(R Z4346 u91 91),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1509,(R Z5208 u91 91),Z1509,Z1509⟩,⟨(R Z2320 u46 46),Z6366,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,(R Z7223 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7643,(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z4753 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,(R (R Z5507 u91 91) u124 124),Z1799,Z1799⟩,⟨(R u117 Z2744 117),(R Z6642 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3883,(R Z7772 u46 46),(R u65 Z214 65)⟩,⟨Z1119,(R (R Z4873 u78 78) u124 124),Z1119,Z1119⟩,⟨Z1964,(R (R Z5817 u109 109) u112 112),Z1964,Z1964⟩,⟨(R u57 Z2922 57),Z6846,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4068,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5066 u112 112),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6126 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7049 u46 46) u74 74),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z713 16),Z4418,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1557 32),Z5234,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6430,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3493,(R Z7280 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7672 u64 64),Z88⟩,⟨(R u68 Z1004 68),(R Z4775 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6710 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z281,(R Z3982 u78 78),(R Z7824 u47 47),Z281⟩,⟨Z1151,(R Z4892 u78 78),Z1151,Z1151⟩,⟨Z2004,(R (R Z5851 u112 112) u124 124),Z2004,Z2004⟩,⟨(R u57 Z2947 57),(R Z6888 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4130 u91 91),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1400 32),Z5106,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2221,Z6190,Z2221,Z2221⟩,⟨Z3317,(R (R Z7115 u47 47) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z755 u80 80),Z4604,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1579,(R Z5300 u124 124),Z1579,Z1579⟩,⟨Z2613,(R Z6489 u64 64),Z2613,Z2613⟩,⟨Z3545,(R Z7349 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R Z7702 u47 47),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R Z5673 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6744 u46 46) u74 74),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z333,(R Z4006 u78 78),Z333,Z333⟩,⟨Z1176,Z4936,Z1176,Z1176⟩,⟨Z2027,Z5994,Z2027,Z2027⟩,⟨(R u121 Z3039 121),(R Z6928 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z605,Z4206,Z605,Z605⟩,⟨Z1478,Z5160,Z1478,Z1478⟩,⟨Z2240,Z6262,Z2240,Z2240⟩,⟨Z3373,(R (R Z7142 u47 47) u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4662 u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R Z5446 u91 91) u109 109),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2666,Z6538,Z2666,Z2666⟩,⟨Z3609,(R Z7511 u64 64),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R Z7624 u47 47),(R u1 Z13 1)⟩,⟨Z926,(R Z4737 u78 78),Z926,Z926⟩,⟨(R u106 Z1752 106),(R (R Z5488 u91 91) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2729 53),Z6594,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,(R Z7753 u64 64),(R u1 Z180 1)⟩,⟨Z1103,(R Z4847 u78 78),Z1103,Z1103⟩,⟨(R Z1948 u46 46),(R Z5751 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2906 120),Z6829,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4041 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5035 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7021 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z658,(R Z4366 u91 91),Z658,Z658⟩,⟨(R u32 Z1516 32),(R (R Z5215 u91 91) u112 112),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2444,(R Z6386 u46 46),Z2444,Z2444⟩,⟨Z3430,(R Z7235 u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7649 u47 47),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z4759 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,(R Z5529 u124 124),Z1808,Z1808⟩,⟨(R u117 Z2750 117),(R Z6662 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,Z3907,Z7782,Z228⟩,⟨Z1123,(R (R Z4877 u78 78) u109 109),Z1123,Z1123⟩,⟨Z1969,(R (R Z5822 u109 109) u112 112),Z1969,Z1969⟩,⟨(R u57 Z2929 57),(R Z6853 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),(R Z5090 u91 91),(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6142 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z3244,(R Z7059 u74 74),Z3244,Z3244⟩⟩,⟨⟨Z743,(R Z4502 u124 124),Z743,Z743⟩,⟨(R u32 Z1561 32),(R Z5261 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R (R Z7287 u46 46) u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R Z7681 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4779 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R Z5565 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),Z6725,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z304,(R (R Z3990 u78 78) u91 91),(R (R Z7831 u47 47) u64 64),Z304⟩,⟨Z1157,(R Z4897 u78 78),Z1157,Z1157⟩,⟨Z2009,(R Z5866 u124 124),Z2009,Z2009⟩,⟨(R u57 Z3000 57),(R (R Z6898 u47 47) u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4154,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5110,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨Z3327,(R (R Z7124 u46 46) u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u16 Z767 16),Z4620,(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1599,(R Z5311 u124 124),Z1599,Z1599⟩,⟨Z2635,Z6493,Z2635,Z2635⟩,⟨Z3572,(R Z7358 u46 46),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R Z7719 u46 46),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R Z4815 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z5687 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),Z6757,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4018 u78 78) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1180,(R (R Z4959 u91 91) u112 112),Z1180,Z1180⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨(R Z3073 u64 64),(R Z6970 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z618,(R Z4228 u112 112),Z618,Z618⟩,⟨Z1485,(R (R Z5169 u109 109) u124 124),Z1485,Z1485⟩,⟨Z2248,(R Z6278 u46 46),Z2248,Z2248⟩,⟨Z3382,(R (R Z7162 u64 64) u74 74),Z3382,Z3382⟩⟩,⟨⟨Z864,(R Z4669 u112 112),Z864,Z864⟩,⟨(R u1 Z1672 1),(R (R Z5456 u91 91) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,Z6549,Z2681,Z2681⟩,⟨Z3615,Z7567,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3686,Z7633,(R u1 Z17 1)⟩,⟨Z935,(R (R Z4743 u78 78) u109 109),Z935,Z935⟩,⟨Z1770,(R (R Z5493 u91 91) u112 112),Z1770,Z1770⟩,⟨(R u53 Z2736 53),Z6610,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3875,(R Z7759 u46 46),(R u1 Z192 1)⟩,⟨Z1108,(R (R Z4852 u78 78) u112 112),Z1108,Z1108⟩,⟨Z1952,(R Z5797 u112 112),Z1952,Z1952⟩,⟨(R u120 Z2910 120),(R Z6835 u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4045 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5040 u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6094,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3204,(R (R Z7031 u46 46) u47 47),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z666 16),Z4386,(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R u90 Z1533 90),Z5223,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6402,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3446,(R Z7247 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3732,(R Z7657 u47 47),Z35⟩,⟨(R u4 Z982 4),(R Z4763 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,(R Z5535 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2758 53),Z6682,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z250,(R Z3973 u78 78),(R Z7787 u46 46),Z250⟩,⟨Z1127,(R (R Z4882 u78 78) u109 109),Z1127,Z1127⟩,⟨Z1974,(R Z5838 u112 112),Z1974,Z1974⟩,⟨(R u121 Z2938 121),(R Z6870 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z532,Z4100,Z532,Z532⟩,⟨Z1355,(R (R Z5095 u91 91) u112 112),Z1355,Z1355⟩,⟨(R Z2210 u47 47),(R (R Z6156 u46 46) u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3254,(R (R Z7091 u46 46) u74 74),Z3254,Z3254⟩⟩,⟨⟨Z747,(R Z4528 u112 112),Z747,Z747⟩,⟨Z1565,(R (R Z5285 u109 109) u112 112),Z1565,Z1565⟩,⟨Z2581,Z6458,Z2581,Z2581⟩,⟨Z3527,(R Z7331 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R Z7687 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z4799 u78 78) u91 91),Z1023,Z1023⟩,⟨(R u68 Z1854 68),(R Z5570 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),(R Z6732 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z317,(R Z3994 u78 78),(R (R Z7843 u46 46) u47 47),Z317⟩,⟨Z1163,(R Z4906 u91 91),Z1163,Z1163⟩,⟨Z2014,Z5962,Z2014,Z2014⟩,⟨(R u57 Z3010 57),Z6905,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4166,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R Z5130 u109 109),Z1469,Z1469⟩,⟨Z2232,(R Z6222 u47 47),Z2232,Z2232⟩,⟨Z3341,(R Z7131 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4638 u109 109) u124 124),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5423 u91 91) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2648,Z6506,Z2648,Z2648⟩,⟨Z3579,(R Z7367 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,(R Z7728 u46 46),(R u68 Z165 68)⟩,⟨Z1070,(R Z4820 u78 78),Z1070,Z1070⟩,⟨(R u117 Z1907 117),(R Z5692 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2890 120),Z6770,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4024 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1187 32),Z4968,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2045,(R Z6026 u64 64),Z2045,Z2045⟩,⟨(R Z3078 u64 64),(R Z6979 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z637,(R Z4243 u124 124),Z637,Z637⟩,⟨Z1497,(R (R Z5175 u112 112) u124 124),Z1497,Z1497⟩,⟨(R Z2266 u42 42),Z6286,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3390,(R (R (R Z7169 u46 46) u64 64) u74 74),Z3390,Z3390⟩⟩,⟨⟨(R Z888 u26 26),Z4674,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u65 Z1700 65),(R Z5462 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2698 120),Z6561,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3620,Z7578,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R Z7639 u46 46),(R u65 Z22 65)⟩,⟨Z944,(R (R Z4748 u78 78) u124 124),Z944,Z944⟩,⟨Z1788,(R (R Z5500 u91 91) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R Z6626 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R Z7764 u46 46),(R u65 Z207 65)⟩,⟨Z1115,(R (R Z4868 u78 78) u109 109),Z1115,Z1115⟩,⟨Z1959,(R Z5804 u124 124),Z1959,Z1959⟩,⟨(R u57 Z2917 57),Z6842,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4050,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1315 90),(R Z5058 u91 91),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u121 Z2125 121),(R Z6106 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,(R Z7036 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z707 16),(R Z4395 u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1553,(R Z5228 u112 112),Z1553,Z1553⟩,⟨(R u16 Z2472 16),Z6414,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3472,Z7260,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,Z7665,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4769 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),(R Z5551 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3977 u78 78),(R (R Z7791 u46 46) u47 47),(R Z276 u78 78)⟩,⟨Z1135,(R (R Z4887 u78 78) u112 112),Z1135,Z1135⟩,⟨(R Z1998 u47 47),(R (R Z5844 u112 112) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2942 121),(R Z6879 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4114,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1366,(R Z5100 u91 91),Z1366,Z1366⟩,⟨Z2216,(R (R Z6168 u64 64) u74 74),Z2216,Z2216⟩,⟨Z3261,(R (R Z7106 u64 64) u74 74),Z3261,Z3261⟩⟩,⟨⟨Z751,Z4552,Z751,Z751⟩,⟨Z1569,(R Z5293 u112 112),Z1569,Z1569⟩,⟨Z2602,(R Z6478 u46 46),Z2602,Z2602⟩,⟨Z3534,(R Z7339 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3787,(R Z7694 u47 47),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),(R Z5584 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),(R Z6739 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z328,(R Z4002 u78 78),(R (R (R Z7850 u46 46) u47 47) u64 64),Z328⟩,⟨Z1169,Z4923,Z1169,Z1169⟩,⟨Z2021,Z5982,Z2021,Z2021⟩,⟨(R u57 Z3014 57),(R Z6913 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z4196 u91 91),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1473,(R Z5141 u112 112),Z1473,Z1473⟩,⟨Z2236,Z6250,Z2236,Z2236⟩,⟨Z3355,(R (R Z7136 u64 64) u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R Z4650 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5429 u91 91),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2660,Z6526,Z2660,Z2660⟩,⟨Z3594,(R (R Z7392 u46 46) u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,Z7736,(R u68 Z169 68)⟩,⟨Z1090,(R Z4825 u78 78),Z1090,Z1090⟩,⟨Z1924,(R Z5722 u124 124),Z1924,Z1924⟩,⟨(R u120 Z2896 120),(R Z6805 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4028 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1205 u56 56),(R Z4976 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2056 u56 56),Z6050,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6992,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4326 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1502 32),Z5181,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6354,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3417,(R Z7184 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z895 90),Z4692,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1718,(R (R Z5478 u91 91) u124 124),Z1718,Z1718⟩,⟨(R Z2716 u124 124),(R Z6567 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3641,(R Z7587 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z7602 u47 47),(R u1 Z9 1)⟩,⟨Z913,(R Z4733 u78 78),Z913,Z913⟩,⟨Z1744,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z6586 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3861,Z7746,(R u68 Z174 68)⟩,⟨Z1100,(R Z4843 u78 78),Z1100,Z1100⟩,⟨(R Z1945 u46 46),(R Z5736 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2903 120),Z6821,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4038 u78 78) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1224 120),(R Z5022 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2068 120),Z6066,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7005 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4358 u91 91) u124 124),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1510,(R Z5210 u91 91),Z1510,Z1510⟩,⟨(R Z2321 u47 47),Z6370,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3425,(R Z7224 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3721,Z7644,(R u65 Z28 65)⟩,⟨(R Z968 u91 91),(R Z4754 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1802,(R Z5508 u91 91),Z1802,Z1802⟩,⟨(R u117 Z2745 117),Z6646,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R Z7775 u64 64),(R u65 Z218 65)⟩,⟨Z1120,(R Z4874 u78 78),Z1120,Z1120⟩,⟨Z1965,(R (R Z5818 u109 109) u112 112),Z1965,Z1965⟩,⟨(R u57 Z2926 57),(R Z6847 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4076,Z493,Z493⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R Z5070 u124 124),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z6129 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R Z3237 u47 47),(R (R Z7050 u47 47) u74 74),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z716,Z4470,Z716,Z716⟩,⟨(R u32 Z1558 32),(R Z5251 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,(R Z7282 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,(R Z7677 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4776 u78 78) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R (R Z5559 u109 109) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6718,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z289,(R Z3983 u78 78),Z7825,Z289⟩,⟨Z1153,(R Z4893 u78 78),Z1153,Z1153⟩,⟨Z2005,(R Z5852 u112 112),Z2005,Z2005⟩,⟨(R u57 Z2948 57),(R Z6890 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4134,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1401 32),(R Z5107 u109 109),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2222,Z6193,Z2222,Z2222⟩,⟨Z3319,(R (R Z7117 u64 64) u74 74),Z3319,Z3319⟩⟩,⟨⟨(R Z756 u80 80),(R Z4610 u124 124),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1593,Z5301,Z1593,Z1593⟩,⟨Z2620,(R Z6490 u64 64),Z2620,Z2620⟩,⟨Z3546,(R Z7350 u47 47),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,(R Z7704 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R (R Z4811 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1877 53),(R Z5677 u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6745 u47 47) u74 74),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z334,(R Z4008 u78 78),Z334,Z334⟩,⟨Z1177,(R Z4952 u91 91),Z1177,Z1177⟩,⟨Z2028,Z5998,Z2028,Z2028⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6929 u47 47),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z609,Z4210,Z609,Z609⟩,⟨Z1479,(R Z5162 u124 124),Z1479,Z1479⟩,⟨Z2241,Z6266,Z2241,Z2241⟩,⟨Z3375,(R (R Z7144 u64 64) u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4664 u112 112) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5447 u91 91) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2668,Z6541,Z2668,Z2668⟩,⟨Z3610,Z7517,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R (R Z7627 u46 46) u47 47),(R u1 Z14 1)⟩,⟨Z928,(R Z4739 u78 78),Z928,Z928⟩,⟨(R u106 Z1755 106),(R (R Z5489 u91 91) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2731 53),(R Z6600 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3868,(R Z7755 u46 46),(R u1 Z181 1)⟩,⟨Z1104,(R Z4848 u78 78),Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R (R Z5789 u109 109) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2907 120),Z6830,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4042 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R Z5036 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3183 u46 46),(R Z7026 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z660,(R Z4368 u91 91),Z660,Z660⟩,⟨Z1520,(R (R Z5219 u91 91) u124 124),Z1520,Z1520⟩,⟨Z2445,(R Z6390 u47 47),Z2445,Z2445⟩,⟨Z3441,(R Z7237 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R Z7651 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z4760 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5530,Z1813,Z1813⟩,⟨(R u117 Z2751 117),Z6666,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z244,Z3919,(R Z7783 u46 46),Z244⟩,⟨Z1124,(R (R Z4878 u78 78) u109 109),Z1124,Z1124⟩,⟨Z1970,(R Z5823 u109 109),Z1970,Z1970⟩,⟨(R u121 Z2935 121),(R Z6855 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z517,(R Z4092 u109 109),Z517,Z517⟩,⟨Z1346,(R Z5091 u91 91),Z1346,Z1346⟩,⟨Z2189,(R Z6146 u74 74),Z2189,Z2189⟩,⟨Z3245,(R (R Z7064 u46 46) u74 74),Z3245,Z3245⟩⟩,⟨⟨Z744,Z4518,Z744,Z744⟩,⟨(R u32 Z1562 32),(R Z5278 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6453,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,(R (R Z7289 u46 46) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R (R Z7682 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4781 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z5566 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z6727 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z306,(R (R Z3991 u78 78) u91 91),(R (R Z7837 u46 46) u47 47),Z306⟩,⟨Z1158,(R (R Z4901 u78 78) u124 124),Z1158,Z1158⟩,⟨Z2010,Z5914,Z2010,Z2010⟩,⟨(R u57 Z3001 57),(R (R Z6900 u64 64) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4158 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R Z5112 u124 124),Z1447,Z1447⟩,⟨Z2226,Z6210,Z2226,Z2226⟩,⟨Z3331,(R (R Z7125 u47 47) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4621 u109 109) u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5312,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2639,Z6494,Z2639,Z2639⟩,⟨Z3574,(R Z7359 u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R Z7722 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4817 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R Z5688 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2846 117),(R Z6760 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4020 u78 78) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1181,(R (R Z4963 u91 91) u124 124),Z1181,Z1181⟩,⟨Z2034,(R Z6014 u46 46),Z2034,Z2034⟩,⟨(R Z3074 u64 64),Z6973,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z619,Z4230,Z619,Z619⟩,⟨Z1487,(R Z5170 u109 109),Z1487,Z1487⟩,⟨Z2259,(R Z6280 u46 46),Z2259,Z2259⟩,⟨Z3384,(R (R Z7166 u64 64) u74 74),Z3384,Z3384⟩⟩,⟨⟨Z871,(R Z4670 u112 112),Z871,Z871⟩,⟨(R u65 Z1689 65),(R (R Z5457 u91 91) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2689 u56 56),(R Z6553 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3616,(R Z7574 u46 46),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7634,(R u1 Z18 1)⟩,⟨Z938,(R (R Z4744 u78 78) u112 112),Z938,Z938⟩,⟨Z1776,(R Z5494 u91 91),Z1776,Z1776⟩,⟨(R u117 Z2737 117),(R Z6614 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3876,(R Z7760 u47 47),(R u1 Z193 1)⟩,⟨Z1110,(R (R Z4856 u78 78) u124 124),Z1110,Z1110⟩,⟨Z1954,(R (R Z5799 u112 112) u124 124),Z1954,Z1954⟩,⟨(R u120 Z2911 120),(R Z6836 u47 47),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4046 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5041 u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6098 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3205 u122 122),(R (R Z7033 u46 46) u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z669,(R Z4390 u109 109),Z669,Z669⟩,⟨Z1535,Z5224,Z1535,Z1535⟩,⟨(R (R Z2449 u109 109) u112 112),Z6406,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3469,Z7248,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R Z7659 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4765 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,(R Z5539 u124 124),Z1817,Z1817⟩,⟨(R u53 Z2759 53),(R Z6686 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z258,(R Z3974 u78 78),(R Z7788 u47 47),Z258⟩,⟨Z1128,(R (R Z4883 u78 78) u112 112),Z1128,Z1128⟩,⟨Z1975,(R (R Z5840 u112 112) u124 124),Z1975,Z1975⟩,⟨(R u121 Z2939 121),(R Z6873 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4102,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1358,(R Z5096 u91 91),Z1358,Z1358⟩,⟨(R Z2212 u47 47),(R (R Z6158 u47 47) u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3256,(R Z7098 u74 74),Z3256,Z3256⟩⟩,⟨⟨Z748,Z4530,Z748,Z748⟩,⟨Z1566,(R Z5290 u109 109),Z1566,Z1566⟩,⟨Z2582,Z6462,Z2582,Z2582⟩,⟨Z3528,Z7332,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,Z7688,(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z4801 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R Z5571 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z6734 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z321,(R Z3995 u78 78),(R (R Z7845 u46 46) u64 64),Z321⟩,⟨Z1165,(R Z4913 u109 109),Z1165,Z1165⟩,⟨Z2016,Z5966,Z2016,Z2016⟩,⟨(R u57 Z3011 57),Z6908,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4170,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,(R Z5131 u112 112),Z1470,Z1470⟩,⟨Z2233,Z6226,Z2233,Z2233⟩,⟨Z3351,(R Z7132 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4642 u109 109),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5424 u91 91) u112 112),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2649,Z6510,Z2649,Z2649⟩,⟨Z3589,(R Z7369 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3835,(R (R Z7729 u46 46) u64 64),(R u68 Z166 68)⟩,⟨Z1076,(R Z4821 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R Z5705 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2893 120),(R Z6775 u46 46),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4025 u78 78),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u32 Z1190 32),Z4970,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2052,(R Z6030 u74 74),Z2052,Z2052⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z639,Z4250,Z639,Z639⟩,⟨Z1498,(R Z5176 u112 112),Z1498,Z1498⟩,⟨(R Z2268 u42 42),(R Z6290 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3412,(R (R Z7170 u47 47) u74 74),Z3412,Z3412⟩⟩,⟨⟨(R Z889 u26 26),Z4676,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u65 Z1703 65),(R (R Z5473 u91 91) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2699 120),Z6562,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3632,(R Z7584 u46 46),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R Z7640 u47 47),(R u65 Z23 65)⟩,⟨Z956,(R Z4749 u78 78),Z956,Z956⟩,⟨Z1789,(R Z5501 u91 91),Z1789,Z1789⟩,⟨(R u117 Z2741 117),Z6630,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R (R Z7765 u46 46) u64 64),(R u65 Z208 65)⟩,⟨Z1116,(R (R Z4869 u78 78) u112 112),Z1116,Z1116⟩,⟨Z1961,Z5805,Z1961,Z1961⟩,⟨(R u57 Z2918 57),Z6843,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4052,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u90 Z1316 90),Z5059,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u106 Z2163 106),(R Z6114 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7042 u74 74),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z708 16),Z4398,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1554 32),Z5230,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6418,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3475,(R Z7262 u47 47),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R Z7666 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4770 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R Z5552 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z6702 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,(R Z3978 u78 78),(R (R Z7793 u46 46) u64 64),Z277⟩,⟨Z1137,(R (R Z4888 u78 78) u112 112),Z1137,Z1137⟩,⟨(R Z1999 u47 47),(R Z5845 u112 112),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2943 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4118,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1367,(R Z5101 u91 91),Z1367,Z1367⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨Z3263,(R Z7107 u74 74),Z3263,Z3263⟩⟩,⟨⟨(R Z752 u80 80),(R Z4590 u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1571,(R (R Z5295 u112 112) u124 124),Z1571,Z1571⟩,⟨(R Z2607 u122 122),(R Z6480 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3538,(R Z7342 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3789,(R Z7696 u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R Z5585 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),(R Z6740 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z329,(R Z4003 u78 78),(R (R Z7852 u47 47) u64 64),Z329⟩,⟨Z1172,Z4925,Z1172,Z1172⟩,⟨Z2022,Z5986,Z2022,Z2022⟩,⟨(R u57 Z3015 57),(R Z6914 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,Z4197,Z599,Z599⟩,⟨Z1474,(R Z5157 u109 109),Z1474,Z1474⟩,⟨Z2237,Z6253,Z2237,Z2237⟩,⟨Z3357,(R Z7138 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R Z4653 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),(R Z5430 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2661,(R Z6530 u64 64),Z2661,Z2661⟩,⟨Z3595,(R (R Z7394 u46 46) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R Z7737 u46 46),(R u68 Z170 68)⟩,⟨Z1093,(R Z4838 u78 78),Z1093,Z1093⟩,⟨Z1928,(R (R Z5725 u109 109) u112 112),Z1928,Z1928⟩,⟨(R u120 Z2899 120),Z6809,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4029 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1212 120),Z4977,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2059 120),Z6054,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6997 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4334 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1503 32),(R Z5184 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6358,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3418,(R Z7185 u47 47),Z3418,Z3418⟩⟩,⟨⟨(R u90 Z899 90),Z4702,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1734 u42 42),(R Z5479 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2721 53),(R Z6568 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3642,Z7588,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38862 ok38862)
