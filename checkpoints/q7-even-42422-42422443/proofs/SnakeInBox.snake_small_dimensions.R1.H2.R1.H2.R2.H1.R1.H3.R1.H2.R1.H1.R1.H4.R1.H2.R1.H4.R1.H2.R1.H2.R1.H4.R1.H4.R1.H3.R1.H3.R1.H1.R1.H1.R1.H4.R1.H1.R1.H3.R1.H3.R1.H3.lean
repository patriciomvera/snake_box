import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s36180 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342681) (lf 1153018272770555942) (lf 155653)) (node (lf 12416524453) (lf 1144008871808172060) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 963872582355566650) (lf 7047028805) (lf 7047028805)) (node (lf 128108541313192) (lf 7231790286609372577804) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7379454317793767374980) (lf 98964972404764) (lf 990893079400251448) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 1035953265466703900) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967751) (lf 1008919573745631310) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312604388730732592) (lf 7305658328797149446158) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 918833288956182580) (lf 1153042464845299792) (lf 10403094675)) (node (lf 4228325415) (lf 9298167914032467279916) (lf 4228325415) (lf 4228325415)) (node (lf 118761685827734) (lf 1022398488668962828) (lf 118761685827734) (lf 118761685827734)) (node (lf 1153060609204256988) (lf 990879889018814486) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805764239) (lf 1026938371710943318) (lf 10805764239) (lf 10805764239)) (node (lf 138551150198956) (lf 1135002771931463726) (lf 138551150198956) (lf 138551150198956)) (node (lf 141302345441489) (lf 1044959919126413348) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227941) (lf 846777895753318456) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3359079) (lf 8560118009296671146032) (lf 1138823)) (node (lf 12550791339) (lf 963869282075574300) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 1035930176930496570) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 6789140486433576091660) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 8926461980) (lf 1153030368875036732) (lf 1155085)) (node (lf 7583703087) (lf 6862972516317008347180) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434513) (lf 8486511197877514797142) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 7305793436785970806798) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 927843786745823290) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416614568) (lf 7527082325669036064814) (lf 12416614568) (lf 12416614568)) (node (lf 15101272217) (lf 1022399588314824718) (lf 15101272217) (lf 15101272217)) (node (lf 140754603065534) (lf 7305766419586253045782) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 2617548835) (lf 123154362925152) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 9298077846437966217268) (lf 17114325167) (lf 17114325167)) (node (lf 64328477483045) (lf 1022420481854636088) (lf 64328477483045) (lf 64328477483045)) (node (lf 3522863) (lf 990896382364319806) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3506545) (lf 936845485825196080) (lf 1220741)) (node (lf 103915728511147) (lf 1135009369000722460) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458639373) (lf 8265105227498765598796) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 7010609501709550452748) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961593089371192508422) (lf 963864887317676076) (lf 8117504245614475083838) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 7527109346167288709164) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1026943867859796064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147479) (lf 1153006176934510612) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 1135009369739460666) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 7600977388355065577518) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305037) (lf 1022424877485293588) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 1044923084815794202) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 126452897808486) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 8486529193584326639668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 1022438074846249028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 1044949473497514064) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3416479) (lf 7305766438277950718008) (lf 598041)) (node (lf 8707709976289488486564) (lf 113257751363612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 9298194953222417596492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 6789068429939049660430) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 927837189676056622) (lf 1153042464039993412) (lf 5436219409)) (node (lf 103916265447603) (lf 9298077842039919706156) (lf 103916265447603) (lf 103916265447603)) (node (lf 134154915709076) (lf 125352379547748) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543862660726840) (lf 7674692292762348781588) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550627475) (lf 963883579015348302) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 8412724199592309817390) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 124807187529788) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 140748495519780) (lf 3227925) (lf 3227925))) (node (node (lf 1384489) (lf 139646433427463) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 8486421110491804434490) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 124809066037336) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 1153018272636338212) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548871) (lf 3277151) (lf 1153024869840420902) (lf 548871)) (node (lf 15637881001) (lf 927837185984806940) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 8412724206189379584058) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 720658413146783756) (lf 1007725) (lf 1007725))) (node (node (lf 1812062219) (lf 102263641554972) (lf 1153049060304551992) (lf 1812062219)) (node (lf 131403519221927) (lf 1144039658134208540) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656582) (lf 1026933972255146062) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958515) (lf 7674638246268285353998) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 1008905281503756340) (lf 1153049062452035672) (lf 12013756563)) (node (lf 4228177943) (lf 1026915281094344748) (lf 4228177943) (lf 4228177943)) (node (lf 1777753) (lf 1022407284762116108) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 12819062935) (lf 117656670634070) (lf 12819062935) (lf 12819062935)) (node (lf 4228341807) (lf 7896044232040197341236) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214430691536) (lf 1022421580158320678) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309863) (lf 101165807943736) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3506535) (lf 7674692308155511570480) (lf 1204363)) (node (lf 6862972516324592599178) (lf 98963563118620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 1135009369001164858) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 6936723446222775697420) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017446539126980612) (lf 139646903238684) (lf 972880879913992252) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 8264925065921484406828) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192721) (lf 9371972927815693402198) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566565) (lf 1153030365788028942) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1026922978548154426) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 810743598491795502) (lf 101716906541208) (lf 101716906541208)) (node (lf 1802394) (lf 1022413881966198798) (lf 1802394) (lf 1802394)) (node (lf 17249059068) (lf 891795195900248086) (lf 17249059068) (lf 17249059068))) (node (node (lf 12013854883) (lf 1135030259721961477) (lf 12013854883) (lf 12013854883)) (node (lf 4228325425) (lf 927840486801653812) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 1044959920468590648) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 891820489096872004) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3252619) (lf 1153040263674527792) (lf 188423)) (node (lf 103915460059277) (lf 1008918473160097820) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 963882478497087564) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 1153025967607234572) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745239183) (lf 1026915282100977708) (lf 1153040264614051902) (lf 11745239183)) (node (lf 12148170899) (lf 8412553061706957799468) (lf 12148170899) (lf 12148170899)) (node (lf 14832836805) (lf 9298194964217533874272) (lf 14832836805) (lf 14832836805)) (node (lf 1040503) (lf 936836693356052500) (lf 1040503) (lf 1040503))) (node (node (lf 14564139161) (lf 963882479369502796) (lf 14564139161) (lf 14564139161)) (node (lf 855786745484361882) (lf 918829989012013102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980353229) (lf 1022424877619511318) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 7674674281662374150170) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 1135033558995271782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 1035926877858742324) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941383) (lf 1022431477910601798) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 140751985180760) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1384583) (lf 3539325) (lf 855785090578890808) (lf 1384583)) (node (lf 8707709976289488437388) (lf 1026938369496236060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1144026463994773580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 6789077437138304417806) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 1008901982968873006) (lf 1153035867104346182) (lf 14026940559)) (node (lf 99517816152213) (lf 8486430109994477797420) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 1144039658134372452) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007675) (lf 936830092662407188) (lf 1007675) (lf 1007675))) (node (node (lf 51129237069845) (lf 1026933973664432206) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800657) (lf 114359947518032) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211543) (lf 855775199403425830) (lf 3211543) (lf 3211543))) (node (node (lf 7046766631) (lf 783720896249823260) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 9371864826031473524794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 1044959922884509788) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359055) (lf 1153024869706203172) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 936839988267057190) (lf 286739)) (node (lf 3959791659) (lf 1035923578652311580) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 9298167921729048674362) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 828750301762093068) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 123151744991237) (lf 8117423179721670639676) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1144040757645852700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071971074416623758) (lf 9298194954321929224270) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 111830139851395718072385586) (lf 7969822180245194080270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182728842672787832836) (lf 98964972961844) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512784544167936022) (lf 1035922480349102124) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 12691900403601495359512) (lf 1022421578413490188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544365527102) (lf 7674674279463350894614) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 104464343318678) (lf 1144031962022789206) (lf 104464343318678) (lf 104464343318678)) (node (lf 8523341871) (lf 837768494790950964) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214162190496) (lf 140752723427366) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3391789) (lf 891816091050360892) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3391851) (lf 855780692532379696) (lf 1597587)) (node (lf 26941055082509) (lf 918836583665713180) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 9372080998813587701818) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 8560081960708442816524) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552868493) (lf 810742499852582956) (lf 140750105591868) (lf 112711552868493)) (node (lf 797232803100295312) (lf 9297942734051098345516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858317001) (lf 9371981935014948159574) (lf 114912858317001) (lf 114912858317001)) (node (lf 2072821) (lf 1153040261392826382) (lf 2072821) (lf 2072821))) (node (node (lf 3825410069) (lf 1035930175722176519) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 7896044228741662457902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 1022425976594284558) (lf 1810525) (lf 1810525)) (node (lf 17249042656) (lf 1153040261929697302) (lf 17249042656) (lf 17249042656))) (node (node (lf 88253503491431971867082756) (lf 125351842578439) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926021685296) (lf 8412679166894570913844) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074085041039229092) (lf 990895278759051324) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424567) (lf 140750643003460) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1153049059767681072) (lf 1237127)) (node (lf 103915728511117) (lf 112158239719452) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 1008918474234003532) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 1135001673023848492) (lf 7674737355146901635140) (lf 13892968591)) (node (lf 1482805) (lf 9297996777246626889772) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 1144037459111051360) (lf 14564237461) (lf 14564237461)) (node (lf 17114783975) (lf 140748226986004) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270046982634954770) (lf 112159112429644) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4094124061) (lf 927837188803641390) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 140752723296278) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 936833391197290522) (lf 3162383) (lf 3162383))) (node (node (lf 88859811084653856798556166) (lf 9060679792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1144013269855240244) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 1044959921408114758) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 127554087092318) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 3441023) (lf 1153029269094957112) (lf 1384581)) (node (lf 26941189316623) (lf 1135024762163740700) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 8265105228598277226574) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040714415) (lf 828750301896310798) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 95666572230702) (lf 990900775981645894) (lf 11879587985)) (node (lf 103915996881045) (lf 9371873825534146887724) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1135033558257041510) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675216444) (lf 1153049057888632852) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537050976269) (lf 113258758275150) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 1026916380605972526) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457315920) (lf 15235022942) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 846773497706807344) (lf 3326231) (lf 3326231))) (node (node (lf 3825606697) (lf 927836086473162780) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 8486430117691059191866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642313) (lf 140753059471464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211601) (lf 936838888755429412) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1153049059096592422) (lf 1138821)) (node (lf 11611234467) (lf 1144009971319816220) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 1026922977675739194) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 990879888347725836) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 125353386082332) (lf 1153029269363392572) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 138546787581980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1144027563506401358) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023651) (lf 1153024868229808142) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 1144013270325116980) (lf 12147925139) (lf 12147925139)) (node (lf 466969) (lf 1135001672419770412) (lf 466969) (lf 466969)) (node (lf 14564384969) (lf 124803965763596) (lf 14564384969) (lf 14564384969)) (node (lf 141304358887615) (lf 7969840199041750106134) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15100813465) (lf 1026943869269082208) (lf 15100813465) (lf 15100813465)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 1892579) (lf 936845486160740400) (lf 1892579) (lf 1892579)) (node (lf 3359023) (lf 103364831199292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3408241) (lf 891809489551409200) (lf 172037)) (node (lf 90673421238059478307651620) (lf 1026922976333217820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688525) (lf 927853680941187148) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501029) (lf 8117396131735627300876) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 918828891043889196) (lf 7969885257028256448574) (lf 918828891447050372)) (node (lf 97318457376912) (lf 8264952087519248678956) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085556937) (lf 1135024762164019286) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007221) (lf 720658413683654676) (lf 2007221) (lf 2007221))) (node (node (lf 10805780631) (lf 102263507845178) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 837765195719196718) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718491165) (lf 124804099981326) (lf 68725718491165) (lf 68725718491165)) (node (lf 3547567) (lf 792721505682587674) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 1144039658604183652) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 1008905280094470196) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1044959920871243838) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 140750777221190) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3187075) (lf 8117414170323392626744) (lf 335879)) (node (lf 130304812884133) (lf 1008919572671741980) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 8486529206778466173004) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 1153040261258608652) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 837765197128482862) (lf 936856480941473860) (lf 3288473615)) (node (lf 33538661720085) (lf 8265060173910305767468) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443285653) (lf 1035953266137808996) (lf 16443285653) (lf 16443285653)) (node (lf 66527500640313) (lf 7010591491709087449108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269907) (lf 112158239719431) (lf 1269907) (lf 1269907)) (node (lf 68723570860085) (lf 963865985285799982) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418639) (lf 124805576917028) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293455) (lf 1153049058291286042) (lf 3293455) (lf 3293455))) (node (node (lf 8486285992611741450374) (lf 139647037456496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 7600977394952135344186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162439) (lf 6789194542823244169252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646737) (lf 8926461959) (lf 1153035866164822072) (lf 1646737)) (node (lf 34637770711055) (lf 123152819290140) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 963883578008715342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992432) (lf 140748226936846) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 1135002772535476270) (lf 972891875030270032) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 9371909854331165917228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 139646433427568) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653533) (lf 828750302433181718) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020038606860) (lf 1135020364721520718) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139100905971885) (lf 9298194936729743179822) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890961569) (lf 1022420480512458788) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277083) (lf 990888685782925360) (lf 3277083) (lf 3277083))) (node (node (lf 11879653543) (lf 1035922479140667420) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 9371873833230728282170) (lf 5973286983) (lf 5973286983)) (node (lf 128108541542600) (lf 7674485122781442850828) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178841) (lf 6789194543922755797030) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90119) (lf 3342685) (lf 7010591501604692099110) (lf 90119)) (node (lf 15637749925) (lf 810743593928343580) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 963872582892437562) (lf 5973352521) (lf 5973352521)) (node (lf 128108407095464) (lf 7674512144379207122956) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1138699) (lf 98959536390151) (lf 8560280143281303289912) (lf 1138699)) (node (lf 97318524510351) (lf 125351842578460) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858267791) (lf 1008919574282502222) (lf 114912858267791) (lf 114912858267791)) (node (lf 974965) (lf 7674593210272011567118) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 927840488210939956) (lf 140751447769168) (lf 12013707411)) (node (lf 4228325399) (lf 9371954890327439704108) (lf 4228325399) (lf 4228325399)) (node (lf 135254427492502) (lf 1022399588180606988) (lf 135254427492502) (lf 135254427492502)) (node (lf 1153060609204256956) (lf 87970997321750) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12819112087) (lf 1035945571099918422) (lf 12819112087) (lf 12819112087)) (node (lf 138551150149804) (lf 1144009971320422446) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709622460577) (lf 140752723410980) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260709) (lf 855785095008075832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204359) (lf 3408231) (lf 1153022671488221232) (lf 1204359)) (node (lf 11745452171) (lf 1008905279020367900) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 9298194943326812946490) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 7231862344203410636812) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 9060679708) (lf 936852082894962748) (lf 42334217805837)) (node (lf 3288702993) (lf 7527055302971760164908) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192781) (lf 1008923971792142422) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389599349) (lf 7674728318260832927758) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 927843786880041018) (lf 14429659287) (lf 14429659287)) (node (lf 12416614552) (lf 7896017207143898185774) (lf 12416614552) (lf 12416614552)) (node (lf 1008925627905540248) (lf 1022401787338113038) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204243271870) (lf 1153025968278323222) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11208532131) (lf 123154228772960) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 9371864822732938641460) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 1022421581366280248) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 104464342827070) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1351813) (lf 3539313) (lf 1153035865627951152) (lf 1351813)) (node (lf 97318390292621) (lf 1144016568389681180) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 8412679180088710447180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 7674692288364302270476) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 1008900880973791237) (lf 936853182406590526) (lf 81605370723237347941498886)) (node (lf 483379) (lf 7600896322462261133356) (lf 483379) (lf 483379)) (node (lf 1008921229322190992) (lf 1026943868396666976) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991351) (lf 792721505279934484) (lf 991351) (lf 991351))) (node (node (lf 14563877013) (lf 1144016568860000314) (lf 14563877013) (lf 14563877013)) (node (lf 855787295844221082) (lf 7896125293534955274286) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980386013) (lf 140752723279892) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 140748227035162) (lf 3260681) (lf 3260681))) (node (node (lf 6641602578041397330052) (lf 126452763656294) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931139) (lf 1026919678603984948) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777095) (lf 124807723860036) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 140751448309840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 7674701319752812838968) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 1135020364117164060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 9371981929517390020684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 7674512145478718750734) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 927837185984806919) (lf 1153049061109858372) (lf 9731956877)) (node (lf 101716973740181) (lf 7896134299634698403884) (lf 101716973740181) (lf 101716973740181)) (node (lf 134155184144532) (lf 1135032458745348196) (lf 134155184144532) (lf 134155184144532)) (node (lf 13872496542763149099064) (lf 1153024868632461332) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627467) (lf 1008919572671741957) (lf 12550627467) (lf 12550627467)) (node (lf 4094074909) (lf 8486511175887282241582) (lf 4094074909) (lf 4094074909)) (node (lf 53332690051161) (lf 124807321747518) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277077) (lf 792724804620124198) (lf 3277077) (lf 3277077))) (node (node (lf 2751782949) (lf 139647037456504) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 918836586081779770) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 1044959922616074328) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391821) (lf 7674674287159932289060) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 855775194974240806) (lf 155659)) (node (lf 8560118009301034123428) (lf 963865983540641820) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 8486511182484352008250) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 6936651388628737638412) (lf 893003) (lf 893003))) (node (node (lf 2885804043) (lf 112159112134684) (lf 7305766440476973973564) (lf 2885804043)) (node (lf 105015240155279) (lf 126451354222620) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 9298185947122674466894) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974947) (lf 792711606051405838) (lf 974947) (lf 974947))) (node (node (lf 801725406134829203) (lf 1026919680013271092) (lf 140752253075548) (lf 801725406134829203)) (node (lf 11437512784544570687526) (lf 9298185928430976794668) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 66526963769431) (lf 1022408384273760268) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 6936768487716607623190) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819062927) (lf 117656804851798) (lf 12819062927) (lf 12819062927)) (node (lf 8523341883) (lf 8412553066105004310580) (lf 8523341883) (lf 8523341883)) (node (lf 1013430876934635680) (lf 1022424878693253158) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326247) (lf 1044936279357980728) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3539303) (lf 7969840213335401267248) (lf 1335435)) (node (lf 1417261) (lf 98964099989532) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 1144016568390123578) (lf 1695947) (lf 1695947)) (node (lf 1663147) (lf 6789194529629104635916) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017453136196747268) (lf 139647037456412) (lf 1153040264479834172) (lf 81000834017453136196747268)) (node (lf 91882494582086001678942224) (lf 8412499018511429255212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 1035945569556414550) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566517) (lf 8560226076996030562318) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 1026922978682372154) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 9371756733043346669614) (lf 1531963) (lf 1531963)) (node (lf 14765605018) (lf 1022418280012775438) (lf 14765605018) (lf 14765605018)) (node (lf 141304291885280) (lf 1153030366324899862) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8338730055520019054755) (lf 1135030260326170720) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 927840487338524724) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132933) (lf 140752723574840) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473717) (lf 936856485370658884) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3375481) (lf 990888681353740336) (lf 319495)) (node (lf 103915728511141) (lf 1026932871938015260) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 9298122895628379537484) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 7674728317161321299980) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892722831) (lf 94566926385196) (lf 990896377935134782) (lf 13892722831)) (node (lf 12550824099) (lf 8486340038001930223660) (lf 12550824099) (lf 12550824099)) (node (lf 16443482329) (lf 9371981940512506298464) (lf 16443482329) (lf 16443482329)) (node (lf 7986798679) (lf 990879888884596756) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1008918473160097797) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 918829989548884014) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1022425977131155478) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 7969822186842263846938) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113757855876) (lf 1144040758115811430) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369609413) (lf 1035926878395613236) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 1022435875957178438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473729) (lf 120957017243740) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1646727) (lf 3359103) (lf 1153025970560024632) (lf 1646727)) (node (lf 1433647) (lf 1035945568885194780) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1135019264605880396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 675618015739559950) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 1026916381478387758) (lf 8117540278809540624454) (lf 10805715085)) (node (lf 103916265447589) (lf 927836088755142700) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587159) (lf 126451891175526) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 1153035863748902932) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1026933973798649934) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 9371954891426951331886) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 124808529707088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227927) (lf 936839992696242214) (lf 3227927) (lf 3227927))) (node (node (lf 3288670245) (lf 810742494416699420) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 7896134307331279798330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 140752723869788) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 7674701308757696561188) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 1153035864956862502) (lf 548883)) (node (lf 3959808043) (lf 95665028186140) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 9371954898024021098554) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 846764700271607820) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 123154228576284) (lf 855787289602146364) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 8053981212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071970524325265550) (lf 9371981930616901648462) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 1153022669206519822) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 98964099989511) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 9298194935630231552044) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 1022424876948422668) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 115457101795695841518534718) (lf 1153022669743390742) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 104464343318670) (lf 1144031961552699399) (lf 104464343318670) (lf 104464343318670)) (node (lf 4228341807) (lf 9297996781644673400884) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 1022418282294476848) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 936852087324147772) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1153025970023153712) (lf 1597603)) (node (lf 33538393350157) (lf 927843783054671900) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 7896134317226884448332) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 1153018271025725452) (lf 8389533805) (lf 8389533805))) (node (node (lf 774698310208405636) (lf 837764097616855084) (lf 1153049060572987452) (lf 774698310208405636)) (node (lf 97318457409704) (lf 9371729710346070769708) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709085573325) (lf 117655798153302) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 1153042460416114702) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 1035930177937129530) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 8264979110216524578862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057741) (lf 1022431474152505358) (lf 68725987057741) (lf 68725987057741)) (node (lf 3195139) (lf 1153042460952985622) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044227608580) (lf 125353252028516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 175926021652528) (lf 963869284357554228) (lf 175926021652528) (lf 175926021652528)) (node (lf 8707908163813707907236) (lf 1044959920737026108) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473719) (lf 936857584882286662) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1368199) (lf 3473785) (lf 7010609525898806263864) (lf 1368199)) (node (lf 130304812916909) (lf 1135019264605519900) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 1008918474770874444) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 936825694615896076) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 1144008872278605868) (lf 891820484667686980) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 9371783753541599313964) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449493) (lf 1135030259722158176) (lf 16443449493) (lf 16443449493)) (node (lf 17114783959) (lf 1153011674492731412) (lf 17114783959) (lf 17114783959))) (node (node (lf 1270046982634954762) (lf 112159246647372) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 8389107771) (lf 9298086850338686091310) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 124805308432410) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211535) (lf 1153035864151556122) (lf 3211535) (lf 3211535))) (node (node (lf 127005338443943) (lf 138547391594608) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630151028807) (lf 1135006070466347060) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 140752723689542) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227973) (lf 17181179998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 3473791) (lf 7969930289725995352120) (lf 1646725)) (node (lf 34637904994319) (lf 1144031961552699420) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 8412679181188222074958) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712428351662) (lf 936836692953399310) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14027071633) (lf 95666438078510) (lf 1153042464174211142) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 8412679162496524402732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 1144040757646000230) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050138345532) (lf 6789095455934860443670) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 51129237020685) (lf 113258624122958) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399665325) (lf 9371972905825460846638) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401323098192) (lf 127558583844968) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162395) (lf 882802294725836848) (lf 3162395) (lf 3162395))) (node (node (lf 7046832169) (lf 963864884028997660) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 927843785336537146) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 720654015100207116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244369) (lf 1153035864822644772) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 6936804530807277813808) (lf 1204357)) (node (lf 12550774955) (lf 837768490630152220) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 9298185936127558189114) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 87970326233100) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 126452897726492) (lf 7674737350748855124028) (lf 11476885643)) (node (lf 1450033) (lf 139646433427484) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1135020364117508174) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 7231979438893234110478) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 1144013269854748679) (lf 12147957909) (lf 12147957909)) (node (lf 991289) (lf 1144008871808729132) (lf 991289) (lf 991289)) (node (lf 14564384921) (lf 1044959917515800588) (lf 14564384921) (lf 14564384921)) (node (lf 140754603131118) (lf 846759199626461206) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 12819325103) (lf 8265060178308352278580) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 96763667791920) (lf 1859779) (lf 1859779)) (node (lf 3408175) (lf 1044938478381236284) (lf 3408175) (lf 3408175)))) (node (node (node (lf 303109) (lf 3441009) (lf 1153030368069730352) (lf 303109)) (node (lf 90673421238059478307651596) (lf 1035930175722176540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140421) (lf 927853681478058060) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 828739303558807564) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 927836090164428844) (lf 8117459209618201296958) (lf 918828891648401540)) (node (lf 97318323159184) (lf 810742498980167724) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085556881) (lf 1144031961552978006) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 6936651393026784149524) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 102262634921991) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 837765196256067630) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567305453124812828) (lf 1044959917650018318) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3383707) (lf 846764701211131930) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 1144039658738401380) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 1008905280631341108) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1022425980218163268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 972891879459455056) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598023) (lf 3219847) (lf 846777891324133432) (lf 598023)) (node (lf 130303739076749) (lf 1026933971449659420) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1026932873280389196) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 1153042460281896972) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 837765197262700590) (lf 8560226106682844512324) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 8412634126500250615852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184308420) (lf 1035953266674679908) (lf 134155184308420) (lf 134155184308420)) (node (lf 13872496543863466164312) (lf 7674674278363839266836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627467) (lf 1135019265209892940) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 963865985822670894) (lf 33539064438813) (lf 33539064438813)) (node (lf 1576312652513853518) (lf 124805711134758) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3326223) (lf 792723705108496420) (lf 3326223) (lf 3326223))) (node (node (lf 1035920284480454790) (lf 138547391594616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821732469624815622) (lf 7896125300132025040954) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 140751447810128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211591) (lf 6936768495413189017636) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384601) (lf 94567060045852) (lf 8117540271112959230008) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 123153356161052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364581849158054887438) (lf 9298122896727891165262) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111225344864161882050265136) (lf 7674584203072756809742) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1812111379) (lf 1144009971790233646) (lf 8560262142076933308496) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 8412724198492798189612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1144052852273938544) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653501) (lf 846764700942696470) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805797015) (lf 1135020364855738446) (lf 10805797015) (lf 10805797015)) (node (lf 103916332548268) (lf 95665565597742) (lf 103916332548268) (lf 103916332548268)) (node (lf 141302345474257) (lf 1022424878559035428) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 96767761432624) (lf 3490077) (lf 3490077))) (node (node (lf 12416524455) (lf 94565516541980) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 8265105217603160948794) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542568) (lf 639588119208902668) (lf 128108541542568) (lf 128108541542568)) (node (lf 3211609) (lf 6936768496512700645414) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155655) (lf 3162463) (lf 8560118003799113007142) (lf 155655)) (node (lf 12416589993) (lf 837765192095219740) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 9298122885732774887482) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 8559955859918876213260) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 98965106622492) (lf 1153042463234687032) (lf 1006739467)) (node (lf 105015240155303) (lf 125352379449372) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 9298167932724164952142) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 1153012773601722382) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 963869285229969460) (lf 1153049061915164752) (lf 10403111059)) (node (lf 3825524759) (lf 8486529189186280128556) (lf 3825524759) (lf 3825524759)) (node (lf 1108004270018969750) (lf 1022401787203895308) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609204125884) (lf 1044923084547358742) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12819112079) (lf 117656670568534) (lf 12819112079) (lf 12819112079)) (node (lf 1564735) (lf 7527109350565335220276) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 1022418281623388198) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309861) (lf 936849888300892216) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3424615) (lf 7010609521500759752752) (lf 1335431)) (node (lf 12550758563) (lf 1026919677798285340) (lf 12550758563) (lf 12550758563)) (node (lf 1679563) (lf 9371981919621785370682) (lf 1679563) (lf 1679563)) (node (lf 1958059) (lf 7674584201973245181964) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 138547391594524) (lf 8560226102284798001212) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 7600842279266732589100) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 1008923972329013334) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131109) (lf 882783598598979598) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 963872583899070522) (lf 14429642899) (lf 14429642899)) (node (lf 101716906541208) (lf 8264952088618760306734) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832722075) (lf 124805308334094) (lf 14832722075) (lf 14832722075)) (node (lf 141304359002337) (lf 7674737329858134196246) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11476967587) (lf 123153356161031) (lf 11476967587) (lf 11476967587)) (node (lf 4228358201) (lf 7896134304032744914996) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280644) (lf 1022424879901212728) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 1044939577892864062) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1613957) (lf 3359091) (lf 8117540266714912718896) (lf 1613957)) (node (lf 103915460059301) (lf 927853678659469340) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827885064449117683724) (lf 8486466156383682871372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 1153024868095590412) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863934074886) (lf 1008900883457245228) (lf 1153035866567475262) (lf 9961593105863934074886)) (node (lf 12550840499) (lf 7896044227642150830124) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 1035951067114553440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800679) (lf 828750302298963988) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 855787295844155546) (lf 8265060175009817395246) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810637) (lf 124805308399638) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 1153018271965249562) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 126451891093511) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369543875) (lf 1026919679140855860) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 1044959921273897028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375425) (lf 990910676015480920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187975) (lf 3473789) (lf 7969849224932702535736) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1144027563506122780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 112158240014412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 1153002877996924942) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 927837189810274350) (lf 936857580453101638) (lf 10805715087)) (node (lf 103915996995749) (lf 8265069181109560524844) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1144039658134306916) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 7674728321559367811092) (lf 1024123) (lf 1024123))) (node (node (lf 15944730714125) (lf 1008919575154917454) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 1008901981559586862) (lf 8389107765) (lf 8389107765)) (node (lf 53332690051153) (lf 124807724400708) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326229) (lf 828753601639153702) (lf 3326229) (lf 3326229))) (node (node (lf 3288670247) (lf 1144052852743716988) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 918836586618650682) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 140752723837016) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457357) (lf 8560118002699601379364) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 1153025969352065062) (lf 286731)) (node (lf 1400875) (lf 1008901980485435420) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1008908578629353530) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 720660612170072076) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 113258623778844) (lf 7674701321951836094524) (lf 9597722763)) (node (lf 105015105904807) (lf 126451891093532) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781587041621250719886) (lf 1035941171509903438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 1153018271159943182) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 1026919677798285319) (lf 1153049062720471132) (lf 1220629)) (node (lf 11437512784544570687510) (lf 9371972904725949218860) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 66526426882073) (lf 1022413881831981068) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529086) (lf 7674638250666331865110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819030159) (lf 1135024762902249558) (lf 12819030159) (lf 12819030159)) (node (lf 516143) (lf 8486340042399976734772) (lf 516143) (lf 516143)) (node (lf 1153045214430691488) (lf 1022425978204897318) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326251) (lf 140749837697080) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3260777) (lf 846773493277622320) (lf 1597579)) (node (lf 33538393350187) (lf 1135006070465789980) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893197963) (lf 1135009369001230394) (lf 13893197963) (lf 13893197963)) (node (lf 1071986468854513834) (lf 7231916387398939181068) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81000834017453136398098436) (lf 783720902088310828) (lf 990895278423507004) (lf 81000834017453136398098436)) (node (lf 97318524526761) (lf 8486285994806401679404) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901350691461298454544) (lf 1035945570093285462) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852564533) (lf 1153035863346249742) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 1035930175722176517) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665770) (lf 7527109347266800336942) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14765605018) (lf 1022421578547707918) (lf 14765605018) (lf 14765605018)) (node (lf 141304291885280) (lf 936831192174034966) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1351717) (lf 1144037459580928096) (lf 1351717) (lf 1351717)) (node (lf 1441185969646010416) (lf 9298086853637220974644) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108474179749) (lf 1022421581634715708) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 990899680899203140) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3408249) (lf 1153042462697816112) (lf 581639)) (node (lf 97318390243469) (lf 1035940071326973980) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 9371909871923351961676) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 8560172032700990390284) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222795) (lf 94567060602924) (lf 140750239809598) (lf 11745222795)) (node (lf 12550824083) (lf 837764096207568940) (lf 12550824083) (lf 12550824083)) (node (lf 14832836757) (lf 123153356292192) (lf 14832836757) (lf 14832836757)) (node (lf 974951) (lf 87970863104020) (lf 974951) (lf 974951))) (node (node (lf 10404224881745549475850) (lf 1008918475643289676) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4094124085) (lf 8265069182209072152622) (lf 4094124085) (lf 4094124085)) (node (lf 16980386013) (lf 1022435872735952918) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 1153022670011826202) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 1144040758250029158) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9371981916323250487348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 1022438074980466758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522881) (lf 1044956070567280732) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187973) (lf 3383707) (lf 7674728341350577111096) (lf 1187973)) (node (lf 34637904994347) (lf 117655261069340) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 1144026463994839116) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1153003977508569102) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 1035923580733145134) (lf 972886377472131142) (lf 11879456909)) (node (lf 103916265447573) (lf 927836089292013612) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 1135033558256975974) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050675347548) (lf 1153042460818767892) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069837) (lf 1035941173053407310) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 8486529190285791756334) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457348696) (lf 124809066578008) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277079) (lf 140748629737510) (lf 3277079) (lf 3277079))) (node (node (lf 3825541157) (lf 837764092583575580) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 8265069188806141919290) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 127558583386206) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457359) (lf 7674728330355460833316) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 1153040263003439142) (lf 548899)) (node (lf 90067113590792198824411146) (lf 95665565057052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012101) (lf 8486529196882861523002) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 882793497290637324) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 123154362794012) (lf 8560145037491505184828) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 138546787516444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 113257751642190) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7305757407988951777294) (lf 2007267) (lf 2007267))) (node (node (lf 10182836931263069331460) (lf 1135006071070359604) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 466997) (lf 9371981911925203976236) (lf 466997) (lf 466997)) (node (lf 12691900407449987383320) (lf 1022435872064864268) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304358953199) (lf 7305757412386998288406) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 104464343285902) (lf 1144031962157006934) (lf 104464343285902) (lf 104464343285902)) (node (lf 8523341883) (lf 9371783757939645825076) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 1022424879364341808) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 972880884343177276) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 1153029268558086192) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 963872580610506780) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 8265069198701746569292) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 7010591487311040937996) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 837764097751072812) (lf 882809986878046270) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 6862999537914772619308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573321) (lf 1135024762163953750) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007269) (lf 140747018584078) (lf 2007269) (lf 2007269))) (node (node (lf 5973155865) (lf 102263507779642) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 8412553062806469427246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555702301) (lf 1022435872199081998) (lf 53332555702301) (lf 53332555702301)) (node (lf 3416479) (lf 140747555454998) (lf 3416479) (lf 3416479))) (node (node (lf 99517413499043) (lf 125352379449351) (lf 99517413499043) (lf 99517413499043)) (node (lf 175925887434800) (lf 9298122882434240004148) (lf 175925887434800) (lf 175925887434800)) (node (lf 9003056068993060733092) (lf 140752723607612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522871) (lf 108862389338182) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3506553) (lf 7674692312553558081592) (lf 1630343)) (node (lf 130304007577741) (lf 1144026463994478620) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 9298167931624653324364) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523751535) (lf 8560226075896518934540) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 1144008872412823596) (lf 8560181070686570725444) (lf 1187857)) (node (lf 33538930286613) (lf 7600977387255553949740) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832672917) (lf 1144037459111116896) (lf 14832672917) (lf 14832672917)) (node (lf 16577781975) (lf 7674638249566820237332) (lf 16577781975) (lf 16577781975))) (node (node (lf 1270046982567772170) (lf 112158239719429) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 33539064504365) (lf 8265105211006091182126) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 1022424877887946778) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 1153042461221421082) (lf 3244303) (lf 3244303))) (node (node (lf 127005338427555) (lf 138547525812336) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 1144013269855305780) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 114355853836368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 140753058922600) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 3506559) (lf 8117504242315940200504) (lf 1253521)) (node (lf 25841409253391) (lf 1026943867054456860) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784527) (lf 8486466157483194499150) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 87970460450830) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 95665565057031) (lf 140750776680518) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 963864885774172204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 9372081023002843512934) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852565098911132447113276) (lf 747685509140365334) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569877) (lf 113257751363591) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 1035923579323858990) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961617) (lf 17181728928) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195163) (lf 891809493980594224) (lf 3195163) (lf 3195163))) (node (node (lf 7046897705) (lf 1008900880973791260) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 927843785873408058) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 7010402336126691033100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260753) (lf 1153042461892509732) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 7010591507102250238000) (lf 1335429)) (node (lf 11611234443) (lf 918833285130780700) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9371972912422530613306) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 1044923083876270092) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 8926396444) (lf 7969885255928744820796) (lf 13624369291)) (node (lf 3288719405) (lf 1144052852273938460) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1144027563506466894) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 855762000834707470) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639541) (lf 1144008871808794668) (lf 8120639541) (lf 8120639541)) (node (lf 123709622509721) (lf 140752723214348) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153061708850118846) (lf 8560136009401529499670) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 123156108083344) (lf 123152819290117) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 918833287546896436) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 1044959919931719728) (lf 1859747) (lf 1859747)) (node (lf 3440943) (lf 140750106132540) (lf 3440943) (lf 3440943)))) (node (node (node (lf 565253) (lf 3457393) (lf 7969930285327948841008) (lf 565253)) (node (lf 90673421238059478307602444) (lf 102262098051100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 9298086866831360507980) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 8560117989505461846028) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 927836090298646572) (lf 891817186132803646) (lf 1171471)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 9372081014206750490710) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523817079) (lf 720660612706942996) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 102263642062906) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276699) (lf 9297996778346138517550) (lf 105015911276699) (lf 105015911276699)) (node (lf 1567320846489067548) (lf 140752723230734) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3178761) (lf 936836693758705690) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 126452763590758) (lf 125905692598437) (lf 125905692598437)) (node (lf 1017924579749298371) (lf 9298167918430513791028) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108203214782563847118798918) (lf 1022431477776384068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 990906277968969808) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139269) (lf 3375485) (lf 8560136028093227171896) (lf 139269)) (node (lf 130304812884109) (lf 1035941170838618140) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1035940071998275660) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1153049057351761932) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 918829990421299246) (lf 1153035866970128452) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 918828889500385324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120960776175764) (lf 9298194966416557129828) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496543863466164280) (lf 8560117993903508357140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269899) (lf 1144026464464650316) (lf 1269899) (lf 1269899)) (node (lf 68723570860077) (lf 9298122879135705120814) (lf 68723570860077) (lf 68723570860077)) (node (lf 1576329145255452758) (lf 124806382223408) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178773) (lf 846766900637040676) (lf 3178773) (lf 3178773))) (node (node (lf 1035923583082487942) (lf 139646433427461) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821735768226848774) (lf 8265060181606887161914) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 140752723771472) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227975) (lf 7674638258362913259556) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646745) (lf 95666437472284) (lf 972878680890736696) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 1135030259721961500) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465358) (lf 9371909873022863589454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510795824) (lf 1153011674090078222) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 1144009971924451374) (lf 1153040265822011472) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 1008900882047959084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1144052852273938552) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224522429) (lf 855771900197453846) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805797007) (lf 1144027563976278094) (lf 10805797007) (lf 10805797007)) (node (lf 1135011022429913260) (lf 1135002771931398190) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890896033) (lf 936838889090973732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 1044931881311469616) (lf 3178789) (lf 3178789))) (node (node (lf 15637749927) (lf 94566053412892) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 8412679170193105797178) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 720657313635139596) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227993) (lf 7674638259462424887334) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286727) (lf 3244383) (lf 8560136018197622521894) (lf 286727)) (node (lf 15637815465) (lf 918829986595848220) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 9371909862027747311674) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1153002877862707212) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 102263507337244) (lf 140749837156408) (lf 1812045835)) (node (lf 97318524477583) (lf 1135032458745249820) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 9371954909019137376334) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 6936768483318561112078) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 1008905279020367877) (lf 140751984640088) (lf 12013723795)) (node (lf 4228276263) (lf 1026915280557473836) (lf 4228276263) (lf 4228276263)) (node (lf 135254360244374) (lf 124805308317708) (lf 135254360244374) (lf 135254360244374)) (node (lf 1139544861982818492) (lf 140748227002390) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10403111055) (lf 117656804786262) (lf 10403111055) (lf 10403111055)) (node (lf 516155) (lf 7600896326860307644468) (lf 516155) (lf 516155)) (node (lf 141302345375905) (lf 1022420480646676518) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162407) (lf 990893083829436472) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3457383) (lf 7305757426680649449520) (lf 1597575)) (node (lf 12550758539) (lf 1035926877187244060) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 102262635364410) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 1153011673955860492) (lf 1859787) (lf 1859787))) (node (node (lf 81000833945388945089052676) (lf 138547525812252) (lf 1153035866433257532) (lf 81000833945388945089052676)) (node (lf 7583703081) (lf 7895990184446622285868) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 9298167937122211463254) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121131061) (lf 1153029266276384782) (lf 8121131061) (lf 8121131061))) (node (node (lf 963853893275631750) (lf 1008908580172857402) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416516248) (lf 810743597954924590) (lf 12416516248) (lf 12416516248)) (node (lf 1802442) (lf 1022408384407977998) (lf 1802442) (lf 1802442)) (node (lf 141304291885280) (lf 8117459187627968741398) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12013838499) (lf 123154362990688) (lf 12013838499) (lf 12013838499)) (node (lf 4228358193) (lf 8265069185507607035956) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 1022425979412856888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 140750240350270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122887) (lf 3424627) (lf 972874282844225584) (lf 122887)) (node (lf 95119232770189) (lf 963882476215304220) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 963882477960216652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 855760901323079692) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593105863866925062) (lf 1026915281966759980) (lf 8560262132181328658494) (lf 9961593105863866925062)) (node (lf 12148170915) (lf 8264979109117012951084) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 1035951067651424352) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800663) (lf 846764700808478740) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 927853682350473292) (lf 14563942553) (lf 14563942553)) (node (lf 846779546229620890) (lf 8412634127599762243630) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2072797) (lf 1022420479572934678) (lf 2072797) (lf 2072797)) (node (lf 3326217) (lf 7010591495007622332442) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 1135033558861054054) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963909) (lf 9371972909123995729972) (lf 13758963909) (lf 13758963909)) (node (lf 128108608413863) (lf 140752723673156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 118757993988184) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253511) (lf 3506557) (lf 8117423177522647384120) (lf 1253511)) (node (lf 8707709974640019669132) (lf 1008923970718318620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1135019264605814860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 720658413281001486) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 963865986829303854) (lf 8560226107782356140102) (lf 11879456911)) (node (lf 103915996995733) (lf 8412643133699505373228) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721043) (lf 1135032458745413732) (lf 52232775721043) (lf 52232775721043)) (node (lf 1040507) (lf 1153029266679037972) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025429) (lf 1008919575289135182) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 1008901982096457774) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 124807858618438) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 846768000148668454) (lf 3162391) (lf 3162391))) (node (node (lf 3825541159) (lf 1144052852877934716) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 9298077849736501100602) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 124809334472796) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 1153022670682914852) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 891803991993270310) (lf 548875)) (node (lf 3154485291) (lf 1026916379263352860) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 1008908579166224442) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 792721504743063564) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 117656670355484) (lf 7969849227131725791292) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 1135033558256893980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416656526) (lf 1035941172046774350) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 811059) (lf 7674674275065304383502) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 98964972896308) (lf 140753058463838) (lf 83417800140907063963435012)) (node (lf 11437512784544570589206) (lf 1035922479812231212) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 12691792317210438467608) (lf 1022418279878557708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902398014) (lf 1153018271696814102) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87971266216078) (lf 1144031961552699397) (lf 87971266216078) (lf 87971266216078)) (node (lf 1040447) (lf 837768494254080052) (lf 1040447) (lf 1040447)) (node (lf 1153045214430625952) (lf 1022438072832983078) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375405) (lf 855787294031331388) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3359083) (lf 1153024870511509552) (lf 1335443)) (node (lf 24741897609229) (lf 1144013269854748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 1144016568390189114) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 792710506539778060) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 783720902222528556) (lf 1153042463503122492) (lf 112711552835723)) (node (lf 97318524526737) (lf 783720901215895596) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553901350691461164236816) (lf 9298194958719975735382) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980549861) (lf 972855591146553358) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 1035930177802911802) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1654938) (lf 1022424877082640398) (lf 1654938) (lf 1654938)) (node (lf 17249059040) (lf 1153035863883120662) (lf 17249059040) (lf 17249059040))) (node (node (lf 55528894341157) (lf 125353251962980) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926021685304) (lf 9371873829932193398836) (lf 175926021685304) (lf 175926021685304)) (node (lf 9003074085041039229124) (lf 1022424880169648188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 1044942876427747396) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171591) (lf 3424633) (lf 140749300285488) (lf 1171591)) (node (lf 130304007577765) (lf 112157702848540) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 8486511192379956658252) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413527748780) (lf 1153029266142167052) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13892706443) (lf 94566926450732) (lf 1153049060707205182) (lf 13892706443)) (node (lf 837768498751226002) (lf 837764096744439852) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443449541) (lf 1135030259722092640) (lf 16443449541) (lf 16443449541)) (node (lf 974935) (lf 1044923084413141012) (lf 974935) (lf 974935))) (node (node (lf 1270030489893355530) (lf 1026932874152804428) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 4094124077) (lf 927837188266770478) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218701) (lf 124804636852246) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260685) (lf 1153024869035114522) (lf 3260685) (lf 3260685))) (node (node (lf 6912598055) (lf 8926462064) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 98964100481076) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 124807858077766) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 140752253616220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3408255) (lf 8560172056890246201400) (lf 1253509)) (node (lf 34637904994343) (lf 117655797940252) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139599) (lf 9372081008709192351820) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718383) (lf 792721504877281294) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 95666438012974) (lf 1153040265150922822) (lf 14026940557)) (node (lf 101716973625493) (lf 9298086849239174463532) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 1144040757645934694) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347516) (lf 140747421237268) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51131384569883) (lf 113258624057422) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 1026916380069101614) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457348688) (lf 124809335013468) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293463) (lf 828759099197292592) (lf 3293463) (lf 3293463))) (node (node (lf 7046766629) (lf 918828887084204060) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 8412643141396086767674) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227497) (lf 17181728862) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178833) (lf 1153029267752779812) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 140748629196838) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1135002771930857500) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1026922977138868282) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 936836692819181580) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 125353251864604) (lf 1153025970828460092) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 139646433361948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 1135020364117442638) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007219) (lf 7674692289463813898254) (lf 2007219) (lf 2007219))) (node (node (lf 10268876947) (lf 1144013269854748677) (lf 10268876947) (lf 10268876947)) (node (lf 8120639541) (lf 94566053969964) (lf 8120639541) (lf 8120639541)) (node (lf 15101272279) (lf 76972458491916) (lf 15101272279) (lf 15101272279)) (node (lf 141304358953151) (lf 7674692293861860409366) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 104463940632718) (lf 1026943867054456837) (lf 104463940632718) (lf 104463940632718)) (node (lf 69823216705583) (lf 7600977391653600460852) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1022425978875985968) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 990895282852692028) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3375473) (lf 7674737344151785357360) (lf 106501)) (node (lf 90671650296583557193433100) (lf 1008908577555300380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 8412643151291691417676) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 7674674273965792755724) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 918828890909671468) (lf 7674737351848366751806) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 7896017206044386557996) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573265) (lf 1144031961552912470) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547829) (lf 1153049057485979662) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 102263641997370) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 8486340039101441851438) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725987057693) (lf 1022438071222370318) (lf 68725987057693) (lf 68725987057693)) (node (lf 3514795) (lf 1153049058022850582) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 1135032459349426276) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 9371909858729212428340) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1022424880303865918) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 1044943975939375174) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3539321) (lf 7969840217733447778360) (lf 204807)) (node (lf 103915460010125) (lf 963883575726948380) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 9371954907919625748556) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 1153035863212032012) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 810743599364210734) (lf 7969930296323065118788) (lf 1140973581)) (node (lf 31339638464533) (lf 7896125292435443646508) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482261) (lf 9372081019704308629600) (lf 16443482261) (lf 16443482261)) (node (lf 139654554501334) (lf 1153018271562596372) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12550627475) (lf 112159112495180) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 8486466139891008454702) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701903) (lf 140752723329050) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260687) (lf 140747823890458) (lf 3260687) (lf 3260687))) (node (node (lf 783718705347707014) (lf 139646903238768) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 9372080995515052818484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 124808529166416) (lf 1908841) (lf 1908841)) (node (lf 3342661) (lf 7674593222366639472676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384593) (lf 3539327) (lf 936849883871707192) (lf 1384593)) (node (lf 34637770743823) (lf 1035951066443415580) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232104501263) (lf 963883577471844430) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992464) (lf 1044923084010487822) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 95666572296238) (lf 1153049061244076102) (lf 1204243)) (node (lf 9002857885867424759956) (lf 963864886311043116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 138546787582064) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719037) (lf 792721505414152214) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569869) (lf 113258758340686) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 1035923579860729902) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345474265) (lf 1022418281489170468) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244315) (lf 936845490254381104) (lf 3244315) (lf 3244315))) (node (node (lf 11342766245) (lf 1026915279751708700) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9298086856935755857978) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659625) (lf 7305550241306580729868) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473751) (lf 140748494979108) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 7674674293757002055728) (lf 1597573)) (node (lf 11745452195) (lf 927840484519739420) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1035930176393625658) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 140748226920460) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 9060614172) (lf 891816086621175868) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 6641611587432091074604) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412305) (lf 9372081009808703979598) (lf 53331750412305) (lf 53331750412305)) (node (lf 135256306630834) (lf 1153025967741452302) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 1237015) (lf 918836587625283642) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 6862999539014284247086) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272265) (lf 1022398488803180558) (lf 15101272265) (lf 15101272265)) (node (lf 140754603131070) (lf 1153024868766679062) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1335331) (lf 123154228707424) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 918833288083767348) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 140752723509296) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 936853186835775550) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3482023) (lf 8117504237917893689392) (lf 1155205)) (node (lf 97318390292645) (lf 102262634922012) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140365) (lf 9371873843126332932172) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 1153022669072302092) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961448974183116652550) (lf 963864887183458348) (lf 7969930293024530235454) (lf 9961448974183116652550)) (node (lf 434227) (lf 9371756731943835041836) (lf 434227) (lf 434227)) (node (lf 8265082710607389065360) (lf 8486529217773582450784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 6789095454835348815892) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 1135009369605242938) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 9371783754641110941742) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843421) (lf 124805308383252) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 990879889287249946) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 126451354222599) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 9371954894725486215220) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1022435875822960708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 114359947477072) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3391869) (lf 1153024871048380472) (lf 204817)) (node (lf 6936768500368374268044) (lf 113257214492700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 1035940072535146572) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 720657313769357326) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 927837185984806917) (lf 8560262135479863541828) (lf 5435957261)) (node (lf 93091568007182266614972436) (lf 918828890037256236) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134155184308372) (lf 9371981942711529554020) (lf 134155184308372) (lf 134155184308372)) (node (lf 13872496543863466033208) (lf 1153022669609173012) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1532059) (lf 1144026464598868044) (lf 1532059) (lf 1532059)) (node (lf 68723570860061) (lf 9371909855430677545006) (lf 68723570860061) (lf 68723570860061)) (node (lf 1576329145255452750) (lf 124806919094328) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3195157) (lf 1044925284241702948) (lf 3195157) (lf 3195157))) (node (node (lf 1035923583015338118) (lf 139646903238776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 8412634134196832010298) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 1022438076188426328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260743) (lf 8560081973902582349860) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646761) (lf 95666571690012) (lf 1153040264211398712) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 1144037459110920220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 8486511193479468286030) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488242360368) (lf 6936723447322287325198) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 837768495797583924) (lf 990906273539784784) (lf 10134659219)) (node (lf 3825623079) (lf 1008900882584829996) (lf 3825623079) (lf 3825623079)) (node (lf 135254427492550) (lf 1022395190134030348) (lf 135254427492550) (lf 135254427492550)) (node (lf 139104127525053) (lf 936836693490270230) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12819112091) (lf 1144027564110495822) (lf 12819112091) (lf 12819112091)) (node (lf 138551150198964) (lf 1144009971320356910) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345474209) (lf 936838890701586468) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195173) (lf 140749300826160) (lf 3195173) (lf 3195173))) (node (node (lf 11879653541) (lf 1135001672419213340) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 8486466146488078221370) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 6051198665889813790732) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277145) (lf 8560081975002093977638) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p36180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150429651db884a14ba8ecc4252379475e36385590e151f9641f87e4a3ab18dc24c841f0146111a8e9c67923a3217c4308838a39f447c41b51cd8c6e46d433c879910da20da8bfc64d22fd472e32a91c98dce1c328e3c2a50cf947162cb86af0c8616c28e1c1a903bd47062cb864722fd46fe31191bd82be14ba3d0d1a710d51ce639c87a0a3770eac185479d8f3a46e64288824a36f084c13d51b5841e0a7c13d43238646185a8d9c3d50b811fde413883f0fed46c610982c3066946be31191148e171b9c38551ad8a62149a8d5c54d23531ac438051a790da21723cfc83f0f3d46960eb866b03b5468e02981d70cd639028d0c03f233604723a1c8350e85467e1dc83eaa33b0114049844b016d0bf602181f70346071a179c2f30d2e0bf2142c0f10339054e02981f9050a075a059c03f04a202ca0a8c153001605428cdc1030d3d46661628340a32f102c24084c0a32b1a6c27f5193a3263dbc0fa8f7ca32707c40f98f8aa32301040a080808b9716642e5862ca31f068c0e2518d840617fa8c5c6b905ed462602a83bb08420fa28c3c5970b360f328c2c1f903ee09828c0d1811f5e0ff47e04fa99f520fdc1fa8faa9f533ecc1fe8fa8a307359c1fb8d6aa30310142008faaa2ff086c3165173842e45ca8bac05322e945f602981fb010145ee080811ca2f304040a0811ca2ef085c32684250c5945d60ed803307d945ce3358292a2e301542078080a2df3f5433a8fc2a2db094415d516b8b321b4434f516982020bbc08e51678c9a09828abc4190c01454601f80b28eff216c3bf4e4183ee014c0d181da99b30a14655c05303f20772646c06307ae1cf43ecc8590fb112e625c808098bb190c3578702908b106404047b990ba1cec3db8845065a184c34846078c0e1834348832d108e21443dd428d8a7e452a111ca8b19de1b9c11183850d92317465585550e1e21ac437873b0e6a1f1442e87b9191a33647208c1f0dce1554387886b0e7621741468ced225f151c2944c8d870a052c0af8c1f05860d441974c5d99de2a2c11183850dce27048ab8c8d2286052c0af8c5d183e0d44161832f0f6e1cec42e828d222a33b2646ca8b19de088c36483850ac21b9c646870f10d61cec407912f0e5e3f4a897c18302fe140466c85090ad9323667782231516155c8979151191a0e8c0c58c5d22c319c424951578ac201e403e807f033a33ac397832706363e328a9c15902ba00d28a1d12b0a5e44e621783eaa26b21b43db511d8dce0b0c364833522821c32705d14f0ad531762b084250856149462e8c8d0a6a155c24b84c3a1fe12f625e80790985336629a9161084a31724dec497083e111a146c53706be1bcc378911d0c5e18e431e86a10d5633645874223951633bc11187c50e761edc435828d137a45447058c1e851b1b9c0a5815f183e0d441c59153065e1844346870c84472a2c6779143183e0d441c582230aae323421585270a6244d4676828d19d544d61118cef0aae3234724c42b2229088e6778a8b2286307c4de814b06a20e2c1d8829b0dce44d48b18ced16ea088c84991390f721cd443787111f4619440be8294937b33bc1c58a8b06a226f472450cb892e15ba4ded157137a454484986fd21954586298852c9c931584677872d137b4544866428d8dce1af435186f110ba1cec3db886b22a618443864223951633bc8a18c1f06a20e2c1d78561042e088c3968381212d088e11186b319d60c745e44223842e2c3c111862b0c52189430f8a8b137a0a34380854918ba02e40518e48a287057c8b0834904422dd41c88e2922c22c3c10d83489c831b9c1c2839b16ea45847148b0f04360d1c1bb914319d938a614e8e409c171b9c70583852279382e3738e0b069208847148b74a2cb070413151638dce0e5c33182130e2245041985161858a2f241b1838f22bf0c541d7515d858a0bea2d7c5970b5d456e30f8706a2b31dac4248754a2af14c42945155884a14b28a9c6e7065a0cc4346814b0e1e45462ab912b19191f3639c87cca29f447c407514d8de61834196514b8856149a66ccbc919b231748a4c1c1228f165c1e585b6a28b1aac31f836d0ddd450e1a586f10de61aac31f8bc906e62c3a89ec6c90e1d44d6373913d0e76217489a87b90e6a21bc38787110d0618143775135865e1a2489a514190de44fe43087b8a27b1b9c3db886b065e1a34387513b85820cb289cc34b06620cbc10882c1161e0de45e45137892e15aa89ac3310c1a1bba899c4150c0144c63a888590fdd44be2ab8c8d225b057c895c42b0a5d0c8e430883086430c8c03d8320a2531a8c31e86eea24f142c36091258d4e0c7436f5123853a198c1c883ad0e1a44863e2911f90da21aa88ec63f0de60dc454551198d621c1a720c367076138a633183910e21382e36482cb13821c3c3858385073219443308b75191a08840688299052a07e40ed428d851a307c110862d0df2057c296428d8dce0e2c146873522310a361c587c70a4e26f437e86f90a9218b45458c5d042e088c1a88b0f01720ebc0518e131c820a340c18e29060a382a88cc7b922321be43168a8b041a0d4488dc2c3065944663dc911b0c962c3c1a782112231446e383862d0696083488cc331029614b288bc3bb07e144562a38526a227154c20f83d508f1444603a807b057517ee1098211155d17e62fc807f0bf5) (ReplayFast.packedGroup 6 0x20d44164757906a1d5a3efc8350fe91f7641a87de8fa721243e9476b90921daa3b0c8490ec11f3e42487dc8f6b1f3c3da47978f9e1e5a3f3c8170fcd1dee40b877a8c2f20fc30b4805907e20f2401c851109d1ea642887a89003214440d47c38f8620323f0c7c310051f5e3e187d68fa31f0c40047a38f861f823c6c80b0f451e2640587888f0b202c3c2401790b6005a3c3c85b0fa11dd642d87748e8f2164402474590b21e1a10ac78d0429018e3a380628e7f1d14031473d8e7e018a399c73d00c5005e3998016a4231b9c908432d8dd20cb219ac6e906690cbe374832e86671ba419946ed8dca1bb237ac6e50de91bce37286f2a2531b9489447138dce1c4a2d3c5930b4d16a62c985a8a273015489c52c380aa4b0a8e1c0532385468e0fb91a2a34b014c8d240b381da02ca418c5971061467e02a919ea3d3086c8f451d78cc2475a8c7c1f7231d45e60209178a2f701048bd51578412455a0ebc05303ad076602981d883b7014c0ed41df80a6077a1f6c05507d90fc602a83f087d701541f543e980aa0fa21f7c05507dd445e02a911683bb014c0ee41c58086071205cc03f017102d601f80b4835716740d543bd8b360ef208ec0410239034e02780d28bab16642ea412780a2049a05bc03f016d02ee01f80ba8b63165c2d845b58b2e16d22e9c5990ba517462cc85d08b9f16642e741c38086070a0e5c0430395071e02181c68393010c0e443cd808a0f328a2c6e5228916ce2cb85b28b6f165c2db50c38086430a417c053105d461e0229186a5ab142c88345418a82149a969d16f1efd4b4604c862ca59f178418d908896332c6415082a515612c665be829d16314b361f6859b0d3d4b2e34f810b20354b26314869ea03718a4313809f23bd3c2e7fd901b060a3c2a963c65b0b7d4b1610b80e901de0a4c7208262a58711fc89c52c1809e014c14952bf8c7606bc11c52bd80aa140295dc59d0c52071c13152b9883e125c23e52b7a56e155c2aa8c7aa56f32142ac8ca6a56b051c0ce52b382920c7a861c069004a071a74ece9d218611cc85e52af8b2a197c36692aea563084c956c397255949262b9885fa492217a957c1cf0b7d4ab633187b78dca1eda955c6a90c721bbe37286ee8f631eec42887b106191e5641f8794a5533fa477182d720bd448689083aea54f1dcc0a65003839e400a952c21324a11bc637286f0a277084c89d52a39da2059470f52a1848218b28d3ced11c3e05947a147b78dde469c3db47ed907e1fb294fce1302ca3cea94ec8690f9a0eb28fec6e523fa1bba3c9c1af0f254a6e16082daa5330b3c34f481d85b61eae40e883f0f554a5e108834f24a11e4e35685930c760a7410783610b4e08e440d88510f25209614e8824a52b0afc18a830aa5271e7c3de479990da1e62940d28100c54a46031928101593816020803f008a38142d18e00a51f44d43e24825841e09ea3f5c82510a21faa946c83f10391d4602388590ea20302936c65b0b791d06424874100c512b6256926d00c549c6031927103614a2e40d885110c54a2627c8194a50f1fe43b3c8590ecd49d60a29274a50b13c44b047fb8ff61d7e42d875ea5070b0416e52818e961cfa93fc0f9024149f6186927b90e22af642887b0908f0d8c1b38abc8d23214442386908f4f21843d347fd90921ff293cc8590ea11fde41387bc89eb1b2c27a87f70b791d2e42d874aa4ef051c93ac0f1010149ce079808097170d941a98b8a933726644cd8080a4e31dfc39f474380c61d0c3ff526da4da1d02937c7fd24db21243f9526b85a20c7a934c04f05311e064248780937726e44dd8080a4cf03a40405265a2420eb2931c149010149861dc84daa4bf18fc1b486f2a4bb0b3416591eaa3eb19bc8fa471d8da2199c38e51a98a8e46a292dc61d2229496686e85a31fe51f063e787c0a2371ecc413c83f104d21ae374839522351ede43587b70e1b1b9c386868d0659495e30e8526a4ab44d442e525385360a42928c6e9070e446a927c07f057549368ef862ca49718dc8e3524990c220423f4c86d0fd146ce2ca91b2a48f1b1432d870aa27b1b9c89e52458c4e14b2921c3d50b7949062ec8678a47f14d432080a3137948f61028328a4770da491cc29d076148de20a8080a3e348cc1a3852d059647c23b9c8590ee548d63a18062a46718ac296523184061802917c5170a0520ce32a870a8c2f20cc30b522d8da61c6a915c62b0a5d48a616582cd23db47b429752278c56149a912c64b2231488e21285268e6b1cd442f5221893219f290fc22105654876110862ca4371c8c34d8348a433034424752178796118290ac221073a19bc1a0869b0e451c463738710a427089c0b18346a4231984388520f884a4452906c3b1102b217c43087c68e6f1cdc40a520b82be14a2904c17f1fa5481e1828f34a40b1ac426f42b7873e1c8a159c2b700ee0aca901c6630dce1b241cc870ca40310b42148034a3ff1b9c37691fd8f4247ee37386c50cb61c322e0c5950b8147e62cc866907ce1b542ea51f7884245fa8fac39d0e3920c60fe81f70b6120be2cc859d03b11cee39d882f0c2d1e6e30b827b106221843cd51f38a4202028f8c2cd23db10c48f651ef813a05848f6c42f006947ae2138423006947a61bb864b04c1479e0af91e58a7e14a28f1c2a50cf147868dc8870a3bf166c2ce8034a3bb)) (q (ReplayFast.packedGroup 6 0x38cca2d817f1e8a0594a2ec4cd1dad516e0a38a5d033a282403b81dd039e40028e9c63323a551661fd8740a8af15842848f7f01e6060c262840b0a01515607a84c528a701fc15c5451a2be2054a27c6330d560d94377544d876a19e440287caa89718743158260a893192c3598706a88f112422c862ca88b11642605443899e1a7aa20c42508cd50fe3b08754a87b042434f543b81f20442a1cc11127a22122a1bc2e9023950d60fb81d6a86716b43015431821e002c052542f89f2049aa16c5c70c0150ae9dd8110a85303ec0b28110a84f1d5c4045425811e02d2a11c3e907d6508636a8502a83f021406080a7283b1d2c3a9541b81fa053c090876b0eed506604380a5282f053c3b987488e1b447c89a870ca82b1f1c3e2913f223e1c32a09c6e92826185c3de88730e19504e345868f28234724a07d141065950360ff81c6a3a7474c376540ba4024f3aa04c20103890b6e15f831505b548de0229236a80f200c36e5405831614baa01cac706d23042a00c351145d4ffe35c84e0a7fb18148e453fba51616929fcc68d06594fde06c8f76a7eb05041768328a7e7022406053f181b639ba9f7c14105f54fb603e807f064d4f9e03b93e6a7d71a6c28153e9821600d29f3c075064d47fe35191fea7cb01f4193516d881245b29f1c80310e14f860d081b0a7bf09340e253dd869a0d841b189eca7b70a2c07382b0a7b30da41a9836515694f5e3d086f2a7ab1e843785243a4860a529e9c0eb01754f463af8768a79f19a431653cd81c602ea9e5c7a905b94f263598375058a1c0c30f8346a78f125c62353c5902a457a9e1c1ef24694f0658d837317a14efe35186f0a77b1a8437853bb8e9e1d8a9dcc2c1069a0cba9dbc07505714ed632583770e054ece31e86f2a7630c5415f830ca75f2fcc24b8be2a75b18941a453ab8c961c0a9c8c6bd27214ea635c869ea74f19a436a83e70b9d4e9620d8602a7470d6442753a18d661c0a9cfc6bf0d214e763068332a737085c14a5399842e18b29bec63d26f94e5e337839d0e452ea65ce849717514b2616292c92331457e1b2915ea72b0c6c36f539386761a7a977c6b725dd4e4637687a10e1d4da638f87210d364da29c7c5990daa1a7a9c6c63d18a14e2e31f86eca7131b343618ceaa70f198c5ba530b8d564c2a9c2c6c90d8633e29c1c1c105e54e060e085b0a6ff073c13d537d8c7e2b7288dc6cd039e4abc88d830aa34319948d04227844e0d129bdc5d70ba1452635a9148a6f307042db537786de1aac378537590061b7a9b9c6a325b14dc63158264a6df0b0c197536d83f607729b5c5d70b614da63128340a49b058c0b0833f24994d9e03c83cca6cb1c5c34f536389be137435a83cca6c30a741d6535f828a0c9a9aec36b0de54d6e03a84c6a6b31b4c3915357892e43fa12cc2590c594d563af873ca6a707049a8c6470b6d4d3e1ba8706a69b0d3c9a5c21106614d2640187baa68f138c0a384130a454d1610d8340a6870b1434f534190de1cd4376533f8c721aa4376533d840616da99dc21b23314ce60489150a66f496c3804541884a150299ac77b02f14cce88a861d23514cc636886670e354cbe31f83690ddd4cb63d0870aa657142c2b648119022203c39a911f0dda181438553298bae0f3c2e753218b9e174c30c866b10624c840eb53278f421bba992c66b0b9d4c8e0d381c2a643068c2d8531f87720fa293ac53325b2125c93a8866a63b1bbc98dd255065d4c662a792e2a62f199c368840d0836173a98ac6670da217542e7931383fa180a988c1fd03ad4c3e29f8588a61b1a4c27f530b86de1bd23ebc3c10fae018a984c6430d5e1c02983c86d0db64c16405884aa607209c436530186260bd2973c64325cd4bfe39a884ca5fb125c88152fb841217f297cc2090c014bde2a684dea5eb0a5414b821f03b54bce1108340a5e3466c08e52ef83820bd2976c3cb09b54bae3b38732a5d31ad42d752e78d5e16ba972c5430e01485e3229216a5c7192438052e18966108424452df884a151429352dd8cde48b296dc66f0e414b6629992d78c7a1bb2963c6450d6a0f2c2d74859892e2162962c21306be1bd492a8330a577192438152918cda48b293fc6490aa21c0293ac7370ad549b6311871aa4bf14fc293524381ca02028e6c63d0a6647fa8dac213066946c61038600a343083c30b448b8c46122a8b6c3b907d945a6336871aa29b00dc94851438dca453289dc2af2589448e2cb92ba89eb165427a511d853e4732304c13f2341181e3048606a2271b9c891486d8d96490a430c0552285216e1ca911c90b3197488948518b2a4b1a427c6e922752126024927e907f1654936483d840a49d241ac6e524bd20b609d831e904319648da481b872646c240cc14122d1205e076916c86631ba419845a58b261692087c039021d16f62ca85bc836300ec0d843c1807a0f02054c037015102ae01b80aa814b00dc05240a7806e029a056c037015904860248120822700e408940bf808e02fa061c0470185030602380c0818f011c06340c5808e03120e8c04b03a1045601c8114836700ec0d94111807204421ecc04d07b10f6e02683da87af01341eb43dd809a0f72387c6e70e1d16fe2ca85be8f2321843c847e390c21f8a406c8611031202e43688208f5b21b43d647d5906a1f523c1c8350f051d3e41a874e8feb) (q (ReplayFast.packedGroup 6 0x191c13054878c66521ca4d480d901a20e2a03d40710e1526e3198a150d461bb496c85312446281aa4bc5eb0b4e525c36e54998bd61692a4bc80d1099525688f91c8a9271e5c42154918a6e0d7c379548f900a19e2a46d11f0e15522e1c58a04a9131aac1ac86eea90f14dc9ae5485a39e1c2aa41c3cb09c552061a986f2a703191c9c0547f8a62452a111c223198951f625e84c701d2124aa37c16d283d519616b81b0a67b049c8b7c1070d3d405621086711e613236009800b08e603045abc3d711ef1e8c3ad478d8cd60a42235c0f90225118e235861d08c51e2e22f844d0c5907462dd81d08ea3191c2d845ab827607ec19243dd8b7607441ee87a30f1511462d58451079912c630f862b08cd129e35b85b689231e8c3b8448b89161242155c6670e4502a639f878d0555020e2588fd30962129c9988561010632340548fc322de159c7e48455a02a1802054d473094e020c1508c8d09624cc42b08b570cda45a439086930152148c03d8149027a0774105cf8d28ca3c1a054c56105422d5c15382a90ea2131c210843308da35d41528fc90ac63f3c22b8455089e387c3168fb1006e0ffc10581dd11ee3db4094804b0e661cf493c874b018a02a473c808703163d0a105c20b267a17e2105c2a505420a6ca37821903be082c7c68321040209a417684e084170a6c18983ab041609147ce48f79f9218041938fd51f1a1b6447b88f301011d462b0807700ea03a4077947d0c02148c73c8e1f1faa3f2404280370ea12d5e1f784c5202601d43008523064e51fc5ab547d80ee01d41938f8c991b020c2588c8d1f8645bc2b3841b1f9132361f9807f00fa020c15482a70962105c205841128fa0c9c7c68fc91f723ec4a3f8135009a0edc01e8c8ca8ff3f242768fb8a8fb106403f807d01060a8425393310aa651cc1938b56810712c4041947328fd020e041846d094e4cc42b083ef28fa131407a80e9207611dc746547d810612742588fc2810712c40418433094651cca3e947f80f201fc15c8f7ea8fb15847bf8fc328f703d42634b5b80ea148a041c4b1094e2d6c041546988ae131a5adc5611efe03b45ad8fc30ace3f24a3982b928cf01fc80ac07b0a452d6e6ba947301da0acc15c9455048601fc3369447098d020e25884a72662158404180d509523dfc70f8fc301ae39e480a82b928aa01fc03d820703f2081424185231faa3db47c68fb929023f22041c4b116b6020c70f94671cf14ede03d93b6a8cf021406087530e9602a41159473056551961828f6c810712c470f80e7202a0ae410281f903fe0784159822b09623d847b68f8d28ca1d340548083010e034c7a1866d03161c82a32c7810342519a80ac66f05161c825adc4b11efd238e0a2819c896351cca3d88e30962129c998946500f201dc06a80f101d60394300901528d20a84153867521fa395c7568037010a1d449af90788ea3011c20386d9026a2d6c39985530ea15196a3d88e30962129c998856128ca51f4a3f819ca90313b436c85bb195951fe03d81450c020ae4a3490150cea0a8487e90e920f213b436c8b5aa8fb4cc41f783ed0cda0eec3908185091d51962b09464a8f7129c2b0947691c712c4253856128f651b403c807f0836238ca3982b9209d51ee96f84b1094e51cc881910709461584a31901505422d2c2858b42a8f31a4c26f5477828e51b4a3ac079033951ce33783a10e4151be5538aaf155a142c2f09108a8d344142b39108a8c318643118466a02b413c8248567208512c6253933128d219b48b487210d260e842584f318c9a4e62258c0f328de0a842588f310832180403d94709e6303cc2b0946128da51c403d81450272077483f8f31060a4052a38c5610339518603e807f0816105c19390ef220e060c5ab92cf89e63cc2258c0f30ac212c4a3284c6896312c421092cf0c0217e410186450b6e06148b68492a59f12c4079856128c21424079935f16ae142c47b88f3010204fc270844f09bd2d5e5ab92cf16b551be079856128c606740c1807b028a3c3c0ee9023060a4002a36c1470a4551a60798561098a519603e819c894f129c91686230da61c7c0bf852e8efb44d43a4c7c5075d129e3be92dd25221d24253946891c7440c46fc675221d129e15282a9054e0a847e18fd328d645bc24e84a70ace08240fe820311be238c7e48f8d1eda3d840d09464a8d31d243be93311f863f4c8b785671f92516e20d8600a8af052419347498efa0a9415482a10da64a442b084bd0866515c26280e901de39e470f808501521d2493c80bea8af102c20b84fea02701fc03b84c48efb1b4c38f92dd252215843be945528ae412420b84c501e63dfa3bed2dd0ac2516c3be84a928d91df696e86d30e3e516ca3782b304560e14916865128d2128c31a8fc30cfa03c442182b90f9a07840ff81f907660ec47f9901305a605fc0c281a103623d4c756877d01121d42a37c561093a51b6a318fc2a8d34b74a2d856128d2518ca35cfd31f8615947e754698ac2518c7e98fc30ac2518c159822b094e159c7e49469057203b40738e1f1cf2021405487510e9151a60f0820503fe07e47c68f611eda00ec0d0804b28cb519439e877f28cf0c540d8546582621334768546381e20ae4a30c07b0339516e998929125ba1b4c38f8561209e410c7bf849d0ace1594824945b28bf03ac95a545ba09a) (ReplayFast.packedGroup 6 0xbc0d489a52a2245d409349a5809a3aa40258e851276076c01789751d62390473e88790d6a16ac74984d91d6e103c2ff44d98d6a26d436c8ea71226136416b8e6492eb04f4a17493b80963a147208e7d009a3aa403f807b12763ac427c83ed0062049a49dc04b1d0a07ec74981fd1d6e01ec43c86d912260b5c73288f581fe047243cc04b1d0a0134754811f1a7a1ae443c84f92a223ac415e81a9058a23d40ed81df03fa07ec96e8eb71d261b6449d89e1138a1b241ca831124f647ea47acd3d009a3aa435c88792a220b140258e8509f23ac475a85c707ce4cc475b8e9f03f6074c74986d9127625d44f088f50426155c330885b134a4ffe0a591e49d3f0134754804b1d0a171c75b88792662144427c8eb1064e39e474981830db23a7c1c789e090f3144443c86b900963a140268ea91a7a545a288c1391cf1015e0268ea900ae016c27284f90a223ac243cc879009a3aa4206840927fd21e603e86b9009a3aa469e80ff10f23a4c171951290f30134754840d00fe01f403c86b910f126d636c85a313691f563ea87fe921b0b5c2d1890caa2f049c018916f0b9a0fb2a8ac42b091d21e60258e85009a3aa469e887903b600bc0d49513aa22049a43cceb100963a140268ea900a234f42e385cd1d6e45bc36c812710f20f7c040551189fa1a7a8bac07d00f645d2a87c1fb03b5543607f950b826e049a09dc1370276399416b8e92aa13068c0e1527f8d6249faa83c0ed22a13fee13c8ffaa6431a6c34b85af07724c82112c2cb044a0d02a82c13f02394c462ea93110b9d540e2db82030b5d5406251849d168153fe3268266a9fb050c8bd54998d4a5262a7dc0eb08cd53e6028804f032d53de0af94f5a452283aa79c5d7258d53c69158346a3bb10948ee54ef81e24ad29bac38f227a0c6c9ba8870a9db1b248e454eb8a62488aa74c2c5275119463288a12a9cf0c8482d54e58b321b549d454e389c2116c26f54e18eae1de2a6fd3270e1521b62ca886ca9bb19b415b54d3a65e47448f149e98dda4bfc36d46518ca21b0c50a487d9eee3e7c1d48f848ca32854a698651141a21f4505850b13d22864a51930714221b4433382b6a60f195c2ca85e1260d19464f48a19073e1942981d2ff0dbd19464f48a190ca24c0c50a46518ca2194c39186d114214c0e43e8a0b13d22864a6994a326061c8c3688a11063616542f086dd260a21b2981c6ff142e18cca5186230cce149c50885310b2a178498186eca9b7202c42e5303a606219243ec87d13d22864369815f0a5214bc31586230c4e0d1c38d869f0dee535e29f8730a9ab2194402867690fb21f443f815f245152ae1f386d509fd522e20f8478a90f175c33b49e993d2479c5064a0fa37a057c3158348940717ac36d42d385a6169a4f4c6c9142a1954a6a870b10de1cd4a438a1710ee1f3443988050ac21c243978a0f06960ddc1ba89e914060a9418e83b4941f195462e8a0f0bd6478ca45864b13d1522e32a86ff141a522ca6c8a0729ae52aaa6cc5512231535e31794c2a9ab155ca69d12d141153463e088772391451e35a9146a99f0e3c8e454cd8dfe285aa45c6ff141a20dc88f948aa9971b6c98285bca9930b248cd82faa987151c88c46ff8d621bfaa5ed1c90c220cb237fca150dfe1c9450c8a130a86530c38394bd24162812a63c6dd297f200c41d54bd8696195435e94a307164724439887110de1e543d4913f297a175c2f58a0f0b6206b494d8a0306f252fc4f486150c160a9411c529b863a4a6aa5ec871100621cc40294a323c61b744f4831d2979530e32a862f0c96190ca6189e9141e28141528211069e17ac1c5870d106e19e28f1c63723c5531618d86dca987195435e94a30c3e18bc32586430df627a450782a50bd619e441d88371002447c2d391c9035e0e148cc8a02a97f52fc1bc94a6a97f0d2c1c594bb065a18dc16089e9297b0de450146ff94261bfc2a187048dff4c64503834b25ca192c32186ff13d252f450286e90422285450785eb0b2627a431a82b329860a942fc904d297e19e441c8791064610e621c823aa98727a415982a520a153069f191c8a97f19549988a18a97b08ac50a837514060acc18e82a50642408a0e5c203039552ee32a838b282552d61ea91d70ab221cc3f68478a947528ca5a8643141e1a9450a54b5a96a2852a5cc083142552de31a867689eb0f5427a54b58d421a9c50185470e0e0d2c1ba8379142628144f482a529670c6c1c3929710834a3c1d647e78fce2102a58c2a5075952be0a58528a95b195431a94ab894619daa54c2110659528ea518a16a94f08444f454a58bae0a6c33c54a38d462852a50c7252355522e32a86bd23921c2c2ab8a09085646f4a4551498c9a4522980c42516c310bc1e64b2196420dac9554b4b90e621c494688030b4e1b740d6930096430dac5904b258d360bd2590cb61290e18cc37986ef0a721a8c3558b2516412d1ea478872964b52845a3822b164a2d2aa50c6eb07020acc5a394a1164a2a8aa50c6eb0e120a94394902e96c318cc5b0834b0de64de6298920aa4270f2c32285b705e2138a5b0d4870c66527c298853906d61bbc35086a30d562c845a38b4b058a0f2c3229379084a484c234846101de45425a3cb610a822d1a592c6450d6e0f2c2a0937915512c8659285411641527e319935ca93b1a6c1a3549b8382)))) (q (q (ReplayFast.packedGroup 6 0xf43e9874100120f02afcc0ed2ba157de89884aaabeb0b5c08a55f381e60672af8c0ef08ae5092af7d3150bf157b607992b4abd703a40694845840e211204dc09d013618b2af4c0f3098d170e2e1848107d556460779590abcf0b1c01a55e580660712a1ac1a328691e96160956d0f4a0b72939c13924e51f563ea83c0a9670d3ca595201858e0b249004443883e110aaf1c2a5265e57868e8867cabbf0a8433c55dd88160faa5adc4dd09b61ae48bd429780f22d6a147c2970c4a0a3aaedc65904f916ae32185aaabb34664359915aabaf21bc89f936e88b31164047924501215726ae48460abab219494685a8aba703acae8c08f22a1573e35194deab9b02bc04fc21d013d572e109885aa1db4adc66b4eaf9d5e43e423990ecab9319348a884629fb706bc7ed55c7829e1dcc3ae559f87fa0edc238959ea87704aca1d47f1ab1611c43f855c58d261382ae1c43f02e656fe04295beab8317e48a3c645228d1d0e03d8742ab7f035c0534247848e18b2ad5c3b72b5556f62b2855aab7700f41fe9234ab731034040558181125602a37c43f28dd56ce07795b2ab6f102c24183e8ab6b10cc25555b38052564622980b484d30524ac8425f84be187c13455b185a2044aad7c1472ae91f563ea850ea05b159c81655ad88b602d2a13c0eb0169157e06d84750aca0304a13855eab1b1b4cab747f18fe61fc43e7874b2b1a56ae1fb83d6ab53082404055a78c3a124aad2c08501ae0302ad1c105024d568604680e30169567e27983d6ab3b0e6ca9c559ba5be5092accc20322e1565e25587f30fde1f4c93c83c1001e0302acac0ff024d45668ac93f2ab2719b4390559184120ca2ac7c4170b06148aac6c00f014d51660269458859f006c0118080834f069c167558b87ee11c425554318e9650c2ac4c441014d561e02683b70fad56161dc916d07d219a42e8517985da45e2048c091012618b2ac1c5ad079954260fb9508ab0311cc060557f84e202faaa9c0392aa555f612982b2aaf71534abcc6b10e0955de0719150aaeb00fc0758080aae7105c2c084c6aae30fd41db83d707821e1c3ed556f8cda1c8aab6c34d0712213aab5c3a103ad55a635186ee8e1b0e2c108870ca8931b241c7831524ca4722732c3792891121e3368e650e41121624284870c59559e2788120a85b03ec16b810e847b01ec03e942c846f08dc306823ca8671054a1953c3807604bc024840727851fee09981110ff6143aab2c209040216c2141c12b01f205a4a1c4097812e0a0c069484581ea2112ab1c03d07fe48d2ab0c089017d557e130826701da02d2aaec2051059556e04a91deaab319d46b555578bb2317a5e2c5970b322f045e285e117855516aa28dc507fa3762aaac2d927c1554e91a876302215546021803f04cd553e04380a4a81b165c2ce940ca8eb01f4a3a554d8aa20f32aa5c0f1027e0672a94c3a10e452f2ea948bcaaa9304fc075819caa8f357c6b083ab1ab94f962cc859704124f942ff47f58c961fd4a6153ef86424fbc1935545880a10046de5271834249c2aa1d3e323f55506193814909c150c63af9430aa7f008403280b4aa7b0bbc73e4141828254ee1028326aa7302340695537a97e19e2a8cc6752a3154d66b68d710ace35aaa99c76d024154c630b87bd066554be5418df0aa5b01dc03a8328a5cb01f403f83289507165c2cc8a82a2eb161c2be87008feb1fd434a864b22ea4b92a89c121250e143a541d513150654ae2f085eb150154a62ec8bce91eb035c91a4137826e23d273ec5970b3a39f2660ccc1197e17ac6624cc18bb6178466047a5a26a1e92a93c0290169549624183eaaa4702d4014811caa431a64281551f8d2a137a541c5970b322a2c2ed8a82aa3b165c2ce8203038d461e93f9186aa3716ec33a8a8aaa3309c40544881910222140405517833a35d26a8c44f13c310441e647f590f21bf41bc85990b3a192c6ba89e12a2e1fd46d5819d00f604e46a881db060a3642a8bc06d00de0672a89c5970b3251a65428a930bb22a32a17c5651ae14e762cb85991452289c2ec8a24a70310440778453098d49ee89f832ea2eb1bf443c51239aee168c6d24eb19ade341c0b681731aa653f469f49e193c20514036819c9d4f05a416e4e9f81de51a2742c1490102081410082629cdb05747364e7d8402071a736c15923bd37866af8d5905ae34fa6a7cdcf1bc213c46a74e658316124a4f0c7f511c527160a589138c4e14ba486c5970b3201f403d85fc90f3189c29347f580ee03c407591228e8701dc0ce45f590ca21744029135273a19da2e6c0f5098916ae35787068a230e1c94b84d9a51e0ec209dc6550d7a472202dc6b7270100be024802f1cd901663a1850e80af186430f8294805f34f40258e85009a3aa401785cd09b245bc02b89751d61015e09d859f10f2012c74285ab1d2634f40268ea9005e173426c916f0b8e3adc2dc805b00b21b642fa87f50ffe015c2888126827721e40258e850b563a4c69e804d1d5200bc2e684d922de171c75b82fd1cfa243475886d9122604ec16b811d1cc926d60d482ce921b012c7428d3d009a3aa401785cd09b245bc4ba44d9809a3aa40258e85005e171c75b85cd10f234f434b86b50b560bf47498e7d09b23ac4a2184d31d4e243473249a585fa542449dc6470b5d00be0258e85009a3aa469e893b03b6) (ReplayFast.packedGroup 6 0xea47d053978da24e5ab81cc1500b62e32b80c5e10d7e1b72b7fc6450b655bf62f095dea9630da4a5846918b2a1a423d5c7ab05b514ae215852aa53300c40199298adf7126422156f988564862b7bc38904260cc2b7ac38726dd1eae3d585a8ade756840c756f18cba1ceab37d66f23c55bbe32b96e6addb19c4215862ca5370d3494d45a78bd6169a40fc3ab1f351e5ea49867c8b4f18dc2d3881f10021e5c41d82392dd7184433c481d8c6e06bc2f594970b4e1a3440e56e98c6217ac33b56e7893219da406d499101a19dab72c34f269a0a9426c565da22254eaa00c34d28014dee2e8965d0ba9208632c879f100a20849bd91e2acf3194c2f096788d231b2c34856e3839a494c1d6479d84f61e742df56e1823e141ab6fc6310bd654dcb1756dd8f3e201413d867926f707349bd484184260a84420832c89770b1c25d56db8cce1b442e844bb843212eab6cc61d0c56099a288c2a50a215b5e15294b2adab0a941d856d38efa4dbab68c21f03aa06aab67c043007e097ab66c1cd0ba110d621a867cad970d441a789fead93108423356c78d1e185ab62d539032508ee051864104755b0e1c683b0ad8301ec03a82b0a3df5a9c0da91ef24995afe07680b6ad7b081415856bb836a099ab5cc17102e63e5ab5bc21b058a0dcc1a356b586e64cea910c657244159f60e7967cad67178433c56af86360c545e9522ba4565aba671cce30bb633b2b58c5eb19e11176225845d0c595abe9148346ad5b150c73254978c62525ab55c09101695aa63618a9aad4f557c0478266ad4b203433c56a381da02eab50c6190c4611828add15b068d5a6eb4d836706c62afa79ccf391ef15a7e32c8678ad3b0e6cb2c569b945e0d845004f399d8605a479c568b8bae06b42d85683ad165a0c58d569986360c545ea569780aa0f9401a4fdb86c23f6ab4ac1cd24a55a4e34d87232d23188c297568fa31e0a4414c966b83fe59aa405c80b106d5a3610382baad170a9414e8b7ead13178466f409d813a023c233568784ca56849cd568580a2013c0ca568385422acab40c6230a4d59fea8186010b5d59f635f86530bc216fc98286dcacf718dc11d5679a3c659dea5f94c4aceb20c4b39c5b1226616dab38c647049616c42db8415236159bea5f86daacdb0c9c17c566b81ce0aea90cc671243159a61c79622accf08841cd8348accb023c05c56638d4a592c9a4936eacc31cec41b56038a9e580ab2fc5eb0c624a343ca8805293208ec21e8680acbb103c30147b3861609ec3cf87b2964b1a4c592565b8bae19e2b2cc2212331595e1508b46a9e3057ca7856558d52594ca5f964aaca717acaef56518d92447c89a91c90c224942b27d2ab10ba44d488f86a90c724c74198868d0c224722b26c6390d52169ab25c5eb298947b616491eca7fb1af435187c70f8a1cd488f93fd0ddd577e32c95deac9310c401a5647885e149aa62c6c3298945fe212917eac8b010c038804100de0c9c1795643a7de0bd225dc1b5035512e625d84b8ac8318c42f5928d100a526421d8676ac7f17acb1ed407027554c63749530ac7708243014b478caa18c409d85eb168d58e632a8361054a512295fc361053a083c95f5637862a0e34829563586a6084c955925524a158ce1a986ef10ba44d41c586c924a218449935631881e0fa2920c2a1248158be35685eb2c49531ea638678ac5b00ac10c955eac570e64b1293e302750db61b6820f053e4514b14d2bf0f2e21a2993d32723914e8ea4492552745589e2ec92aea9530b041aa94a8ac4b0c5c36186dca8171664a0553418c664d02b0cc6332c311f561ff87d48fe3037c3f8558787ea561a9bac6bd26e90f761fd83dca60f1b2c98352cd80aa4b32a68c6c929a1585e1a69616abc718ccaf155df8c66577a386c34f0e19157e044855eab9f1af4ae7546f81b651baabfc0892afd323606d8c8ca96b1984a5a52138d6e484aa2dc20928b5115620d8454a23b196488e561f8cce587ab11c65529d914562038514abeb04c4afa527380a249caa16c1312859116622b8458ab03036cac0558588125612ab3c12f2acd55560f19554a83f035ca0f560f825e11aa0e8c1e903a151960f69464a88b03bca22560981da583aaecc13d2c11114620c84508b87103c2e155cd86ea5762ac7c1472b1d567621395ccab07038cace5433840650caabbc4152b054f860f193e0a93318c4a4c486d8cba21b29efc1ff27bd4fde06d93f6a7e303849f8537d8c664df2428c6c510a121260958848907f1b1441f481b8dd2206a40cc0411031205e1028816940b19445025539811a55da04bc0e7012d00be023802ea9b3038ca9c42ab8da20aaa9a9c6b726a54c7e32494d8a587102498f51a388164b0a0d1c1a32345467e204919ea31f010c8c756218ce2034414c54d1872a5344435561f8da24c42b0ec34d0542585ab0dc36505424a74a275341a68253b2af3c2c92bcd586699394eca5371a9c94d561787122104ab656158f8221a437853a186f24e82b09c6050c1a5042b08cc2907262df2931c20524c5583e0ff824d0575070e0ff81c2ac1b081c301560b83f60c9ab04c4fb024d581e07780baac0b1ad42da56038c921c1a3d2c34d0f495806024812f0e814b4607380d3012e4b42affc00f018557f623a80c4abf7187424747d381f604cc0b481108a2b04d436c85148013)) (q (ReplayFast.packedGroup 6 0x298a8f9d28b0dd90c368f98547061947ce18697f72f121ac4186c30d07930d4cc02430d863621dc3e68395061a5b2c1d7430d872a0c6c43b87cd307e1a94c1e8871157a0e5416186c3063660e435c830d023e200cbfb805b26a6191c1e485d7008a1b8428497e706a2229c9f78a712f46142c9f3956514fa464429f91f2afcf21dc3e6886f227e0e5443597e707594fbe9a980450c8e070435c88a72f4655949f593eeb07f21c4c1c8803298a175c02d983eb083591c8a98528b07f21c44018395063621dc3e6983d2c962a543a4c3510e9160f6543983b86a20ebabd1c1c126a6191c8a483c525de58b417982c92bce1354bd1821d2d4e14b2c1cc8770f9a0e5418d83af306f0d441a68a2cb06b0ee41e658338d6a24eac18c4a30c6a19f2c17c6550ced60b631a8ae0b057127463350cb8aae432aa45c4972915544e0979512b05319dc2d78444a3e71ad427184df079247caa52c05b294a526ac0bc6b909b6137c1e39816b04f18d4b73582589be138c28f83ccae4318f4b905823879a138ab12c6a72c495266a4c8a03077e142426d4a038d4a280ac10c8032ee5607e24e84a3186d60762518b96b037151cabc58198826138ac0bc11b01015a1e10b9686b02b0efc27153a18c964e82c09c31b20d5604624b980e8ad7142c2b5580f8a6a15bac06c31b0619602e28198098daa467ac02c6c33009601e9aa8112b00b1a8cbf558038ac260063979332afff44fcb7a57fd8bc221b2bfdc14b225d5fe689a87c52fe952ae28b94aaafef0d2c3a4c395063659443a457f586360eba89bc557226d5fce195837aafe30f9c28357ef8daa44ac1f397ed8312141abf5c2c32fd30e54bbe5335842e0a4a127d3350f7d08fe11f824f0c595f9e106829b2935572e33195caae631b6c33b85092e615f962ac8a32afab1b549c797d509fd5a46b48922ca23b17840e7911cafc719c49cc480d8bd62032b0cc6552c315b3633386d12d995f7e30c97deafc318cc37657dfa8c211a420884c4afbb08148c857db87c20ef2becc6550cc23202bebc045007e11a29e5d3cb10c55f5616391ed07ca454abe9c21129a15f460e787bb157a0c2abe7c5e10d8646e440185bf06021b72994c41f0cee4ca423c57cd8f42475a9a0c65526815f2e109873aaf93390414857c7842e526abe2c1cf0b7d5f0e0a5931caf8317842de57bf8d7a20ca964c6b306ea4b22b63c35b042218dcb6357bd8b3217e46f857bb811e509abdcc4250a9214b2a08c3970cc6084ca0857b7ad024d6239dc665083e1ceabdac62504c95ecea6c8192ac93591cb248526a97b447c89a94bcade31654b7857b18cb61702956c35d042218fc95657af84260cca65fc5eb197d58561ac9614af5b1a542cb918f05e95eae62a8c850932333abd0d7a117355ea637e9054af4f149c311922caf4b42ac85986d920bd5e8e315842f0862554401a57a1977212645d3579f81725994049852caf3b0a94386878f04755e6e369869eaf331c343c757978dfa14a2bbac31d0d7a5dd2bcac2e50d3d5e4e398871ea6ff083c14e937eaf23447c3c7578f8a060624b9cd7390a5d5e36021804105f55e2e330841f28255e2692b8706a6c320549b05787a65e217489a9296af0b0e44bbd4b01af0a2c023cdc5950cbe073c3cd57698e5e1c12580cb0106d627d2b8dd71b05e95d76bae8afd053a2d92bb0c36b06a23042a01d7692805419e83586fd20cd2ef6bb08bbd06c629f2bc2c36906ce29f2bc1c15f2ccd5e060e785c0aeff4504b7a577dac2658cabbdc66323915de632a8633264d5dde1b586f0aeeb0d8488957738f7621c4a5e577187222ccabb7c195032202540695615ac2a213a55ccab9177a0d845804ab986ca0da455c53d58cc60e441b593d523915db61c48b6aaed707e4158576986a60d3c580521d8cde48720b1c37f20bd05860b1816123bd5d9e369871ea8a701e4a2951778cde45dabb2d2a516c95d8e40a83aeaec30dac1b28a22ae6b5cd41a44a0f873e283abafc6d3056d4d861b49360aeb719bc9cc83772eb55d7615282a115515d6e92e974aaeb3215cbabc7cd075d4bae9758120aeab4f9c0ce5753874255bab2cc3752cb15d460b88e0cae9f4f9c471574dad2e4c4299dc39f2675585e14e9616903b0c7440e574b873a4bca2e7c6670b9d4e6632587f527315a7e150969eae931b4ca94566f8ca6178435f966eae8f190c2db574185425d02ba2c8530db55d0e18e961caa6f54dca6257418cb219f2b9fc045008616da40ec361103959661ce9658aa5319bca9453958d864e529cfc595273d4d861c69360ae7b0d941b58a2e8d1f175c347573b841e0a7411d47b9812202e2303c3530dca0e1c16186cf0c0e1ee43775739a3da5cde313869eae6b086c1c156c7ad8e0cca8f6c2c723d95cceaf3869e8d1f016c54446138c261a3c1965731892a162ab97c2db075a06b4b96c29b04c55cae1a48345058a0e0ab94c4050e815c9e0b28e188b5f175c1df85aeae4b08841cd8344ae470b14b335721883e185ab8fc05b07015c763328616ae3706b411c571980a601542ea57178c56098ab8ac2a107615ace32996b2ae2706b40d55343839a12ea35bc6b726855c468b68488ae1f0dac1d745bf8ca6178435f85beae1b2e1c02d8beeae171b4c27f54b1a65e2054a5857098c8e16cab83c66f26b1183e3078446ae0b) (q (ReplayFast.packedGroup 6 0x2fc451d861d0cae126429c92d710ca218c94687e5100a200ca4c96fb0cee16bc60a4933926630828cac63307422cdc32c92709267307c32c956e925f24bc1468bf0925f11ec5ff86c70ab2198496f8be10c7a1c2c4378735147614e49ae46b38d7a1c2a23dc47b181614fc23d8c0b0d66305491f846d125e24cc29385292c8e1874315915324c6145c26f84db233e14048ca8137106306e42d881ab106244ca931c6b30d6a3052359c47b181648fc23685170d661a4c27f8503233e048c29f8b5b0a511ace23d8c0b0a7e11ec60585170b3e48fc23684db233e14042a085270a522d840bd84110b1511ee3598c25247e155c9318c210d7a1c2c43a873708f6308c9078be1302228ea996c537147511eec3b86eb0ac248fc931841f092e4cb461286d32e922cdc61097930d464dcc1c2886510c621a418d86c30fda2af440187cd0dbe1424b858503079e047c23d830f04e20eca996d23f24c6155c61086bd265a4dca91fd26317e25c0c6118c1f0d6648fc6128c0b184261d4c3bd2df17c161d6351863309464dcc2998865268220141c283990cfa19dc59b829b0bae17ac068828f00ae305472098638d6a16c2b81ce4917e148fe60f8c230c6648fab45c6c9299d48fe611968b0a8248fab45cc1f0d66309451d966906d64f5a91fcbe10a7228ea359cc1f24c61b4cba48b370d661c7c91f87251842308cab7c63324e30e34b81523f8d66307c8d78c0b25be2f8461186d32ade2fc431a849d2e922cdc51d923f10725d0291fc5330fc61cd4221923f26ee4cfc1df9270a35f1b4c8d78722a633175c2f592c718291aceba48b3724c60e14b458be1183e0a841c28c2130ea4c64b818c230a9e1c943599862a63318c43198c1518461abc3929318b0eb307c6058083241e1cc2b45cb37183e0a8431a9875184649b460584a30cfa3084421831b2d1561d631a8c212e07595415086c30d460c6ca63961b2962175cb818acab0c74c245c696df1829601e18a961aad171f341d95271959630549a98b8ca4c7307c32a8659184a5d2459b507181a210ac8a983e122c13f9e0f192709e73021405f4e3984a257e2715c413008a013c073926285b71a9c3d4880305b65a2cb1240bb86ee489205cc0b901761cac0b191e71729246e29f85290b16245e09f917a817702e496f8ba302c62e54190831b017638fc48b8abf014628ba48bcba317ae18f418d821b2e7a55a482f88690f9a28bc48b8f4d02ca3b7c7c683af2a0a0e141668348922f0cec19c906b071a5e0c59540bb81722f5c96f8321063602ec48b973d20bd245e0508ba30c7a1a8c48d891706360d2c128825d04ae55a451795a120463f9c43188670a723a4c06c81eb10061dec84294c5272a101c71c8edf1c5605e271cc5d71fce135c26a85b120e2168c5e34e2b826603ecc0340bb97ae2afc1b4838320bd02e696f8ba302c62e54190831b145e618c1bb8abf014602e471f93d31f1902e65178ba3157e028c35886fd1c722efc5e882a5017238ac888828d175e126471b85810a5245ec26f40b9817202ecb3296a327a600a403a811d1e7138e637e85351f0e4f4c71c5863b0c661d455f82a517a161d632594c2b0d713dc2455863945e4b7c5d186b10a8e0c6c36187070b5618bc3258bc717a22afc352964b0bd60d9c42994c70c22597abb1d763255538e671f86fd1c7150061b18a9c8efb159c82a460f8c1e19da11bc1ad046d1a3e2eb91c482c70cac18d877d28020c343a4872b02c661ac1c3868f075e1f1c89f87352dea49440a5860d292233ec8ed912b18de12f425190792e9e3f0a347c68f30c5058e1908162b0d70c343a497a319ad1df6c35830d30c21df2c35d86b0efb1df4c39d7fb2de91df618d83870ef961c6325986f8e5e46a2c36c5471cc961ae325834b298561960c28292a8035004c3557e78f7a47144029486a8031534186986528025f9ac35c30d0e9214fcbf357a38d460c6c1c398552f45619629f9864b0d319dcc33c8050f796196c32830d0e925f9a347c30d152e2a743519855109a5314b25868eb0cb0c342a68e6530c25f9a000d51300020162c31c30d152e5b5c500586186a20d3c500585f81f2554ac2ec5d72c4961561a99854b0b7142c9ca58598bae1b82c2bc6a3272a2134c2ad13f0e6a494430686eeaf7b165cbde57ad8d3a5eb2c29c39f29ed5cee1b3973aad970d4cb6556578722595aafec0db2bf955fe06c957e991b0fdc64646b78b2e1adabd8c6c52f6161462c294eea4db1c949364b4b8d4a2d2ac27c0770c055f162ed8ce49d9b5dbc07381949c373f2c76681731c351fde95287f72f895f4616197d1254949b62a192570e02149c349926ca94f084ca5345cf8da2173ac26c20305e54b8e24a84668d671acc9714bc38bc2176c5e1584b8c865cfac24c075097d611e0689160b08b125c22158438c6217ac50194bf307960fe92a92a4b07b195c24e8676b077194c33b58398112506ac02c63318d15f9e1c397e7227e52bc9b757f7a27e5fc6109832ca44318d491056e98cae1274b7457e786365e8e3e383aea7df0d4c98d86f08e930d441a98a9c866b1b54bf8430d861a5fdc19a85430793445430e9118866b0c34bfb87090e5e606a186c3c906360c341ca86c32392184409d82c30e9210ac297814b066a44d43e2983b15291d261e483950d860c348e486610e92) (ReplayFast.packedGroup 6 0x303c161886b15fe18fc1088a7b06be4b7c62985390de6217489a9112a9db175c4364ea78d963a9a435c6110dd621ac5b38cc38e6251ca435ca7b068a303c1af886b1986314c29c983f0de5330e4358a7b068a303c1af8e3529da2d9c9d18bbb307e330aa76c61122ef45dc34c952890d718f443554958d72189c2189732a8ff5cdc297540f8d721b4cb9c47138d8a1c4a9fcc6cd2fa1033e21680cf09254eee2cc85970bfd18461a28c0f0c2218343028cd506a65342308c345181e4fe43085293b0222172308ccd5068a303c1ca861090d74b7c629461199aa0d1460792930c221984641886b0f8221a4a3f86f2a6d71aa4b19529399aa0d1460787b72526217488f94eca5270d14607821115fe52249498bba8f6f1edc9b58689281d4dae8e486830f6d339ec238ce72c414a4e53d8345181e0d7c661525d872a588a889ce350659419e1ea908aa0ab0d14607835114f53d1e31986ee99874aac3798cc30a7245246294ed98baa17441dd96309c6b0d141c38c0e8e070e4c95281cf252609ea304c20303890d1682a91130736057cb3382c506422eec18a8f4704420d141a5869d0d361a5c3818aff1f060ebc3e38735228a334c8338a7b02da05a471a86091db1444e3818aff16ce0a749b5911324ba3354331949506ea4eeaa6ec0910165525666a870315fe415440a8cd2a2272d9c9b5870315fe0a740af905522260e7c1a19025058a5b0491e96371775444e9b5870315fe0a7466a866322264eeea248bbaa227335433186c926d61c0c57f829d041e415435c82c52776334c31f91c9222621cc18987952e354eeec428cd4a6d71c0c57f836714f548ee18a8f80902b198c91d88150f8a1a0ca4a530b8d720bec17b820126bd1e6e107829d0f3546ce1e284e2a0ab0e3c92e8cd49d4f19748d949a78df64dac33c49a3885e0ef2381cea719a60ddc10d8703070a0d0434d8a7b23de2eec4d389a306424c2c1b1838f071a33545b394dd2eb6333464184bd20aa314a381c703261747bc18a8bba8e0729ec7538cd306ee47bc5dd870306420d8c82947038e06330c7538cd306ee31741cf872ea43b14e431e930a9d4f29ec8f78bbb06de1aac37582bf24ba3354364815f06421cac18a838f20d63d341cd921d16ce21c49ea87a91d4d49764d389a330a548761cd93ba8e071c0c1bb8cd3069647bc5dd86ad134e268cc298cd5071e58646664703a43a47bc5dd8321062a4974325872f0d621c0a92eccd30e560d9482f521d8436487462991ef17760c8418a8a7b06c60e7c1a0869b29ba320c25e8ccd20ab126482a521da43a29ec8f78bbb263e334c1b7872b06420c5482f521d94f647bc5dd931f19a60dbc10d89a713460c8418a8da1243a49741cf8340a43b47bc5dd83150c9a48745b38ccd2c370e34b0d54a5900a5292c43c08f00690cfe1b9833eb10b0dd438486b90a8e5da2c41c66307221c4ac40c191012a0652c3fc74914860dac618578d8d72010c02082f8acdb1ae40388043008201bcb36433f8d720b14bc6833ea05740ac37e90448663052c198587d8e624cc28b3c21b06e6459ac2bc35330ad61ee3988082a9971b041ea865d29950cfe19f96b6aec70dacbb14815a65e205491d56e78cae5b9ac3cc40f07d561de32f85bcab53164cad457cb8dd25f2a19fc33f2d695dae81a85a31fc11476349851d0247048c28143e781ce0a1cbb543358cd20f9c19a8187092561d61a9838b264d532e2ed94caaa870e3caa194c4b027195435e886510c621744028803223e19e436e83a90275604688f9202af6314e499f56e78bd65b9ab87c15f22a95c0eb8185810b063f4ab81d1030b0a3efab70c30d17ed593e1868c28ab5318ec8d0556f8a822f8a9f1c6bd2f7e4f8c5015407871e44f29fec353147d4fe61af8a7aa777480c5b3537b872a2cea388c20f06451c3e388870f0c224fe2188c5c106220f3cb7053618716593a2d7c5af25ad03d607a84c0a6bb158439853118bb260ea1f1c3e326214d3636497eaa65b4d84997531986a65bdc92a9568a3df057cb5b41bba86a06ec9bd433f867e47ba953d2a70eb949c640a970ea4c70c6c91fd3fd075d27a635f86330bc227a2705c6330b7e536c37644d9a69a0d3c14e84d899cf0f3c0e697b0984b0e3cc094c23873e1c7a610c6bd280e5efa60fc865100a577a60ac5e10bb2339a605d7bf0946382a5ffc66d09112f862448b8d881a0fb2565c2a1244124c607882ba925b4eeca1d45afa3a25d02286c31d0759130e43487cd06365c3a25cc6b50796118ca8184b888f71064ad443d18b5e5c0c2d784c318160f449368c2487a311ec5ff85af0986302c60f86570ab21b1c8eb8873100a21c44018c2317c2107c3f6849908f20f4423e922101b218d433b81f30fca15343588931125a24ccba08acb0c9639945c68c210bd6449460a850d30521d043aa8f38984716bc60f931f1842308c8f18acb06f22e348cac31d0d4e1b72611cc212632307a5f8c42b308d2cde92d91aa8987130c5f88e490b5d28ee285912492670a9491044c38b5e151cc3b849708f62ffc2a9846d0866158451d8535098524be2aa86c7106516be6118c210d4616bc605847b17fe142c4979395109a1cd4376863d30ed24be2d7932d181516bec3b892f184a307c610919512662cdc33787230d261a8c23d8bff0d8218cc29f828d0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x14ae28b85290a82149c35c97d509b62d848cf84110a0205ec2c5430f861e0c1c35885431856452c5f986612f120d2c4e786bd071e0c6c89091c8861f0c1c6158c0d0aae39245f94307860e0e7c49a89370a562fcc1878c0d0aa6300436987b51852483c51e8be3097a14d424b91150c4610bc9169495171e0c8418a83632f5241d23dac307073e14ac5f9830f181a154c60083a116721ed4998922d07a2188c0e7852f02fe062c7b68e7903ba11d48098fc28f6b0c3c39cc6eb0e610c3e183839f126e24d49368c29061e1c5c4e7831b25be497c29f8be3085e28f4a4a836b0a720c841bf9058861f0c1c1cf926d18521ce4187969118010c3e183839f07422ce499883d1070a14ac5f981cf0d9a3a9c41588270f6a214c1874739860e0e7c1d08b3926620f440e7926d185214ac5f98665147a0dac39c88230e6a20a2187c9d106361a8c9ca84ef061d20a6ab7863d2ad2273a39cc6cd1d4e170460083cf1ea114ae1468307085619b42959405092514ae1838c8326620f3c1cf882918021b3c33683a116720e141e8916d0cbe073c2e0882310561cd439c87b5104a4a545668b8f26a6305c607852b2c8e062c1f6840b2a29303e298933f1c9230a2414c42b0cda0e7c1d08b392fde4a4429786d32296303c1e8818b031214c41e786cd0cbe073ca8a85030b8212542bd85091052303439b8572981f3d4489544e78dfa1cc2183c30709ce1a4639186230a4e151cbc944e7941e0c1c60686d31802154c6078c8317e50c1e5078a3d192a1b4c6008307051a2fca183ca0f0aa630342a08be324da30a429c86e505560f4432e83d508da1b2c272836b139e1a8c894886510c6209c40185c1272a139c348925f0a7e0c1c88b90ba992b1c8c632c62324bd283e0af9693141d309e61589d913ae53da607c7210c4619b4297815f17e52f3e27684f11e692dee23a941e88ff102c8cb84c108fe18b25b3c0552b712c5e33282c3070e1b3c0e78ea7104620ac89f87390f6a4a948dd91b6952718ac30f97d6939f331c188c9cf13a22a4c58b8311184e0f642b0839f07361cbc5bd82b3053a413a4e8c311184e0f645b3839f19f2155c9a549cf8622309c4e889cf29ed2eee325870695270c4461389d1139e2d9ca7a96b724560e145e7837719ee0d2c54983d90a6a4f145dd4b678622057c613424f86b6028c1278e34862331945498cd3062233e41ec8557192a10ac8958c0f029621bc89f838716cd31961888cf9072a0f6466a8c65062215846758c95097a125c397910299d70c4467c913d10de44fc5498cd3085644ac0a58b679c6a2d9a66ad20f19a70c4467c83d919ee158439392df1526319429b835f1776217488f8c0f192a12f42ab92fc981f303c1888cf9085644ac19a8ceb19670e548fd4c0f862233e41ec8cb30aaa4b7c6328c0f19ee14cc549835f072a3352607c31130060f625b3cb172fc6572c5bd48598ac211b42a98497097a43e2188c3d90ac22d9c39897fb06211366297862326b10c468338c95062232cc26c8ceb10b20f642a9905515251366155838507b2419c64a83111966154c607911316f62d9c2b0817f15261cc440d8351226a13647cc87c5162e0de466983ae8623444c5bd9067192a199460783d90ac21b4c161839310361ef43dd87bf104e2af439b831105560624281850930fa2a4c9078c65092e14d42b94f518da65fb2188cceb2712073c1884f4988560cd2607d34b181e0f642b0846d23b612f2607c3d913a2273c6078f51225632542a98cb3281e2f3c19083151e914d2e8958c94981f0f648958c95092e303a889d067192a0f64ba483a119660aac549855319d6216482acc9507b2158496f8c65097a125c29a90ff0a8e415467b485987b221943f68859198d419e1ec856116ce320e7248730981f476c6324b67a8e64cc45bd8ceb27122d9c607956d252e0d4c6414b678726073c32f82c30f7a1eec3e0879f104e2af443491b7104a4abc94a830b162e175c5e783ab2742016c5b38cf6a0ab0d7c5dd4e3586b64d2a670d52d11c5335667c913d0f422eea641cbcf162e4e8467b43d9990629ea031c0630e821e8c3aa95ff07b1334e18a8bce8e07197c3814ccd8cc61eda641c53f0a52591c4e889cf02be454c6418c26998f4b7c6324c83990633e49c2925f0296572c5bd821f05860e54549861d0856109464a866110b64724108886f162e44fc197834b06ae5a9c0da8bce990749b467b925f084a3194294814b24162a4c613836b0a720e1c9b7925517771bcc5dd86f098a719b42494c0f93a2273cc298c2728e64a945bd4bbb8d562f3c3548ce10c7e18f458b914918c92d9e9558ce08f2f18d432c829f0f2e08ea53dce3514f50d161a28c0f072a29ee96f8a7b19992bfe34191c894f72d9c66a865518a629ec1a28c0f06a22eec57f82112f392eee5b3872f10d6334c32591a896cf21ac6698a7b199a41546418b67198e2eec96f8c5320ce61b457f5067ae761e543e59714998f41546418b67199a0d146078ca5862a5872641c66f10d6334c83387bd0f2a54a41d097490d321b449078ccd14f60d146078c5319062bfc10882a50475320e6298cc7194a33344358cd30c96085c9cc96ed222e320c25e83d5093242da833d47310d6334c1a28c0f2a520e84ba486d1194a4dbc663814b0a5244ac29786fd1906445c833486b868a) (ReplayFast.packedGroup 6 0x461aad3ca9b19bf058c52147ababfe3394acc93e50b2e166c34a93ed079a553498f87ab2ade338447182ed00ee515c26f47ab99ca165c2cd83cd263e0d2c3fa83bf0b32337c58a863b2b4e2f3435681af0f55569e2cc8ce50b2e166c1e695a7263d55beab78d66abff4f9439595fb9be233be8e685970b32273cbe28cee9aa3165c2cd8d50abab0514142556f9ab616ec6b94d919b2237c29bed37d040255bc193537daa7a080467285970b361a54a2b95d5064e01f49be55d5840216742cb81c50fea1caaae5c6390d52575499f55b98802101c6df55a799e60dd40b183d0ab3316642ce950e9b2336442dd8dd2a1770584b3349e7a176279a47ec9cd039e23f29a5d34b152d550667a836b1521339667282011cfa0bbc34a954099cb339430d959929861ca46725599ab321bf439455998d2a138c8ddc2ed0641360e2b0872e99cb4f942cb8df11b8e360c2d191bb19c942ee1b588aa97a3339485d8bd0aadf05146ba4f6d84123db2aadc20727754e262cb859927122c32aacc5970b3a465aa7acd13087e36f2a02c5970b320824a02548fa9c60f32a02c4150bfd4f8e6838d5d046235629e5c1f9105d4f16038806d0561369e6c98d770462343a3ecc7d907ad36166c285bb1b4d4f0622983cca77b16642cd84f907d94e2658e85db16294e1628484e0a6fb137c2a583cca6af4a74955534b8b2e166454885d9151147ce8f985a4a61b194c32b8c92a60f038c0404af18c36153488c87f50c4e165c2cd869505da137cc1285090b02119ca9c8af09a87360c6d582d71a854bf60fe882ea5ef1a6434e8695030605fc96552678b2e166403c80770bf9490e32994d2a44f16642cd9878a39b16649134af18c42189c2478599239a37646f68d3b08ea324c5788c9d0d4a59ba913d1bb239b17ac2ec8cf2a377165c2cc968919d1367e33a8d9ea36f165c2ce824b232f07fc0e251139ae655646ae50bb835e2c6a833c69520b3104c26f4105820a556a82ac6210c52490c4175013882e13127b6c41927753d4635892f69d4f3d0c0b68e1e99ab33547684e3581e25af267cc41724cd33560b98e1e991318fcab44c27a0863fcc1188e56934f5cd41a1493d8c3257ea495c29d054a23ba493cfa10dfa3e3a48fd3cb0de923fe31e86a30bc2535496b48b5923e309c4938055009e153435888b51246122c2c087010c32569a45acc27124e247c59b8c27124e247c66a89370cae1ac42a68925127a322403280210a12161439289450ab2475c9f1887310e224ac40288030b56449447f8379116a45444448637054a386c17889a699ab309c28b8926923f4b7c4a08cf9128a247c6138927051a248a48fc937123e0194035846d0932130466a8f512205335624c8c27124e15dc71a8cd521fd38d66138e35124d33e64a08937184e249c2848c0f07a23a9c491893d0d464c1c67c4f5180aa013c756cead08ee43a2753c055009e314a4f4c6a313d138d62ac8cf98a2e249267bd10321ea11cc75a4cd58a722222613cc2719aa2512613ccf71282483c48f8c2719ee250448f856100ca01ac88a85470856248c25f855726ad33de02a805119aa251467b85070daa0f4449e86a325be247c1c791cc99ef1584675c06700d6148a66ac56119a9314e2158c5299cf19b4210849299ab019c035852319a71b4c3da4cc7883e52d2644c6bd0d7e251460783d0984f14d444446b38cc21aca60bc5d907a1303e33386d12e312dfe20684170911274635186330caa1af44e88b7f074a0e9ca634b7f93a21a8c31986550d7a04ecb1e88730756523a4e8c6330d46604cab4483186de3d1a388c63f0e2120560219598866b10344ba84f900620fa2187c39110290c1e183830f066a20c24d0c543241520c64188cfb1237057c8974831a3ce057c895912f199e155c64b48298c8e06dcb1647b580a20154283479b92e225bc01a452b839a5c4a23fd1e50a7e497c28b92270c3a189c23f84df09ba1ad43da4335861e0c1c19a8c27070a0e6c4ec815f13ae48ac914852b196e14a4895853f1932154c668452b86962dfc0af86e5237a482c8ed841d0c4e14c4634863d0de6218c4348abd0f9a14ac34f938f0d7633bc0e7879b252a4f02295c6b922be2f4219ac30f02be0cd429494f929ee44ac2954335861e0c1c8f383348a3b1af44e7433587360cd40af8223105221bc39a8831133e268428e483182be155c896897112de1476914922b06961472414c8290aae480c8958b4e9053480c5b2451d82be14748968c810ab2328c905938f0a624ef228ed2ab0aaa155c28e912b18ed1476895938f0d6a322219ac15f225a14a42978531084a20a428e8051009e01544b883350a02063c2ab8579134120a6896852b92de155c29f899e8a3b48aca7a834b070a47ec43787350de21bcc355863d26fa0dcc5ce4335930e15644b8430f860e30ac1878c290a3a30342aa855718022fcc8a58531147a14ac19a86f30c7a4b7c5f14335885644ac19a83d1126e24d4432885d104e447c8fd9203070a2ce4673821f20e114ae1b58c288a3b14fc49b8935060e30ac1468bf30ab2300428e96470a52454c29384310c4e18ac30e85170d6a136c26f847f2bce5f54418447f8a2e150409b917b1236140403a847e8a3b14a42938937126a145c29587b509b614745ad47b58a2e14a42a08b6100fa10248bd930d09bd)) (q (ReplayFast.packedGroup 6 0x71ca8e90c303920bf412b8d9500fe37141158d8b1a260374025954f0e9a1d04a2c8bd11b76549496547ab902e36943d582d105ae35eca8e8b148f5735946778d1319e6205c6d281311a8e34bc0bf8db70f56272a6a3c17d1ac933ce06b817d1a5d33be08686952be2138a5eac5970b3207840fa8dc5083217f258aca831b89205e6b2881701e605140ce89cd8b0e371a40bcd65102e0514313819d105a149a47ec16902e63554a128d12905b15fc6e34817902e3654acc8d8b11fa1dfc559874b00da019407580e51a2634bc4168085014a05947368d54905b165c2ce822b046250246bd481791fa1dfcacc8d8b15662f543a58039139a34bc40b8d13010a35940a2882d162a56fc05294f504563704aac8e351af609ac0f18285030615e479c8d491b7e33a6b008754962b05940bf8d54905b359407889cd040a5664310862905320ae240bc8170b3a165c9ef8d7b040a56646c588fd0efe1d7c086869d0d2a36bc17d82d92aaa08aca83808f1aaa03ec0b3810f025620b46a449cd91fa1dfcacc8d8b15662c544e68d64962b013c10288fd0e96165c2ce80431cfa07149ef82eb05a208ac6898daf02e250c4aa7812b1aaa04146a449cd840a23f43bf95991b162c549ed8db70302273258acd8b1af6078c0d08145040a08ac93581b0956736f42cb859d01c2036c06f8d951a5e344c55993df162a36bc6bd822b2aa92f561f98bd491fb23f46a4876919d22122578c3f30d321a742cc86951b7e0fe4a908af097ab165c2cc8bd499d32e346e148fd91fa36dc0c18d6497ab4becaa248fd870a23f25c6c4e50b32166c27784f31b7e2e346dd4bc7809607a439e49cb9a5e272c79c943f021d2afe55f8d8b178e35925e8c3f32b720fec5e6d3bd1b752f1e1808db7060a060c6a442f78d3a1a548db82f728192dce06c83a91aca34bc595c1851b6d0d261bf818506912c6e12882b2962b0234a834ab3811a02ca4e5c0a113962acc0bf8d6495e34b346dd4ab381ee355407d80fd1a8235240208051203527361848d48939736dc47ec6990c421c8c1c780b88f5716642ce826b04f2077c6c545a18bb617644e740b981721ca457840cd8cf247447a340b98fea02e41c287ab0d3a165c2cc8b1516361684bc6837507a23074569838d167e23f44e591b70199272e3148599139a2afc4e596211b5236148cf9122939b18843148ab3052923f658a87f5163616841ba831b185d16863fa88fd01720e342d048fd962a1eac34e8b2b11fa27345ca4b2b8b3a1fd42cb81c9162a2cac314869d01720e141a487ab16e6360446a88d302c12dce2cb89b913992cae3d58597183a36045694b1b81720e143d586290d3a165c2ce8341183a2b4c1c68b3f163607246c08b9496371884314869d0d2a5eb417a955905212c561c380b981722bc62cb85990bf257ea55fc5990b3a07e40ed49cd939a014c3108629073649a44e640b981721ca2559d5391b4d273634e90ba91fb5e3448c40cd8c521884960869d0b3216742cd8e4105e20a4c14880cd031a062c9f4467b808216742cd8095020200d231dc33906fd1686559859716e61eac2ce81c91b022caa05cc9cd0b4202e41ba87f511fa188431385970b3217e4677831b1b722e0c6748c2f163a33cc4e7863b252e1b3432982a50f7a36744138805051616f433d8d3b079e11cc24a848d1939279e0b18c9c939b1eac3568cef1b511ab62cb85990bf102e63fa85a10696165cb4c80b9139a2c3435689e70bae2c74bac94c493cf1fd43d593891b512736b4c85970fea1eac2ce81c91aee2f441528d9313961eac8e68da8817302e45ea49cba4ce5a323a4c5990b3a07f40ed45a18f561d246d08dad0b42272c34a87f50f561884314869d07465a6417a97ad2ab26194aa349cb8e921eac6d089cd2d3116863d58da10b420c543d589cd0d3a18a41a38da113961884313861b123249324e6c69d0c520d1c6d089cb2f1a05822d0c5a11a8e060c6b045a1939a1eac6d086290d3a165c30d85990b3a1a541828d8703b639040fe918505ea35e46d98abf178e2f5c5ca85a12f0d27363d583151b41272e028805316351d263a489cb0fea5a6a4e5d73d28022f5a3a4c6950f561a7417a85970b3a1d2403481c50fea279a3a4c69d139623f431489cd068e1d24375987e8e931a7431488fd139627341a385990d2a1eac17a8e410c421d2459f8c310fea5564aa38293030a0a424e6c9cd15e21d26c3087f50e912bc63d5869d2f1a2bc40b08b3e95e31eac34e978d0d2a0bdc08091df012a166417a8e410c4218a414982992ab21fd41cd8c30939b1eac34e978d0d2a0bdc08091df012a166417a8e41035a1884314859706d6286454482930c720a6c54b934b0ca65a94b2649cb8b322bc4aa08599139627343d5869d0b2e167434a8da11b5a0c545e682f505ee39046c383051a8e03fc0c48183031a551c9ef901a95e316643fa8b150f562bc46d0831b19e52bc62cc8367152123f62cc859d04d6077c47e83a31b121eac6d1831b15e1360618a81af1aed23f648985990b3a09ac0ef88fd1b1205fc6ad48fd84d6166447e81cf1396058258dcd47060a361a578ccf3039e2e0a3d5d3e52bf61ca43d5937d2b324f9431086290b2e1fd41908ce52cba33bc6c08d9d2d060a4ca9c8d1b04622c345788b1a99cb186c8d547ab99ca57fc3d584090e5e) (q (ReplayFast.packedGroup 6 0x20bc063826b2796342c13c8d11030634140448d031a3213cca0d4b73905e0f3c34c86210c4e05ec6818507092634642798a56818f20bc05e80451a0a022406387550ec21dac4e28d0300a2406c07b80ff022234024e5c14709bd2716a1d80fd1a02559c2688d14902f165c2cd8d6b082220bc1e68d070866507a04ec3cf095a02f43108627092a123440b809d000a35bc2cb859b14b627142eb84152a9a272c53149c58b3229742cb8a5b1ae6244e2ec8a5e813b001404e88790c4e2714297409d800a12b440b8627079e188405e8495091a244c04e84c90d3213fc0bd8b72813b189c30d8467171a02746f34b8d8b2e166c34a905907992dce2d28a56965737c46cf8ddc962b019c0ce4af18c42189c2cc8ab3891e467a1ecc4ed0ace0f62167c583256901d602285970b3601f403d806700ea051c16783cc895b12b448942cfb02e1a541e384df027e0b3c08e482f8b2e166c20893c0895b20bc2568ab3000a189c4e285269567001431385970c36166c34a8ab320ce0f3426f8467157f160caf64ab3817a001431086270b323544247919f139a1eae3d58dd708e6373a4e6c005099216648cf869909fe05ec2d2859718e631d41ec89cd0bb631e24e6c00509921a642cc919f09fe165c6398d510a62166c4e684152a9a31ec4e5c6a9139527366f68dd90ace378a4e5c63923e5177e6ee8def0ace37921ecc53118e215fc67283d88b4b16946a743d998f60dac1ec45a58b4a13b42778d4a8b4b372c2798d4c87b3165c2cc8c7318ea31ec31c86a90dea219494685a50bb2176c1ec44ad905e011c05e80050d32188431385970b3235c469f803911fa123c6b5919f01b611d46b3918310f214c42648d6d2a6a13fc09984ed18e231cc63a8591138a341c0b88d610dfa31ec31c86a9267e219494685a50bb2177c25649c58b2e166c047845b26ce56b247ec5970b3610446a883cd1ade114c0b98d069107165c2cd8695082a523a417c005105b135443c409d8c4e135405e86210b32123c8cf87ab09a21a642cc919f09fe040402285970c3616742cd8ddf1b9a13b463a896123be02741e6807f082a37a42dd81db1b1d205e31391ac8f5711d423b8dc8800b189c00285268eff50740524011a9c2053a002c01100091d2634c805100aa141233dc143082e148a22cc5970b323302003c2d1026d00163138527000a35040038d65036704fcaf9400b809e19ea003cd65000e36f46e180051a821a6431086270b32166c09f819d00f203944e28d2f091e355423a83eb02f636ec2838d4909e631c2003cdbd1b8600146a08567099a36fa002cd650016116468980eb000e0014313861b105a27346e0846111f9002e0058d95102e36940d984591a2603ac0058d95102e369409885990b3a05fc0c181851aaa35246978dc301f62e34090876d033a1d5c03d81db2afe362a22cc007000a05946aa8d6502fe205c0058d951b4a06ce1d48db6802320b46b2400b902e2afc6d24007902e369408681f103da365417b8d7a800b001c6de88171b4a04c40028d4901f2004468981b3021e1d8c00587830f5506ce40b8da50b2e167416882d705aa35ec6d78257039100460028d4901f2001c6de88171b4a04c42cb80df0016043c16882d71af60bf41828d8a8017012440b8da5026200e43b192352a8a0c143a48d8a800b001c6de88171b4a04c401c8051036611643b1882f000a34bc023873d0efe002c6bd82d7285a043c6aa80f7002206c44418d1304622afc6ca48838b3a166c01f98868017001c6de882f007206cc40b8da50262001469780470e7a1d2c22c876300a2043431086290b2e16742cd804305ee365444182d1021e03dc00580fb006a35540478d13014a08ac304918f1b8a362c149867504e2284a441c817021a0bdc6ca80471b4a04c401c85970b3a0bf4a8e81c91b1637141159518800b001c6de882f08b21d8c0d98051102e369409880390b2e16744418d95000a35ec02181051aaa03ec08782d105aa0bf4a8e81c91b5e362c6e2822b04ae2f1c689874b1629001622c8763110636540038dbd105e06cc02888171b4a04c401c82d7285a043c6aa80050022041439e803f0efe344c11881b09107205c6d2810d05ee35eca1681871aa920be06d8d2f0302359222cc0071b7a1e0c22c87ab81c2036c5598d951a5e362c2eec1f9050f0a1c41744598072001c6de81b3102e369409892350096362c40b8da50b2e116417e8d7b05ae220a22cc10d0d3a166434a8e4105f106ce1f9840307ee2f346df4007902e3694098810d00721a7434a8bd50f56355407d800705a20be408782f70ec636540d98d2f008e036491a8d651b8e03cc2c3819d028e04e457841b3902e043434e8695000e0be417b8d951b4a0ea45958d64800f359440b8da5157e2f446bd87ab1aaa03ec40b8da50262272c08787630e9e36540038d1304622c52003c0f30c42001cb03845922a1001e6ca8bd11af61eac6aa80fb102e369409889cb021e1d8c3c1875f17aa166411581b327c251946c58007144e17743a48dc48bbb205c6d28131007217745b9873c97a31eac6aa80fb102e369409889cb021e1d8c3a7810d0b2e167417b81c91b2a08ac58a8d1304ae0eac6d74b15810e037405249cb8f56355440b8da517aa04c408680390d321a742cb85990b3a166c34a82d705aa35ec6d7804305ee) (ReplayFast.packedGroup 6 0x35b46b58d7309aa35bc2b481051abe1b642c58a7a820b02e4027859b0b3a01146b5810501be341c046803501fe35142688d6d09aa35bc2b485dd01ce1a642cc8205232210246b3956f0a0a13c42c58ca0820b02ac2ee8d5b01ce02e4005804f008a16742cd81051a0e023401a80ff1a8a0c140a08d5e820b356c02584d11ada35cc6b584051ab207bc01d8115246a1ffc0828d5f09aa14542b48d6e820b35cc2028d5903de356c025803b022a1cfc3c480a1034218a410291910812359cab781d1020a09ac9fa94ff056104562688d6d026a357c1029191081255bc1e381059aa6166426a8d6f087e05b452640b99ae635ac2028d3f0172341c06f8115020a04c40998d5f1c5635b2082c0ab1ab217746ad804b1ae607bc01d80450e7a1d7c08294291aa504162ee8d5b009e04141328d44822b02e46b980ab0c52165c30d859922264f8c1318b070b422c3a05ccd3f1ad6013c02285970b3a166c071808d006a03dc08a8131025604cc6af8d451ada041420984c91c56354c1e68d6f1aba444c17b942f01710456027859b0b3a0114046803501ee038c69f8d6b1ae602ac6ac81ef0d2a04540708d5d0bba356c0d081c904d60a2c14381051aa60bdc2ef810f0eba1d8c3a2878303a206c46b3822b08124ef4a7193cc8bbf0b44aae8de085ef05a4ad68d6e850f358c2ee8d5b061235120e4c5dd1ab6013c2cd859d008a023401a869d29b207246a2810b04cb062c1848d62839318843138599024a5c4208ad5a11ae602ac6ac81ef007635ac20281150e821fcc39e875f009e166c2ce8045011a00d407b8d3f0b2e1664219845b1ade547caa981131bc254e471587f50392444c6718537095d04562cb859b0d2a01340248d671a8a10249de948e815735cc02780450c4e165c30d85990b3a166c0558d6b080a04546af81f504ca35bc1438d3f05ee2e340988d5d2226119c070808d006a03dc2ef9553137e16844d845df82ea54e412b8d6087b3357c6b986d903910a1e1328d6f022a357c6b980ab1ad6189c2cb861b0b3a13446b686d903924f7c8db8d0708ce35840bb843f14a109966b981151abe02ac2648d6d0db2072426a82f68393444c4e741159ae602ac6b585970b3a080473e953d038a0b441758d3f022a35b4099951f0392116cad041c98072358411584050c52186c683826501be05c4a188bc7050e356a08ac04f008a189c2cb861b0b36104c2648149079a4c1c23340ab809e01142cb859b0822354407483cd0156080473e80810292605a055c599101a359c1fd882f1a0e00dc2cb859d1abe02ac11595590392463c6ae82d11ab603741198d6105e234fc47e8131022a1d7c5e340ab9abe07d42cc880d1ace0fec02685970b3610441e68433105e341c05584d11a7e0bdc47e81311aba02b606e914c8157165c2cd8411079a354434a84df0016476a03ac09d00ea35d2006c4d11a7e165c2cd83cd0866341c02283d90ec61d3c3c180ad015603740068d5d28ca38ac6af43d99a7e013c314861b0b3250ecafa8d451abe4ef409e8e8522fa55bc4fc4129905e1044aad80c31a0e357406e85970b360f3421984d11eda34fc6af88fd026202b43a68761022a0b44a8e8de08187165c2ce822b0c124f8a05cc4331ad635cc202859901c212bc3f98761022250ec09481311a8a02046af93bd03f655bc5454075800a2dcc03a86ad0bbe030a03ac00501722dcc03a85df0c42001434c86270b2e166c2a583cd081213fc2448dd31bba37946f7847107b101d62ef858900ea165c2cd80c3082a0f34559819c97972acc1e64b73800a02e42ef86951aa2137c4178d3d001637ac68e816d1aad2ace313861b01e653ea256c59d0b3612b22efc1470bbe03cc2c1819c901b120c8cf45df899213445c680450c4e186c233859d0b3634f4256c04f011a00d434e818102fa042a22cc59917962f12061cdf10bbe116453d40b98d5a54ba04ec005095a027405c80c28f5718c440640b9800a02e42cc846d233e1eaa541c6990d3a1a5403280eb2595244e22d94750799205e1868a1a891b222418688a28173001405c8d510d2a137c07985830d2a4ad426f40b9800a20bc05e80450172014407f817b203502e600284d10b3211b48cf86990a0a165c24a86210c361a542d281b30b0e45d438d80b90cc212323accd91130512365348a7114da29bc31c880c81871664236919f1ace11dc6b8409d895a027406140c78c42189c24740c3800a030c2cb859b08220f342cc8433105e507c2fc8a831a35030e05e80050c42189c2cc8ab30c4e188405e848d000a030c0638005082a4eea063c0bd0c4218a410381fd1b2e363414982711411030e05e86210c4e2bc42468dd10b2e1664063409d895a02f400286210c4e165c2cc83cf013a205c35680c3091a3764063ca5d1226296a061c5970b3610441e68433283e20bc02380bd1a360fec0638d0d01b207cc061817b105e340c3ac8d01138b04acc2f4759905e340c1e786210c4e134468a952109e2124c52b40c381b2104441780451a0a030c68193f30eaa1d843b589c48187341404481f301b20fec0798047017a01449398139203603dc07f8d012aa604c4687917d0402342c68482710342030c0e887890eb1031e4178411017a01145b98d050112031c02f80c10eaa1d843b589c51a06014480d883d01fe343c0988d00818f)))) (q (q (ReplayFast.packedGroup 6 0x253417b86b50b6e1c9c4d5860f0c3a191c4cf84c70d4614c4462865523a60a6c61384992432259245bc4ad0d7a23f4416870900da00fc021804500e6244c17b86b50b6e1c9c307862f0c8e131c298891912b622dc4a886a3271619548e9886310ba0a6c401911f184e1b6c2b397be92331b9c01f8043008a24644a189d3045f19542518e571fe643746ed8677086e08bcb3049438d7a010402286a326e6218c40193850db5246646888cb26e6195425194d4922723f441684ad129e1c24036807100e6180c4d784c7094644143c1872691fb20b4256870900da010c02280730bae58144a78999135e131c25189b300de01c43978327063641e247ac31b075921e62ab86b2905f17ac4cf42238bae17ac2ed8985274e088a416c07300da00fc02285450f03118c8a584c4895b1e0425692df12b9183e020804509c512b63c089d700e201cc30782f70c06277c44184ad05a2277c0378041007e010c0228071064a0c5c8378fe51dba38f484482d90882417437e9082895b1e0425689188c1f1e044eb863513be220c020804513ca1a8c43c89190d7220b441784e32fc24d4c29f886511a626b445487e5100a128c051860e910701bc0368043008a01c403985d70bd658144dd48798f02275c4ef89e50d46010c022882d2fc2218c401882f30ba5812417c9df13ca1a8c4eb882d2fc221944028635086601b403880731372180c2f596e712fa0a344d684c70e4e128c882482d8866275c4ef806d008200fc022807100e614c429984e3135a1ad414689b90c0625f426085eb0932436c2208e548f031e04020804528e654a434986090aee13823ffc50b0d821b7a3c4c3812c891e0e02080450d62151c271478180de01ccba4852300820114ae295288eff18bc31c86332e7e26ba3a2c6330de51cfe18d831512211cf602080450d5b1ae4271462986a660da304c041008a17fe34984e28bbf3b2cb938f3e8a230d3c28845dd8da6140a2cec92905ee24fa28ac6390c7e231a282c915062e276a257c08501ae1dfc79c44ad93be59b40b182c51285116697f86e287b30fac28343c7937615644b443498082011428b84dc85ef1abcc2542d3842e192caa842b180a6013c315862305310a562049834850f055c166966684cb00dc02388f484c346949cd81d68487134c34f41d184864ce20e4d2df146106c69d383d083435a0438d41418bd6195431c86bd106621ccae78c21251a0b4a094c5eb13a1045e51f81170d6a28e208bca3d0d72286c2f586310d6229041b2956910c6200cb124115822a436423990d2822b11dc23a90d0820b15e40ce40b984a20e0a056c4ef018502ae1db83d6813b0fec91a4075880612ac937850e801710fcadf4005800a21e2003c30d14690016003800b00ea001434c857f0c42165c2cd94752a9a1cac0c28722801b16645e284590b4217ac5e4400b800a027403a8007001602ac006857f0b2e166c489809d000a01d4003800d1aa234cc4168d1f0c42189c2cc8cff02ca348c69c848f139a467c2388d30815700342bf8d51099220b402285970b361a54a3a8af1079a34c4a7180ab1a5a02b409c81451a420c0c69540ad9a6634ec2cc819d00ee019407890551a52546c693400d905a0034056819d0d2a161426f40ad8d2a272a006c5970b3601e45e5400b800e01d404e80050b2e166c20a83cd0016003405684d5156602e409f8d35033a15842c3818302fe34cc5788d211a46100c2d280c381fa544a05cc4152ab634a4a028d2b075234b2056c005013a01d4003800b001a1054aad94051a56011431086290d2a220c26f80ab1a5a0a5497e83011a4d02ae2bf818302fe4bdc5418b14801b1054a0285970b321344264858528da347c69b85ff09ca07f4006818302fe34841418d22801b349c69583011a59002e00284150b2e166c1e68007008a189c30d800d001602ac26484ad08cd02ae0028007001a002c20a85970b360f3434a854509bd002e072804f082a556c2cb859b079a011431386290d3a186c2ce813f0016135491b84672a72080c04687f504c200d408c8348801b001c07280750b0e24340ce4007813a001434a8d25000e1054006955b280a02ac6a8812909bd02ae002809d1a4a003400384152776357c6ae81f11ad6038469f81310072166c2cb8415079a013c02286270c3616740fe82031ab635646f0804b015635b42648467011a00d407b81130ec648d48c18305277a3512055c04b1aba038469f80390a12100c44180c31fcd00362cb859b000e10541e6804f008a189c30d859d09aa003423380e3011a00d407f81171a8a48dc10481fd1abe0c146ad400d8b36165c00384d51ade002c6a984d11ada10541e684330b3220bc40691572ab6341c2fe8d671abe3574061816d03c201341fc81350159001e0278007082203a400680ab2fba20bc6838d511ade002c6a9816d09a235b42cc880d001a1774ab78d731abe1b6454640ab8156001c0068d731aa21a7434a8d3f09be23f47158de105f24e72006c41101d220bc6a880ab1ab21a549f180b91a7e137c47e800c81733544313800b0a59001e6b980ab1ab207bc01d804f008a16642ce8d6b080a02e42688d6d020a357488983d901c204543c096011a8a03fc8ef808d27c6543c6ad800727c1045607087f309aa35bc2688d6d0ad212bc219843f2b42341a082c0b909a2) (q (ReplayFast.packedGroup 6 0x48e21cbc6bd069612fc3318129072e084ca089415057a0b0448a978d06260eba28ac01b00da01c41bc82b92d9d12fe00d81290f0623e221bc043008a5bfa136c64d0c6600fc021804504be5b6414d846908ca14c424a95e12fc108beb8b84648447006c036803f008601c4326821b0572098a0a0c397105d04a600d81410252217488f822324062372111c545044504a60a082230a6204a4bf0933f0d46010c4ab9147136505061118531028204a431986eb0e1201b401f8043008a01cc21984c7045e128c3938ff31cae09b4432937325b206bc3798645136608d49a988ce84db01b40398141025210cc263803f045e128c37587090e4e395c02290dd086e010c7f98ddb0caa088c29884bf0c661b9c00d88050c2e19dc33e85d70b4658144d988eb04da04ea25fc4a30c66006c021804510e621bc40287350cee19f40d786f30bae0a6c1a596052d9e23ac14f88c6845f050438486110282006c47482230a6204a435192932fc1088e0a081290dd61c24037806d00e201cc1118433098e1c9c30786b50c06242425f822f10d512fe29984a32201088e0a08223129a010402284dd0a1204a430789570d6a1af44a798432296251a117c5eb1335088e03680730282011401f8780828320b435a814102520104022853f051a13741a48509097e2174111911f045d12fe03880730d6a180c35c86a1008200fc0218f472fc212fc418817702ea182448544bfa5be222a0a0c12900de01b40388073097e20b435086b90d6a5f84298853906920a34440888d111e225c4508559028112fe42e911f0082011441686b50a7e0a3426e83490a12088c117c98923ae25ca111c85d223e218c40181290e1201bc036807100e61af4bdf8a03045d04a6111890f0d5612fc094899f25b2217488f801b240623ba094c01b11de14544c2812906921ad429889af25264cfa28ac01b11de12fc37386c7105a0a3435a896f135e145420f91d7119656a443942238d7220b44e786a30d7a1ae400d88ef0cc612fc3848043008a267c96c894310ba175c88f96050e1621e44d78555044625ba25fc77f097e010c4a8890f1196451c32689af0c72229428e8832914b006c1cc88ee90671aac00d88ef0cc64e8c99389350696086caa8482f842633323bfc4bf003601b4038895111960ae40219147135e1aa435c877f003623bc01f825f22ce0d2c9588934897f006c0208043105e1ae44778951228e26bc35492ad126a4574162834b2f1a0a741c884be8f6f0d743db482f8036010c4778951121e083c8a38365228a0a74b1489ae8c8b1a8c35589108c1338146ff459f90661e84bf04505824e065225fc31326ad12b61c782a524ca59a21e3c043008a19142db43458d920d4cbf543258caa19e2188c65523c50b4e02489c4845f0f1c4c041af8d524b6200dc01b068a08bc45b86b50f0626dc0d786b905a62294051806f007e010c03883250a0a3882117c4bf095a0c441a286b90d420b4c00d864104561af41178041008a4f64377886310ba200c88f828d0a7e13741a48509224a24148eb8902897f0d1434b9782868b20b411741298082011428b84e0803708bc417878306220b4c11784ad0e12006c00c801d003e01c403983450e52180c25f828d12d21e6c0948978897f1af4219806d00e611b426089090a7e0d2425f8515130217ac4c244bf897e26da28ad1d710de1cd443988050ab220b435086610c7a537c96b834b0a725b3c14d922111390d1635e88d10a2a1a8c146853f105a22ec1a486b90cc222fc458855906ca537a188c22f0a7e0104022831113661ad427143118b3e08bc1a489890c120b4c256801f00e201cc1888603051a25cc1f4841f093252d499289c285a70b4c96f895685a708bc25682d3068a253c417c6b5105b14fc30743458e1201bc0368041007e010c022807100e6451c2a584dd08c60d2424a84b313020f1cb8142d3845e4b7c25686bd05a6142428b83451096280c4a84345929212b488f91d7051a251a169c041008a14fc26e422f905a0b4c4a68345045e12b4186891d11fa24043c1895b105e14dc445482f8c721a943768863100658bc4a842d38f060b4c416806d00e6131cb7c44bf8bd6274a169c22f068a244c2f5882f105a01b403984bf118a25944d582d2918b0d1441784ad0d72183c29888c526e6217488f887911fa0c3449048c5808201144bc8557270a23124b2c4ad00de010c0388965135623444bc81af092e0c942828fe2935717ac256937310ba447c43c896e92cb240c48a891990f21e849b94913845e167c41684ad0e1201b403880730c06131c3978909807e011472e90e3087a441247ec2c52cd9224e7a4912a905f08bc1a286a5095a1af402080450f0626ac449914b0a624b5c4318803105e1b6c28484e10d725894484482f845e20bc1a248938f0626ac4b288fd10de1cd444948fd895a198435e94ce91275ec444948c5a26e453c35948b78d721ac448a42d3842e0d14037806d007e010c4e986b105a6192c307837904c6067437e923d121e0c747c64345895a1c24416822f068a1e0c4ab859f00da010c022807100e60c4430184c70e4e128c92c9104845f23f441684ad0e121b9c036803f0086011403988b7068a26cc4ab82f70d6a16dc393862f0c8e0c44263822f119d22de47e882d095a1c24036803f0086011403988b71332) (ReplayFast.packedGroup 6 0x253a037c01900da254402085eb12ad01b602085d7086e01cc03688cb118e17ac467406d8082175c21b801b00da23bc47585eb11e501b602085d7086e185c03686590d56191401f80452bc60db424a896908c612742a5899880db01cc02085d7086e006c03680710572185c3c18043135e24ac1c18fda8083006430b8043008201bc4a8807311961e4c8a389ae80df010400c86170f06010c037895b00e623443c99147136d01ce00d806d00e20ae43c182230c2101be60f944e8083006c00c86450c2e1e0c47c88ef11c22374355865729a622b4111837f04d9007e867827920310066322801b003223844b786590f0625e431e861700860114a2782a110ca201433c85d712e6594cb0289688033006c19488ef093201b403986450866130430b806f0082010c022807100323fb477282d7063e41b200cc1290032006c19488ef0932195c3c188f90c7a01b403986450866130430b801d00e2007c43288050cee175c28e401f8c7a1aac37786ed08820d2200cc01b065223bc24c86570f0623e431e86170d5601b403986450866130400c80d3008200fc00e801f0086011403881d907d623b408a873f045e11dc7298ee91fe2404422082d8845f006c19488ef0932195c3c188f90c7a185c355806d00e6191421984c10032034c02080431cf6398c1178e8305b30b6437a85bb29a91cfe3c1801b11f200fc728844111fe23ca194c73f06520e143bf806d00e6191421984c10252006400d80d3007e007c02282ab07d6045421e8dfb08e237da3bfc3850252191400d801d003e01c4039847508e609e415581d907d6403a194c3290e7e1e0c4e9863d0252185c01f8045274624d43bf8475073e391c21e90b48eff0064036801b0c8a034c3bf839f02511dfe01f80451d3610f46fa473f8652185c03680730c8a10cc26080190036034c037804100e21cfc3bf8e6305ae0c7c747477f86521e0c4e9863d0c2e1aac372806d00e6191421984c10efe09cc13b882d0e762174a4486ed26f224d2416c01b00da01c415c8d988eff1e0c4e9863d00da01cc3228433098204a430b806f274624d41cf889d218a14e48608f9f0afe067239fc78313a618f430b86ab0dca199403680730c8a10cc26081290032006c069803f008601146be8fed1cf6389422092d710ca2174b9097cb04ee24d41cf8fea865301b403986450866130409480190036034c00e804300e212641948d7d1afe39ec39f8feb2ad63f5c15c82711fb91cfe31a827304ee488439d883686530ca400d806d008201c415c82a11da90ca630b801b00da01c416b832905720a8480f432980de01c41944349808200fc0218e0305b23892117c03f008a3a8c2208df88253191430b87830252006c036807311f627944eb897d0d5618cc1a489ad098a1274117895d0a6616ba117c78302522794319801b11f6196401f8043008a118c29897e110ca201433e829b053e234c326822e869304a44eb86170e7e218c401878302522794355853f02520104022834909ba277c4c8850911061b0436d473f8252275c3c189e50c2e1aac41888a88c8b191409489d70f06279400d88fb0c2e513c43288052bbe18ccba0873f051a26b239fc5d70252275c3c1801b11f60a8403680710572010c022856109461cb44ae976b086e26e2322c01b0c8a1dfc47946458c8a0a8439f4781873e283a3bfc6170d4e1cfc32287830036007403882a1063a23e4a27886310065c0447681d730ba5b6a39fc6450536185c3c1801b13a6273c39f892b06ca0c74465877f126a088c4a8889d24e244a23bfc6170f06274c355801b11de00fc02193a32c2a18bc31e853104c62a4c4a8473f80360e3447746458c2e1e0c00d806f00da01c415c864511f2274c18f8315071a40741cf961d127d1c0e16b8f5a8c8b185c00d806d00e20ae43c1806f065219144e7831d20460a3439846458c2e513c43487cd06ca1cfc1da46178f06006c0218045122a235c48786330cb20a841c689110c8a1cfc36196552962531c48588b10bae5c22308c37f2d9d18261c2871c8bb704a400d88fb0bae176cb6d88ec8b470e1c9fc459d803624ac15088ac8a3b075cb6d45158e02192c1bd44bf84261c0a1cbc01b0426084445643578dfa3e1a08ac1151d463a942388ea085ef0d3cbe94129872e12fc30486bd0c2e21dc3e6839102520bdc1ab85152c8a147446542f78252182400d806d00e20ae41cb84bf008647a446597750c22243a094c609003601b403882b9072e0bdc25f81290086595c2d1859d23d2231cbba86111215168e25f86092cae0e4435e861710ee1f341cb82f72e86242c28a96450b46231a30bd785097d182625f9203072e0bdc4d9801b00da01c415c84bf008621cc3ca8609127247a446792bf122218461ba96448c13273c25f839710ee1f34437913f072255b448885152c8a233c2d1c34b2da90d5e35e84bf126a243c2d1835711390e5e09489d3097e0a841cb45b382ca3d121cbc6090252276c2d9839711a21af409489d3097e198cb2b97752f0a26dc48a88730d72201430743978252276c03780712d9e0e5c49f8373122a0ca418e90228b6704a44e984bf0b6626dc1cc8b468b6701b400d8071056a04a44e984bf0086011432393530b6e16cc48a86a10bae58aa307c043008a5cfc2da862f2cb5182638487288b470b04a08451d8696))) (q (ReplayFast.packedGroup 6 0x18f43c08ac906a614c458486f310d21f3418d8387075d26fe92d8e4915ce151c4df8b0d29422c1c57d92df093a154c56d84bd21fe14d44fb49bfa9860d2c7248ae70a8e1ac4464855923ae21cc41389bf15f6479c8f285412c8e2c24583807112062b240a5982506f65ff48b182f1160a5b4455549bf9c922b9c8eb88750e6e151c4df89c3159126feb8789bf13ee14d456d49c3861a2c224dfd70f21962b6a4ddc9bf10de1cd44dd86f2937f1554a0349bb8d8e181431e86f115b6476456449b98c3a14b24dbc6b906ea5da24d9c2c1069a0cb24d8c42f121126be2b7885f0de526b629c89f69357467cb85499f8d3e136c1df80049337575c92e4999a24a4d249dc44e98d8246e4401939f0b7a13a436d4343859a055c1a149918cbe5e023cbc20f0f2d10d632a8211054a0e2c1a7870d1286504c41b843493130e3c3648353058626163c1961310ba52024c0c07d26b525f6101820905f125e631a84a3307525d632091c692e728ec67e496fb032137a4b4c38b239245049dc49658cb619549c3495d871e4484a03495b8c3a188c2268091284d255e07e814e92a30a9414e8b48929f043426f494d873e4da24a4c3512549251e4fe8a2b295228fa389c65b0e25250e1088655054a5e64b3d493f84260d4c32c82a10c665b743de88652fe224e63448f46926b18cc150920d0de524ae31993d7125d24a607784c09243104426046f186a60e2c8e4886f227e1cd43788689228516be24c85ae90830e24420491da9da016a48ac19903360202489c86d23c2475a488c6432985243e323821b06e65adc0e091492d4d16a631c92ab251600ec01e86a90b510fae0ee81df00fe00cc1f54019803233e2485c019281d242600c9494920b00645b349038032610225cc0190971240600c907091fb0064ba648fb80325f5247cc019245523ce00c915291df0064b2448ed80325e3a475c01930a523a600c969691c30064a7b48dd803247b246cc01924e5235e00c920091a70064af3484580322112468c0191cd9233e00c922891970064a05483d803220f2463c01923e1231600c91ea917f00648b84035803200d2040c019010122ee814902708e63a1a1ccc39926f522dec0a800491670a5cab948b188ea159425591312b49216621988588b5f18f42d7403f880600fa388c6e50e2122b631896e691531a94a6548a58d866032419c6311065045624c8114914318e49b5489d8c463b6244bc6a31c151e4e3528792801304ac00440ab87ea02aa020c6b90081223e1b48c88803b103400e488d81ae3ce217ac6b905e90bee35c82fa91171ae45a548878dd25b1a441c3872cc521ae31197de8b4f1a942d348338ca64902418c6e52e412076353881c905f1a94a4b482dae0a3de23f5c6bd2c791e4e35e963e8f131a94b254783871e59423bfc03d2b0d1cfe35c94c887bb07a41ee410f8c6a5bea00dc0190836081c93b400981f2043a001c43d00121d340538003001e006a39ec24d2bf11bd609580f909e60e5ca99403f8ace00fa1e3c36b078d1a1694992d68c8b1b1cbf4416180320584922462f8e5e4c2230bce191f7a10f47d646118a724b5a307c3750b55176e2788eae8b3b3ca42398f2c8a3b01540278fbf1cea11cc7da447b8ad23efa23cc38107060cec17cc6b905f110e600c847a886f38fc72e86d91cb10f1e1b2836913d50e5e3ab87dd0182003c1eb436d825e158c02c4349ac0e02d412a809086530b14a72431f80f201dc30043178d82195c1ea85e10b7a1fac23c42d987fa101486a426d807200dc6fe422f8d82142c50142238cae20143f68499265104a64018abd0d860c5cb12830b0bae5b3208ac41f0cae11e2039c07319ae14d454e40738a6614e453f407180321a5cc208527058e0b2c30e837b0e0d01be7d383a91f1901b635c82c905f5011609781208087128c24c8bec80830dd48ae403f826613bc28792871091007627c897500620fb200dc03d087a0ff43eb4019803601bc00e88eb003223ca00ec06f003623cc01f86a9003601bc038801d03ae01b446c85db30aa2134a624019807e0454036801b00de23641a980190086011425393530c5e01041cb80732ad10456036801b00de0e1c46c406f871a04540368045003201bc4599353125200fc443893906365d8a08ac03f00320d4c1c481150d4659b415e97f10f8221a437885310e79045608a804500324d4c4d99635007d045603680190f061e22037c38d00de0a7401f836900da04544949357063624e208ac06f041e0a7401f83690c7e01ccab492ab136501ce00c885d10d244d43e6832d075a0af4189978c80df01cc1c4806e80e7010c02280190d7216d42eb83c7041e0a7401f83690c7e01b43728935123a196430794d310721a1439a87910e2210e4379406f807e01bcbc3803f0d46273a037c043008a006435c85b50bae0a7401f83690cb2183ca6988390d125fda036c8fd0031010600d892b0b3a232a01fc01911fa1e0c49f8041007e010c036834b069e097c468406d8f06276c3c1893f00da006c47c821324a244d43e2839311e901b63c1801b11f20a844e940418082006c9e2404185361e0c00d88f9003259141a58373127e0e2410983b10f8e44fc92840198f06006c00e80710252006402085d700da274c4ad8437136e176428e89c680db01042eb801900860114036806f2c0a) (q (ReplayFast.packedGroup 6 0x19d46664d0781c2341a0f5c1f303d607c44d28fe48e9b393433a8e4a801f00f43a0874d0882562400787d68007383c7b98ef72302000c7bb4cef9d863dcc77b8cef1ef907b64d281ec999b33341fb8fb69a4f125406f8d26934b07844d281e683db07b40fa8fde9a933b0c33a8ece9a8f125466686751a4d35167b786751f1535061dd83e885630ab41d082b1010134fe8c082d31dfd34ce026804b1e1134960f681f51ebd307e02981f901011d3e24a9181080a0fdcac28fb684db1d3c765826d1cbe3ae46fe8ec51a4a3b3a3a7c0db1cbd002e24a8d2d183e50ec3b1874f1a7e34cc7c38e11001639c269fcfcd1cee002c70e4c1f892a34b460f8e669a7b3b0c7b18f7d03d2349a254c4a9197e3df268fcd1f197f32fc53d45ef826204ac77c4003825a000a2f2c1492c1502962f985ef0bca336a004cec91c2e00240528efe941f013c5074d3b81aa34b402780809a73014c0404d379a6e44141fd90e89a6f10141fb90f69a6b035c06f8e889a6710140fa82d29a6307fc10282f29a5f383c06f8f769a5b34b406f80db1be534b670b80d71ce534ae3948d298e2e0642693cf771efa3bdc20282d2983f011c01c8e091e0a3c0477c95c30262307a692c00b080a012409681f52501002601c8e711ce6399c73b8131009200240fa840526a9348e1d081949a434fdc9f88e88997f178465f4d1f97aa17acc0f4d1d831e34040c9468183fe081417c467f8836148a302c6810c0a19fa066c6330d46033268dc2c70592234c47483bc9a334aac35493fa9a2b0a845574d138c3259fa688c2a505422a92687c6b912fa45ac3004d0d95be12645764d0b9db638dc74780a51e2134267ce83ab1f192d1634d84152e32234c1dc83c526261752501d50114062d12683c0d91ce534163008c0f0101102602a84090101340ebcd86210e453406093871722dd0beea2b820105f533fe1fd82d299f34b0c2714cf3aa52034a052c085014922be15282a1115d0e9e1d38f80813b013404e4cef88020b4a672c31b155d338e09e8126999b3b3c1698f04983f307c3a64cc18a461394659c84927a250ea644c40d09f204f42914c7581ca067247bc4732b0223dc0554c73849a5afa0f3c1e718e607cc0f2900498e7079c7fc81e92041079e0f381f503e23ffa60fc1f52e51089e113803497ab273c251849d187511663518365063a1164ab44bd1a7ba286c1a789ea979b059c0b58dfc925b4a7c76346f587ee11c437a40a5925a0292578c47715e12f2e5e58bcd1cb610ec7274bcd887a10fc8704bcba1ba395c2209100978f33dc23a84711d512f160f681f11fc116ce2d98e32971b0c3454b4739b0da1ce245fc207117d2dce0b189ce8e731c1c34d89fb139e0c3454b94b3053a54a45094705861a273a172c2e50d2e1ce42a387048e731ce437c9256906b058c54d4707858a1c1c51e473985ca530a383c2c50e7229042a382c50e0e28c451f8b67146e1b0c39c8a41161e1a6c73289ed106a128c31a88531096201488f89332e82472c5198a052ea6290a41ac2c5147e0c6c361873914821a5c3c48a390b560b9c17284df238a1424c2c4707858a28fc18d873914822c3c34b86490a92399438389ed06960a941d687c910061e249098a38895b0c6c2564739858a1ce452186c9161e20d442e911f239628f241ac2c5106a28dc2a082c5146228fc162863d11120b1c16486a316e61bb2480c3c3006920d616282c7161e1ce4521890110de1cd4438880305922e3441a933f13da28e402d85d7147e1a8ca6249018d925dec89e8a050aaa240451a473996ce1ce41628b67146e020c51e4b8d91122dce29888ee96cf0b1444482c705922d2e29f88ee92035d2452188890aae28cc480912a961f0b141c3869b071a0e3c5029529148513d632e84f48453587c114802d07d12c3620884c69347268c01a4b0b9f9e05dc70f4b099f9e05a47684439828a03cc21c4b07842e165c323862c8f6f08443db4b058d725e521aec21106ba534257dc51909c12bce027801895e3035c37a4ae7882251ea56dc40301851216120825309092b262d695e52aed2ace22980ef082204fcac896072a7e020401681bd13c11916160834d0d561912555c6b9269d2a4ea5a86751225076e0d481da95173eac2208e1684e339cc7b582711eed2a0e30d870085af3fc416b9076949b125c5754a3b80fa04744b749b98a8e26e48d449df8946277a507c0e70101072e2d681ca896f014c0fe8080896b12dc25a808094072d9424c8b4c93ef128c24b8a5e93cb29e4524849914b1277e24c8ae493b7010c9d78c0c8087010c5ee849d17b1275e7a28f5313a719d47ac49cd872a332a4e5c03d007600dc71149c7938e5db460949c7872a5dc24e2c6b9058a0dd48ad49c382be23e24dfc8750e6e432a463c15f118d26ee21784310069071616381c4935b07343d9498986361bbc97f970091935dfcb344071919226243588547137e2bcc905852700e22b24313979b13862c324c4cb0b138a2c344c485310a8a14fc4fb8adb15f60dac31e89bb0de62bcc42e8867223e1cdc8658ae72256224c0af8b0519662b224c4c9c5161a2c2c293842515b626b44c4920b1591271658586e50f024b7c5648adb06a618f44e2914b0a4e14a4573841d029627dc1c085391b620e1cb7a90910f7a0e8455582132e39271658592df15b6) (ReplayFast.packedGroup 6 0x591c1f4400b8b0a097428f85810a4208ac8d880a500b61ad432385b1247a07fc5078d3b2b4600260fa8aad00163e4c68582d5001107d60fa82d91bfa05dc76545efa7fa2a6216cc1752d7238620face132d723b1a052d2df0b02161428f85211a5207fc507825923621c946b3825d014a3194ad1823f16c235f435c923d03e9029628f852103fe34ec50791b10ac2591c6be83cd0d7233bc16c8d5f2b4648f469985ef16f6386c60a80a506d61fcc7cb8af10a7212acac584751d2934a612e8d1dadb2497a683c39f032931662f585e118b1340621280b48b974c5c2e54cf3827a4cf2522c9e513ee12745224ccdaa5651a2158c2b11d91096620683ee848b091412c47d7999a1f5c7bb43c5a886118a158cf3d02ca385a12ec25d0d621fd47328725052e4ad41588143023a04dc8bd8d2923350ac61e2824904ba1c9414b864b0fea1ac41588719012218b405a844b09c5336e09e8d0085631c9414b92b52b360ac40c84b459e823f047e68e770abe3f423a7c14325e10f161e285288dc704f44b785228d5b4edca298522878b097473286ad29fa0f12356c7251cca1fd405d86b10e2e50f451d869f0a460e8488a81a7276e35ba1e2c25d0e4a35ac14b92b5078a1ab4122976f055619bcbe446ad9ade44521e2c2ab0d6259c488a896f2602138a12ec25d0e610ac609e8523082617fc0718192801f079c6b0800e84bb14842c0858504ba134c26882b104a2095c9a883c505ce117608c925f0a82542c31395a126ca06521e2c11d22f60dfc08189a719b63532158c25d078a0bc46c584d305ce04642c2851f0a42094c12082b10c4e497a158c69f0e2a1c5caec82b10c590f16290917b23c9097628f8b4504ba0c841708d0f05c21ae46b3851f0d5a352c22e425d968a095c6b385850a3e1484371825d0d720be467c8d5d0d3657bc0719147078a54fc469808f1a3909763718b4504ae092412e8d670a3e0dfc3a786d10cce0aac3168337113a510c0fe8d5d0d6a180a3a7c5f9063e451c381d42523c91b8e371851f168a097412485cb07de095c1288d670b0a1604290837f1b0e133c2d88d4d08ba1c54337944301c60cec8e182cd024e33cc6a4887d1ac2341c381874f1a8e19d40b48f4088bb092422e8d4e8b975b6c2e78d410b95361e8f285ff1a4a359c6c68c948e073dd47be8f7b1cde1c0c23b8d78968b359c28f8b451b0e09a4a2d963b05c21b44a2193529b0f2d1419086e38d72361a370c64d08cd1a0e37086830dc52d168f28b450c3a497a5a2cd67168a34942ff8d891b1b18ec58282f89b132d142ff8c949af32f045d54b7b9f5e3f3470e8fd11cee3b3c7e0843b02e62dea5a2cd670a3e4b0c6c494332bde35e46c6863b0e32343c04d8b4511a601a48994d8d855646c46c5cd6f24bd36262678d891b0e18ea6c4d2c30b9e133c2c285810a423624ad18d8b2ce235f2158c1951d9a039c1584d8b84364b0c1318e411b0b2abc0f38d4910fa36146b0867502e6383a6c4c37f1b0f016c6be4d859a92178c7e681731c3936067bd83a91f4535fe10895309afb1504b2398248b8b59d42e281a90d3d34561528d149af719549864d798d6a46ca6bbc6b5236600d26b8c6b50ea12aee152831b1575091e12d82469adf1874b8b4af19dc2426c8528f1721463a5c72183fb15e135b61508a029787166c1e64bc1978617ac5e0427197aa29ea031c3bd0069003e0078d491f8209c47c28fb31ce6305c6838f6b007204c41fd85bb00c535ae09e95a28e073b0c3818f6e982f3efc73984771f652e2e60a8b8b06a6305a6b1c6751ee1349e31986373059305660a96b119b9011e3558f46801f013402580471d01000e66680032302349c00780491dfd003e6b18049001d356e78287f1887e1fc269fc24b056534f620d92309a5f4b9c20d8d589a4f33340018d57001f35146b08d630cea04b470e800f1f5d33be01c803d006e3802459c5811165178e6668d3c85b3178c16c90e707ea436a2f7c5ef1d7204b476247d799de3ea47d98fab1f7a385c7c28eff076e11040f8812d0fad33be02680491e492666bd0849d303909b688889988017002c13647f189e61fc20f6c1eb03d91d363a68e2c99b716642fc9112999b34bc07080dd1c2d029605285e30e8107d66968aad00163f047c281f51a7d2ab61368ec8895317e48c98aad199a03742548e1693330a5c92785228007464c69780031edd0fb6245840d07d90e9e1be899919b60ea41d34cdb86fa356a4ccc37d1f062664b5793d920492abe55682a9054e3332556d1931a923ddc6938e0e953f0c6c53d4999854a0a8454f8aad155e2a8435f89988bdb341c6668cee85b30fdc16c45e38bda17c42f18cda9acf1a5445b4d6586060c247b24d258d2e138a679c5f91a4a02947c5459b8b364a62071c0e3011a33ca6b1cef70cea3c126b0cf790cea3f32695c0e3011a034c69595289abf5424c1982fc9abb33e49a895ee9ab73dc47b793d92d5d207e33a881f1a89356630085f904065d1a6abcf771f0a0eac7c943ed8cda123c245842907d934ce0248d329aab0aac33792f4895303842544d499a923b226a9cd071a7934861808ef49a0f341c6904d3d999a34f26a8d58d0da60aac8cf85069a9f0efc002825704ba09242d88b610c59353638b8cff866e1a7a666cccd1f663bfc7648cff1f81352e38a9442999b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x77c0f380031aae002c60a867506d63c2a33fc2fb099a16d42c287250df203240a1959504b222dc26888b30d720024174867f0e2e207caa3869e8cff0654b35874d0cfe002c60a836b1ac6096a45bc11909a21ae4b0287f103721c5c38ad6853102268a37cc0090df216d233fcccd0e2916d617d85b50cfd207eaac80a48fe313442cb80a52c0919fe0a1829728ce241433f85cf0192133426888b30d72002412e873104da34bca2b8d57148a347c00545b581921ae417d81430cfe0a5c95a82e71166002413685b50faf1c5c889869e8b6b002413680c90d720bec0a1867f09a20bc42da89cb05da0a5c95a9467120a173c26688b32b2a1c5468f887c8e2b3e943eb8d4507523df217dc0c90d7211642bb8d670e2a0bec1d08cdb0fe2207c1049456903f0bcc8c594331a491fc62c288b300120acc2bb81f501921ae467c87250fe2515c2f281e10bc51fc615981f50ac2462c6ab8b6707cf5b2c1f342fb8e2a032415582fb28b634f417942fb88b21c942bb85850e2a22cc06480090fe2207c34d82fa903f325422c47f183ea462c34d8b672a525b2c15988b68e2b116400486f98e4a479c1c0445988b20324a3380090e62151c2d586f888b3519ca2b87310dfa519c06486b908b2115467c86d10cce0aac2ea95292ad650d45e644598e621bf46b380c90d721c5438b845912de003a38ac0c928ee002413687310dfa0a5c35c82ab0fe21a6c38a82f912de3904291813d2ede0a4431591148fe31bf46b386b90e4633cc65f46f9a8ae071222ccb05238903260648143099a45ec294444b8b0219ea1d3d2c307964c52064d2df019109762c2947681930c84064800904ba0e84159425d84ba15dc2c280090e4a0e0c0fa83a717a2349c45985091aae3dc4152867513fa27ac22c89fe874f0e0c90a8651054224047b840c98642097439285770b0a00241c181f501920acc90a8bd1074d0f9e7cc8f971c263e443f88efa874f14841d3819507ce112a064c25d0a4203241d3d5a323c9032612e85851166002439283830a1215dc0fa82ab04b2147c29081950df22f441d380c9155e12dc22543a78322052c15583a68df36204b4282ab03ea485411283432ede35dc18f8ccd103d09761dd825c8c371754b0f81a922d50976a3b861b11660024136873104ba1be40fa461b80121e041bd44618c36189c23041c5838a462a480c3c713fe0d8451648b798ca3e6a031c8c51202018a1e2c8b70789089e1128343044d07160e282f29a170ce41c04d01899a14a240fc87d103e3df2677ce131c1e0eac7084cbf8cde1c64336976e96f71e044818b7b06fe2f3616382f896f71e0448181b506fd1d3601e80370e992bc60488d0083db094c95041eb83da07ac7ec81ef204100265bd80090aee2bc2496c92d179a5d4475e4b7b80122d2e2bb84e695e31cc437cc6f929852ab61b28a4088bb305465f863324921bca121c45d0485283e323967e8fe71664368916b08bb0b9c3a7400980120a3422e45eda2da17fa2dbc207141d133e70c816b1e7d0d6654c8a3f06b228aa254ce1702e63ef222ecc830011112e77d8f81060a3d9a1ddc14925ca148a17ecec51c2205cc7c3425d948a355a12dcf851f3e0e947c94153900a5d02083cd6f0a4d00ce8bd89a706fd003eb2392df3045002600484d309a2003c2cb86473066540c2db841b0c021b44052400f84ba00242698bbb0e621614007825d0012134c0a1803323c902960a1919b286e090a019d17b0fe6117492f82e92895003e12e800909a62eec398800909a6147cb06800f055645acb6d81a902a5003e39298510012050caca803315e234ac00740338a3e00240a1825d001e283c0ff8d1c801f614400481432b2a003c0c781430a3e307cc28917b020212ec69182b900d223ba007d59500ee0194157818f22f604040ee84bb1695002e70e8f9b02ee3f32004c25d001600242d587308013002c14b901304ba02940049317262a148c67c92c307d201ec35c802d00660eec0e3826104bd0026052800b052e404c12e845504b2003c0a48147027a002408381f50951002600484cf031d00261158008801f002c22a80a5052e404c12e8523082617fc007810705aa1c8c0c282fc801f002c291841308aa029414b901304ba17b495a8297099e359c0c78297001e096c22544cf899e50922f6d013256a0bf2267d31f0e61029626793170149133ec28800b052e404c12e84550bda133c5dd8730801334b400445ed85fa0954225d1190e610bf60fa8463148a33347e0400b80164792130d5c90169041e6b395a101c6536438a85ff08963cc2007d44b024e064c01481070e2e02d4a2195c88017147c2908d6704ba002c0478b7b2b460bf435a8cf9001e1b4460785cf0bee50f40408d77016220a2007c6470d6a023c2c2851f0b02359cb3f83cb2a7e5094ad088291aee01dc9f3831f287a1c5c13081e71aa62ab46a48c6502ea003a17ec52104ba161400595a316f61c9428f85812c8e497c96f8d7d07d20f34a2594252b421ae498a95ef27ce0bf40f382590bf217b42fc8aad182a0dac632cf710cea3e4a5bdc00b15e303b4acd4aad9f363b3c0ba8fcc8017097400587f3a4be12e630e937085b33f4470e8fc11f9a356c7db42d58c325ed2005c51f0a42359c12e800b0da2303c33380a50d6a191ca1e809b1aee12e441440a5a62a) (ReplayFast.packedGroup 6 0x2421980cf027a014400c871f0e424b6c38a86930d36576465586192d4253643808029082620f429195750ac24b1c0ff86810166007a100c019019e03b42af84b4819f080400c8449019d080606780032662002425a82010006060c9694201819e000c9988009096a0064384872125b6564c6b5862329b2485c10040cf896a006400180cf082e24a48b495d92b6617fa067c00326620fb4067455f827a549c09345218a961ab228fc41b236112262648d3d0bf2132c9a844498892149a22bc4570d6d0df65e38ead19ed03162f28ed0803f0df42448d37178e036c25587ef24f2031400f8b8b255235e225ad2df0969038606d80e11d19122675b8b8b1d310806100848913ae333475b91050abe443a25ac0192b4212d41f68019031e509429f8296896b0064ad0800300320fb42499425031d124e14b80ef0b1d0fb600c80eb0e060fb2244c25d040205a44eb44878c9652821f6d45f00310a4666a8fce80334b7c00c426d882e03d2118c26d306619320dfc58f0a3e03d20d0c4170521033e2c7845525a5032606e80df208500c606e8d34803300640019331006214fc22a40318032000ca3989a30032032400187f125a5006600c8003266200c4067841b2362516c19640cfa296000ca3980cf082e130407a93e70659033e001858f116500c6001877e8033000c99881a12b260064018818b01970fb4064c4170aea0a42018d12b0341006600181a12b260e7c8b4869b0d264cc42ff896f22da0064243861d0e0200c48d88d3d1a1e08c2018c003034245a434993310bfe45b400c84870c3a1c044b78b612b260e7c28a805b1a15006600181a101924cc48b485ff22da1a4c4b795930e9a0e7c34d866d0a2a343c00c8051027a049c371818d096a00c424983cd0c3a06fc2d84019a2d21a6c349896f2b260e7c28a8d0f28e64cc40c7804f019607dc29080190d02119406793090dfe33341508f7c819f4cc41c0805b199a3f52064c66d266245a42ff916d019e1a4c4b795930e9a1a6c2c783ed091233ac22a86e3031618745b0842902161c0432780c88e9b563c0c283ec8343000ca3993310fae068435b874d0a9a1154459474d8e9a068400187d70fe635ac35b84cb103e21ac99885f928e622da4d1c53f0d5921aea39933126a6342cbb7872100f2344a40fc00326661e041bf41a180061fcc2ff81a08e9b1fcc3eb8003266251cc3a685290d6e21ac40f838126a617e445bc53f11671ab4969486b800626e240fc0030e9a0dfa28ac5150d620dfa3f9c7d7000613243f993331ad6104c40f84c101d201949f38d0716f60e0240fc0031ad651cc2c7829719d6148cbb7814916f6342a3f9c4c90a511f5e00187d70fe217fc38f817f0a521fc62bc94768faf000c264877f8a5205fcb4087208a2b14541bf474d873e1c5661187210d364eb237ccf851dfe0c147b546e18c6657847a346b78aea12f233fc43f08763852327cd71036e35da2f1cfcf19aa178a326cfd51a3e3f0a30fcbc5211117960ba8f9c8bc729147e145cb8d7218ea2dac67521b9133eb6589ed06d22902258c12b02623c4a233c67b09a2118a232cb091e85116632686e109921192225c16502ce39121f3d08920a2441487b90e31e6e04b4070877e878b3cdc78786751e5d0f0e33a90ce874f01a403143a5874a40ca1bed0a717164412196cd091efd040e2678f9680670474081803285f7134c12142d99c66397433a8e5684bb097476b42919302148a12ecef10cea3baa118cd6f06f90806880904d0cea44320fec2512d4507de20b84c683eb19bc9cc41e78542576a0edc38307021adca7482c50b322cac4be85fc838b5cac1c0400380060a346414157899a452a064c66d07060e0435c839f243645ac3158be080074b7c00140099a7a5702001c0c90aee0024bcf80028193000c004829722a200a4ae89539256a338c0c740a58ca6195c52e406d82de05dc706400b9c82076c17c40038006002c26884cd0896118a005c00300164c5c1d384590aee1604231400b800603240048259001615842bb85210b02147c2c2872508c60f2caf780a503ea33340ab9457040201b409382d882af07d40e282f32316078469881f70592049c2f140a584b2118c1e595ef09620e04162839f2e565a140ab815b2b46018c68380a505d617940d540a585f23904b358d848017000c064800908aa4b1c14b901328ce1ae412e87310aa21924231886b0962119c20983c3084e148ca2b8067027a234c1e282f90e2e5a3cbb7400381921ae400482fb0b6a16143928d270006175c00585990da2199c3f982ab22d654a405282b7070a0af417181e70e0e529cb65832d0f7a1eec40288032d3e2854a5194c483cf08a415981e68017000c00485b50e4a032417d81432b2a161428f85610232133426888b30d720964a2d86011a7a17e48d8806903fa59fc30e861f077a002c59282f52a521adc118870707ce355a118c1e704530d441b5836715a1079e7ae8cef1ee23e0411882a119c9002e173838103560e7cc4080348007032417d85b50286565439285850232134445986b90012002c12c800305c64f9c2f2965d197e1f5cbb78291043e1c52005c51f0d72166436896db22d653a4a9487f10352193c11485ca80071be406482fb0b6a050caca87250b0a133426888b30012096445b867f164a0bd4a9482c70566)) (q (ReplayFast.packedGroup 6 0x2cac55f8d748063007448692672a2d007605984e7016600c426584c9099a00741248268803b02cc26684c9099600740a3803108362afc0ce807700ca0c7c9d286d50d3e151c0ed9353119e0dfa1d3c4a309a50b2e16582c706f5095e2d98ed6803b02cc00e8031099a132c264825704d3106c6ac945b0bf234f4507847884af02cc26584c9003a092636a93930a8e02c636a837f0f6a14940ae80af9a364e3a00ec0b316960072031c8e90a0d0076018841b016613341348e9f00c65bcc264851b0996106c2a8845f003a1b540ed8257016202bc8a3861f0c0601a436a8191031e141cac183e508d20dfa031c0b3006209a4264851b08363a7c26684e500a213ec644812500c63d0c7d88fc31f72568447b8e7880c7132420d8551089a076c1de82570162092405783a708d2018c165837e88bb2994530830d14650f9e8ed809284d300c420d80b3099a09a428d83db9e863b4478392a3198109a601880b3099a13ec64484c904d23dfc7a18fb91da23e3470f8fb1254603ec026813103e203741fa955284d309a417093a883ef0dfc34f82c711e507ae1db83f507b500c60188abf01661ab40188495069614240f584bd03ee151c9d3853108ba3f520fbc4c90996105c974960503ee186430e83e7160907de25e93a703ee01dc20b92e92c0a283c30c861d26461a7c1f3c4f728f907ae2a280b2806302cc96f84cb099a07ac02884fb024a1ab412e92d302f6060c0c083e728be275c07d82d902ca00c4522869f11c2506446e81a7184d07ae35683c503d6517c96941eb8166133412e812b01f2139442487690ebe044c16887670eda146c28c8cc1009200e426484cb05b24b4c0b289d702fa00c40f5869508c507ae0f092b303d51a5634a87328d5b2d2c0594093a84a02d4049852e8d2b56ec2009104884310845ff4681a512122a33fc2a1097d187e00e84b723f109b614d826c820f4db408346178c72346221ac635086917fe319983c8bef0d4c9b0446b825611aa2f6c20315911796669890a885310a4bed45df8c6a60a22e5c6592db90cf619e936486db01241b641bb838206ea000c12f000116d6355891e8b1f194c47f45758daa23f22afc6b911d9148635c88fa89a7321c24c8c5687870f0c86244698102234c4be40b3816646ec059974f09a602cc6b384690a3202cc19086b905c24b4c9c792f888d311a4397979b05c20c82269d14b244612f225ac4fb031d02ce059852889531a5454144a793fa0c344f64467891613e40c743e7891613e40cb414381e61312059c1430166488cad041438286146c28c914b0a4e488c30e8627097a02cca1296652a7e5eec03b825708ce0f9c268917b09a6090c25386d5274a1932233d6472416149c27d89090a290f9e99981950b96119a059d14b244612f40a185270c4e1874b23851b07ce13448bd84d304862f2c17884a90daa13ec25380190bf202ca1f3c1432666482c28c85150d720f9a254c05509ee2422249c2c7035512368198f0f0606408a0a1c14302fe051c234848d22f60b9c39786d31a0512360a1846902fe05ec2718d510e5d031e063869e828712340a1917b0d720b9c39785270c4e5e6a246c15902ba452c293920b2446591c31384bd0a3212340c484690e5e003cbcd83a119a635dc46981a90df209c6501804304e25d0c4cc448daf6e1cba0f5c9a503d5122627d819488d31bdc3984467a5be4cccb23815d0c760f9c17c953f11a5118e87185b52069115e0448956889305f48f243eda206237c82743a7a28e12dc9d281ab074d0f9e293815f001e1874315851522ca0e021ccc6b529050e4e1cc83e7072630ba1f3c39917050abe24688aa855b28c4ba18a1c84db188c31592c1115d08c66c08f8882931ac40a486432aca0c9a00ccc59003108068e591cf0649077e14a85f722d906fe30b867f151506f60de8d7082af0a841528aa6827b0abc1568080820f50d40ef82c705e9033e71c94408197177c0658e0d02e63af2065c16d02d237f205bc4a91d9101fea42867c803f18c431b807080133a9c7e740038006055c0044019aaae316a001d2df0006002400c801f099a1344998851f04da06fc118401fa5be01fc00f8009099a000c00c80b725be06fa05bc01f0012133426880032662006428f867b08ce08c200fc01900064cc428f8009000651cc26884cd2b1e134c00c933104b2050c294917b02fe05f439086190e024ba415996b508c62f2c1be8b4117b230dcb1a8c3c80334b7c0018009099a006405b8493003d02de00c92df00fd02ce30f83e680ff03ac00484cd003f509429440198012133492b8009099a5a0400194730012133426893310e361c8434d801906424f9ca2b936d02320bbc03f806928ce02cc260801f02fe163a059c4690c5606ac462401980061c841cf8019003e05fc196401f9a02002200ec41b2cfe17e200cc00900061334269870106fe0e0417881068013000c99884b5003e0024ac9801d031a339c0654009803e000c25a9473027a00640938029001203b429080b48013000c00c801f096a4cc409e8127005202dc00480b2816f000c00c87d7003e115c96940b3863e122405b401f800612d409e93310402007c8b4866d084217b45bf92e10a45007e00c8003096a007c05981890a5102ce96d8d6b2f65007e25a80030306564c001933104b2563c25a817b0402) (q (ReplayFast.packedGroup 6 0x5840018a78801f058467588eb032244bc0a58161000629ec2848ca3181a1b04007838507422d94390936f05860c6c3dd85a3157a200c3998cc4801f05840018c0d0322003c57e835b15fa30340a58e49222a4b7c1558c81083a3144662865d0c8216541618d7e801f05840c886b119d605640ae854730da0aac51d94fd08aa193c007478d8e62564a0c8c16119d623ac0b080030a12064453d473386160734b6d85d70d05119e33084668e370a1c08e46ed87463e9a0b0d80119d629ec0b08a7f14f229f432a86330dda1c540af81fc8e2b1a8c35e87ef264d1bb60b081f683fb2ef4b5b8b0082c351dc53d8ceb052e1c9c0fe815f2256476c80981610a623f0cbd584890d461a0435e97d90dda217488f87ef239105860b080090dc614b20fec72728ee3f4c96f829701261c9ca3b8715229613340fe868d9da205c470f41fda29614c4895814b25be0684b7c8a7b138e07f434682428e2b06843938a7b28ee1c5487687330e361a8c7e1934d074d1cae6428acb18a9074e0e9878c808f011c3958c50808f011c3a2853917351fce3f98b64905b0ddc5dd47f396d21fcc5aa481fb1065e44b9d47f396d62d34be68b208fe35c7c1bf469d8d321a723f7c38511c11f5e481877f8a4e18ac0d5474d899a42ba346c6330e9a1bcc344868d10ba447c8e58b6b258a304a3a6c6f310ba447c89a832f1826588c60647338c3e43b41af871b97f61c6c6094093a5be024a34ec69d11a251fa395d21d17711c861a88c0c8793151c1e4471f86fa259a38dc55917d91c566688ca30ab23202381cb1719891be6791906b060a40321e1c3c320651b8e30e862315e1103e06b8e78847b103c11e84b68d6f0a540de84088c9b19347e446ad89ba10449b14695882a12da2cbc3f90b2d1a06319938c8c9b3f4c2b38fc2838731cc126802b0385191622b94e127e5187e30f8a7e8c4323748c5461f94ce156452c461981f2544a301c871100621cc94694988bc717ac44545d3afb21c2a2e7cad913be2bf22dbce1302da3cea0fbc1f714f516ce0398c56847f4d9ca1241a583fe08fc8cb918f056a0694b104597880e3eda103ca45040d03160628fce8a3f1924a2044e7800e29ba269c425085612f2267c671160d03be077942480f301e4c27429383aa0a4a265c6d7136112d65f3830d18d509265208249153112a63519390892729e4b1c8a2288bf116422f4489874e334223dc535189511362268fce88f344fc94b44698e5642c2233c63d2b9d08a611484ce88bf3f147e585671f79116622c845e88c701f4c244461843200d222fc47b1f8d11362268fd288b3158c2b28fba889b158c7e4442786a60d4453e43db94ce288c51b864514fd090e1218c10877b2fdc24b8be6815f1ae4057439987362382145c28b139d0ce64e7816318550a2e5c68a3c84e3058c6094249861a2a72121c30d19ad081e4fb8a4e83fb33441868c0c83ef29fc0f6c30d146d071663484971931031ec3580c6837f20b47c341938d7a0e2c16098212249064666798571819052686683a9210d039e67e81631861034e31388d10a5d033e0278055091502ce1cf9766816318f42998497135d025e0ca8339031d00761c497f080330c544ae4005803a025c2cc8597000a0efc05994ef0a3e02c406780d30dfa11840fe8d73037e0062069c7f5056646dc34c869d095247d4266837b2cba0be2067c6210e6248b2058c72f1ae9025e04b80b12295025e00e80d3012e5d24159409781ce0074067809701a61b4c17d80b10d625e6c692851906f20ddc1258d711785039e04b86b10162034c00e80cf03fa1b4c17d979b0f6a53bc0598207274a147c0a482ab066e445489789b1287a5d240c489b501ce09c405b40e7948a1be2067c09701a61b4c17d80b10e120074a778519016619241de8399019e5374391960d0196064c0c784f90b9e33345a240d3b002025a058c547012d02661f08034812f025c059801d29de0264340968501ce034415c8d3f056607e412080b12296132421488e111e6124c1bf40b1a256025a04cc01d29de025c0598099016203440c5818d276e514cabe873107b6133426896c928d600245e58a4881630074a7780970166119c31d83390d72025c059848b07c213dc02a801d29de07dc233409984a22c6c1cd8380812f0074a77851b0a3202c402780970316061c766813d02be0e0204bc01d0a361464058804f01ce307c2db809729de1cc404c97670322071427d84f904a604f42e9867325a10266073828b01a60264297419381ce0a2c1598b1b0492034a058c01d29de1cc428d85190166064c71c84270d72090cbb3928909125a141be939308ba0e0409e80b105f60a42058c381003a132429280b10ce607b2121c0b30e620074a7781931c724b7c21386b9089a178ca3584d104862f2c27b837d1869113600e81931a16092c19c80b30e6253bc96f84270d72132405893510a3e1932213c15f06fd0926213845883270074a7787310a3614640c784b50326014412494e9070204f4b4883a284930074a778193096a1cc4059829b06960dfc226839f099651ac124444d99fe0dfa1ecc5d107b109260c784f906fa09221dec66f163651821d3c3a709a6127461f4269897e3242124cc87174e1954a2441db9f8615947e940b3803a105c96f947a806318ccaf08744803b02cc5a5801d0062) (ReplayFast.packedGroup 6 0x479429f925f25be445c63185390e52061a274c6331af61b946498c9d0d4617843778863058613a22fad09f213a13bc78a446788ce17d40238c29192e475c437913f06a21bc69ff96f48beb119c0ea85f517ee0f443f78c2c8beb011c0ea84670fe215642fa83d50e5243d488b925e8beb0c3467843938bae5c320eac0470726075465b8cbd180e32ec319835f0d461bbc42e913510ca20143f28c7d0cae479492f92df029610746268887058614e424c88ad021e2be42fa8ca90d970efc36541d583aa1a16602830d197107560ea8705180107563788beb18061a8c492853f24be4b7c481862b0c462f6c29c86110d0a4d044328b31070a20140ea46f18caa1ca41af853f25be171429c90af06fe1f5c35d86f08b8b0c346244393808e237c073987f072630ac3198c2f0d8255a443288630fca200c3518bf90e2a479429f92df03322fa49ca8539021e14241df8b5a87270ce44f381630b8a0e4a0c3d0f3221613cc23b8f33030e3aca46fc04708ce1ca446f8bf70ab230a461697bf10e2200c439928d0d8e16642d8837f17260d8c85848df87161ca48f287f10ab2482486647f1adc2326a233c04711be1ca429f92df06d61fc45f989cf060e119c5f147f186d618cc32a87f10ab2573c885853917c91fc61b58bf517b2274429c85d70bd642bc3f88bee91bf011c1af91e502960e2c36387050d1318cc32a91cb264e21bc344927a8faf497c311971913611716161835f070a4b7c8f2814b26de1f0443485c50c7a60122e2c35f263a1bcc351853918d916c66168c2912821ae48f2853f24be0574b2389030c3a52644698c1b037216c42e287d68e2b1a8c32b86330a7e4b7c5f485390c22219443187e5100a200c08791d52e6222b41df8ad30bae60cc60e46cb8bae60ca1c9c35f23ca4b7c0a58c6d0a721d14432885d100a44d4365839326dd1b2e33589e30a7e497c96f89030c5631b40eac1d524a64882158c57b0561109e217853f1476609498094fd09b5011e023800f14ce109c3658781146d1b2e72482c314fa29ecc2b86a30c0f0e1c275c60730aa13ac3d788a4884f011c3c0800f14b2299c53c86570e2a29dc365842714f65ff42f091b9104e20ec42991e3232a27d4c368a22884f003c53c8a7d0c661c5453b8a3714b2299c2138a7b116f5ff4a6d95688e2b003c53c8a37008e199c36888b70742283446f8715008d237e44a8a7c916f0aac0234895871224fa007c0470f02003a3f3c38d22391c0e35396788913202cb594191a2361a24b3e400f801e39240c840439c82557a007c7e70322003c6518bfb194231c43298a7b0bc24b7c8978c4102960d4431a849930d25bd2007c7e70322011c0078a7b091230341e88bed0ca61784bfe92df23722f74021889489131c0c1d0952906a212246408cc5070e0c6c8978547079244541ea9479222e45e48304489aa520e8445b84892ffa208c89f9872918b052cb7a4489a5be44bc2a383c905860e1c18d96d7097a052ca3c832f15ca45e43dd986d20c612244cc48b798fe4b7c897854707920e1c18d84bd189e51e424c917920c5225641d94b68e070d4444a8b650e06320244ac8950bc244bc0a596f50f7a209cbfe92af169922563908b628fef20ecb4f47e78322011c72487148e670d44390c2c30636210238acc0f0da21ac42a3911522d6240c0d4889c8dbb13bc2768f2682530afc0944191808e1e040c84493929e0b7217fc3152c35046608c810a8323011c96f82ff194e333c62a863514f661f466486530bc2124c1d08191190a5eacbfe861f901619da249ccc918222da4bb087f685ff011c96f84930c3e2fec6068bdd0a721b3c53d987d0d464b5c1e888630ca6178444b880309d20bfc36e461f808e4b7c3408a7b30fa330c1af86a30dde217489a976506be1a8c377885d226a219441388630c3e1ccc895814b05865ebc19797cf16c5187e9528b552ffa2d8a249c6e50dd23042244c8030bc25892223c58f07a107f61c48934808f111c02381fd06ea0f6e16294f0808f011c0fe8a7f088e0f6c24989f487b7057c44a848883fb0f6c22382c5008e29f453f889502be5e0cb5b81fd141a27d4331863f0e2a29ea223c04703ed0f6e0238a23088e0f6c0fe804714fe0c54896861f12b9111e0af83db808e0f6c53e4047808e47643904047808e1c840af84470b6b1cbc4dc45b392661f9c8ea448986ee23e2223c15f19a2315c66b85b3225607f46438489097a107c3968447160647543f288650e89111e66b815f19a218d4b5b8bbf27663d4c18a82bf10ca16d43f28165088d22ce1df87f38d62151c26d472b81b657dc9f9430f873622ba023c72112361c843958047058a057cbc191db22561cb4159975d097a1fcc82197ab061e173a023c72b15721c840af91db22561b241c180472e4a1fca457c15f111753e4470486ba1563c7c27790b08e571c840af81fd23b644acb5b872d0d92011c3f9839b14f60c84612404787225dec439886f100a1cd4023872b199d088e31a82228e434b7c43587211c922fec5ee8c1317da198460689db23ae21cc402897530e22b1a435c16314f51fbe2f089128e674a945a64721aec21c846098c11071e498c53d472188aa193e1868a7a8c8317840664505a95e0cba22ac27114f5064606892df22562fc4b7c81591302102caf4850482c323cc895400f801e)))) (q (q (ReplayFast.packedGroup 6 0x61b45c78427232a06dc3474153808e00c411d8b370b82153489783c924be15040ac815d06961bec0a984cb06f208dc10f8c03095a2b1211bd64717d2251456988ef1362234c15280a312661b5c41c96d10f2208da10fc623083a195c8eb855910e61fb441388050b7a5ff41e8861f0932488423e829b04da02f410f461f895a2b022decbe512662b3a265d25f0c4618ac20e83c9069644bc0ac85410a9a1ac41bd84270b7a132c6018b892cd20b6c43845bd8cae30bc5f48945172a18d424c88ef05b606dc41d94872389132e32b91d70ab221cc43887ed100a132c24c8cc7244211f41e8829b017a4b0410fc21f11dd132e5f282db1709054e1e4834b0a8244bc2e084cb02a60de415996650b7a2cfc5968aa10ab20a940518e2e8b7b150430f8be90b7a2b4a30fc541099615641d18391054240c20a9c541099644bc0ac925f07921ac41bd8153084d132e6038b3117b6132c1509785239e48820a9d12f02b215340a98b3f11b62cec58f855911de1a9c18e81b70d1e30820a9d12f02b2150432b854d02a61b0430f8be9128a2e5431a82a111de1a9c18e81b70d1e531a30fc54102a615641d1832107220c6c8344153985e2f948eb86350932054c43945c197f22fd41e4834b0b820de42568ac28b832fd41e4912f02b2153449189030a82497c358837b170e109c0db86a7063a47142eb838f0fd508ee018804724da08ec38283388477011c01885c10c3e153473283c90a820d2c4f38163163a31b410882a5047624ca32ed3052e01187e2a686b1225e0f2492f8541029605641a5837b084e279c0b1865718da278c31a849912065bd40db97e68c0f52ec33e80a1083a4b8a2e0c047006244bc1e485410296181cc3685c10b8a10d41868af68b8317041a5865c8b8317041a586550b61181e30383c9069644bc0a5861f061a2eca30fc61f0cbb5dfc8eb461f861a2eaa303d12f0296195436489688b831af43638c788477524c11d45bd89321e5a2d8c38b2bae4722149ce451e9e05b4857421f843e0a4a0b8ce5b215e05c477641e784260e240f344eb8d461b6a018c03109d30a3402344cb8d7a1b1c60144a186360e3c91f41a9861a30ea0c3c6b30f424efa018c047030e00c40d48c0517ee30a432b84a1167a0e841558c2d07a21504bfe85e109d62f9a250cbf7185a1b046148c2d054225048f292df11a22f9c910883b10860e3418d880110061f341d685b106c62e4a0d4c4cb18f632d465c865706a206a41d082ab195e15041c385e11896479431a8499029619dcc33936e8353132c65a8b5d094206a2265c4cb192e27544e786c106a2479429f925f09d2052c4818b7d07420aac1c396f519da445c3de865d07aa422c41385c107024d0c1bf44e987121b0464b91e524be052cb7b87bb157a0b0c18d8b17061633b40e686d11139132e00184cb074254a415586930d360d441c385bd0c0e0c6c27497fd2eae20aa274d6d712f62bbc8f2853f24be052c481861d110613a4645460799360f5429f925f28f2445ca8690bd217213bc79045bd939233c4b6b91e50a7e497c589814b120618744418cdd09d306dc27444eb8c6a126430f44cb89420d440d48b7916a62e04bfe91e51046052cbff41a9a5be06a2250c6d106a212845c096d723ca497c96f87d71562057430e862b113a0dfca1a955e89430b0c42087d72d5d06a61508351129212fc3de8c9118c220149104031808e00c40d48c0117d618cc1b58c032ad221943f288050cae18cc96f8bdb0a7212648ea88ad021e19dc56286cb17f906a61af81a923ca4b7c0a584cb188d06a61af86330a8206a41af8c4923ca0b0c1c3853908cf4ecc0a5931a835355a442e91350de100c60238187035200c44e783070d821a8c1b5853f25be2f8c29c93b3215a218c18d837f10061b7c84086b90a120bb426f4031800618cc01883a12a520aac34983d106d6119c1ea88b70a822f9429f925f09be14e488b950d21d61b7487844678c662fd43518988806318cc233836b006255a44328863104e5ff41e886d105560e1425081290fae2c7a250c2ab070a18ccab488690f9a0a8447a403186d6195c59d82a125be2f9429c84990061119e5fa8b2f0d460c6c1c682a106d64a747a341a9808e061c0d489cf03ab1a8c161860730ad06a616181a9070e07542a093ff070e5144161863306be5bd498e87bd0f821aa44138869290214e4b728c3b18be2b7c5cf891d18b506a6319835f058606a20eac6a309d6615a0d4c2ab070a303c36891e50a7e497c0a58903113a4c740d486a122d5061e0ea818708ce32dc65e8c07131e264c63e8cb11af60d7c65d86330d46178435f8f47019a21944318827100a200c2df85bd0cee5c0436d81e507a6128409a805888cf061c233868489d30864b3a81aa86630cc48ee4467830e0754023846718022fac1e88c031af618cc35185e10d12184496f8bda88cf1c1427484668d13217488f924710ca201441386c50b7a11c4c1744e98d8a0d7c8f2814b072a1a22233c30d1959061e0ea8467030e33d464f8cfb0cba33f42f097fd237220ec67d92df304e31ba0c3c04703aa119c0c38c2b06be479496f814b18d2132eb7a853924aa4eca0c3c18717f20f4461786a32ffa208c39a92df0c222fa20c3c35f09d2061c1ea853f24be4b7c88b872921e6428429c837f12be132a0c3c35f09d2) (q (ReplayFast.packedGroup 6 0x273c5c797f9254905e62a380b0819702c419087250032038c28697b70dfa154425e82fd04b502c600c850d0da605e409b87310a2e5c2c0d380b10b16137415583e5092a1ab40c484530195069e00c87310a2e5c2c3698179026e038c28697490a62152c0d381890556467c1f584e10d421ad42fc832105ae0c6c1278bc11f15093e593824f20062f2216bcbab139e2ca45e985af173d069e071850d00325d24342839f06fe0c842da8f812d5e0c6c30f40e38bee143400c86d30d621b140d381370a0653f43a7818f01c63ac20d3c6c50bee1ac400c83210e4a1b4c6b3920509c625bcbcd8509057a44bc0a5943d2f6e0e141cf8719031226d42cd869d034e149c90783d90696001426985d7139e0c743538683109a44fc3d3832f05ba276c18382d68de304dc26685028d8b151c2fb4059880601622fbc5f70d8a062400c94d72f6d1b162868685073e0dfc1b1832124751a1626c80188a27100c28942fd85fa5e82262c40b09891436342850d02fe44ba34ec6b1263e16ac5e146858a1a060c2fbc0190da605e2286c50d235e0062286c0190da61c8c31187310afe149a0bcd22f0e6102c64d584dc803305e400c878102a6020ca39933101622e3c5938bc906a2168c22cc31b139d05e6058801902f20d2c3c083c90b690ef610d864b05aa12e43164179836e15840588019077a116496f91151c92134c17e81c502f2000c29a8b9c88b30ef422c86f70dfa06dc2b094770a52245c26f445987920ef69ae81b6877742a42788f1a874f3fec74342fd8ac226645d442b186362eaa0e8c0ed03a21e2a127c38d164d065e09b813f18ea065a0b2cedf1e9a059471f414182823d3a058d2df016105062258ee281630064058814124da003a0a0c0b100321e0428a80190162158412784bd056251dc670814105fa0c541abd0770ac641ca17ecbd50ad2159418e907c82830d8c0a042b18ac20d8c0e2829700060eec04989cf0a8e14a418e94fd05f9093e72480b0838b071422c8178838b125422f86fd1f32159c7ca4141862a05020bccfbd0dfa3e4a0a0c561028251dc36581790dfa416c3be905682f3420483d856720e905061ab8f80816306dc2b08363003202c43c0837f198605e429b814082f305e46028cb5194a2d720bcc561097a0714851855302f22fda0e2c3bd04b205e664b8ca516a5050600c878106fe02c40db8561097a0d8c9bb886302f21a3c0a041799006158425e912717aa050639890a6816306dc2b0836300321e341cf837f22561cc43424019a5be14340db801902822f5c1b58bb7174602c428681b7003205045eb836b0a6e2e8c9d9885d226a05e45ca88c5225505e628681b7003205045db8bd706d64b7c0bc418785425b0a0bccbd71746057c89580b1975e154c0584141803214340db8141197a14dc9bb88690f9a05e428681b70032050465e853726ee217489a83630ac20dfc603956d16be4b7c1278c7d0ac24b7c62684970e5a12f48534141836e061c29b937710d21f340a08179915e0e148af41418a1a06dc0a08553030e14dc9bb88670ef60d8c00c856106fe071496f912b029605e405083a70e5a0ac47ce946302fa05ec16a886b157e54521d3c561049f5be45f8840b0e5a57a47ce41c5a6ee21a43e68bf9070e457a0a0c1b7030e00640a0815f225614dc9bb88670e6e15bc2b091d9074e07120a0c50d028206da0c3c0190a1a06dc0c38553193e006428683632256052c896869d1861061e00c850d036e4b7c6378535028244b464f84970ade204c40186cf12e505061b18704803300640db814102be44ac0c385570aaa2e920c3c50d036e4b7c0a0815f225600640c38bb517322e941b580b0830f057c895824f06d614dc2fb86c5030e2e7a2fbcb972766217488f9406849f2e843788bac82834b7c00c850d036e16d438a85570aaa2e945da8b9908f62e24215912b0c7a0e2c0a581410bee093c5918bb1099e2ada38ac50d036e00642da870586fe1c122dac35106d62e4a00cc50d036e15842da815f23b244ac19580190aaa0c1c23d92b7115e1aac1c293408e0b1584234447b8a6e11ea378c5350d8916d6286837f06c606dc2b0872d1f3a16d4895817f071e425a2dac50d06fe0d8c0db85610e5a4b7c25e90a70d1e1554858450d8b6a143236ec06516291b164df91d680330d8c00c45b58d8a057c2b085b48d972604af946c59b0614562a385152af11a761c383152da51a3e3478c33094631da347c49d278d1a2610886e92de115ae2a9849d0ad506a661f81a917b117fe2f097e123a217fa12cc497305508ee12c823a8c3f273c594861f17211a16ac9817f1f39187e1af81fc8b8b1af4351859e8b8317145ed45bda02e481c843452b89da13cc78c450d9236054a274c2b322221c6a265c95115b9109e14e8af487e3153491241918bc20c6c1c6819085970c6c165437b8f02054a165c38d07590ac61c182b32d0640ba136d1e702a508ee93083f0846f0dac9df421f871a197c9bf41b782a6479c02340cb8562032a0acc3630a19054e27480308147198c14e88250a5608e2018c031008e49b411d8031008e054c5f98541180230ac36385590cc21c2c438880326662f8c61589cf18021b1c49b854d0d6244bc1e4925f12061a740ac86fb0c4606dc1bd87b9159a0b2c4d880a3103e2ce436b831b2da20bac71d41b78d62) (ReplayFast.packedGroup 6 0x1bc427043a7826a01621b6d1f50ca10cde32997c0865f5f9451a42fda6a601e217dc745149d0b5632a866114bd0b362aa92d485630e349bf40df887e037a149c4170d39064e1a6819284ab0d3c4a142538a92147a128c4ef06d907f61a981fc81bf037c458424f8c7e1eda0e3c1ed14f5034e313852701a6019c1278065020a071c12786dd01a5071e12780d30afe1d240e3805500a601442cc85a50eb1093e2a3853f0e6235d2120c9f5069e28da113c38b147d07a65438353147107762aa855712c107460358065098d071e035806927750666a1a8bcd03ad065e81b84f11e1905de9a384de82eb1db40224171a7a211aa0b3c6a30bfd052616a814882b7142c56f414984be12e48e081c682832c2c7ce41239f060c147b44103896a31ba07ac59908564f3a03dc07700f6548a067c005000502e6113815b006902c612783a6813b1af4a6086de812f0cdc87e403383d20272006c321001900a62b39078801b02c4999800c803300e401e8ee6801b00640068175020600a41c1825101620064006813705f500a6006805113860066058800d003205ec08180f102f20dfc09b80510a1a050200cc0b10e290036019837f241600cc1bf8103001a00a41c180b9012e15e40af80190a02015420080cf04a622bc29788cf271e090204bc10300660dfc00694630dba0e62019c00d020600640198097241615e4091821b243d025ea3194ef07364fac97940338052040c00681790066066400c80b109ca417c78f8ee309c621243b887d1012e059c0b280c58a825eea04bc56101e213942bc857d0a0242ac8538513117e5e92019c02902060034058801928c653bc3a192dd126211a46da905f1e3e3b8c8558a9f007e166c24790a68053040c00680f10162006427289170b6e04fc349869b0d761b4c36a819d023a158428b80f700520d2c1bf8383006659c40bb9667070a17e4298857d09aa0cbc0b88484805303c409f819d122e006405882cd02f205240148196801b040c058809705fa02c404b810303ba1a340628f9d2c120b5c0068255237e074204bc1030162006404b85170b221634280840b0a9603d4241818f032a45ec31d93b707361c1204bc01902060a4c1bf8383012e0ac4905837e8563013c1cc82b085270a4c8a5801901621bc47ce869b29e205e2149c2930032040c05884cd0de21a6c7ce817905ae2ef49a2864d07365152166c4e904365c941a393b7059a0472242cf132a2641fa240c517068314fc2c642fd86fe0e0c12882fb82be469a158c253099a1bc42808699090a46fc9684293a4160776058870482ef0dfc0598383033248bc01985170d261a6c36a839b0b12140426d85b52346120425991c1052905d60c188ae8207006423f810282e35a644b291c910de1cd4b578745277e273a0b3c17103ba05dc0ba8e0682cb05940b3816f02ea3b020eece4502e63b8a0cbc0b1122e0a4a0b2cf4f1dc605a48574029a45e047428b869300521624ac884da829315f42bc856109ca245c78f8f4f21562b6c853412385fa05fc9f58340820702c400c86ad02065d2499892912ece02cc0c1818506fe1c6a081c6c506fe057c362838306fe1ab4a3a87430dba02c400c8149210e3d348118103032e269c0b2869b0245040e6d5947509ca060c0c28f131d2603640ee90790d962afc0a1810323ed077607e847527e61d543ad876b0f86011442495bd20fe3b7c266908482931b141c1822b00320dfc356874301620ac48278f57029237bc272818307363cd42de812d01fa075c0ee94350242067c36a8ff70ede0bec3c294651ddd1b1635686dd0d8a270c0bc46c58d5a02c4234905f205e0ac40bf86c485632a7cb4c855722560ac238dc1791e3e3a6482f90b1060a0ac4804847707d64282356c0b100321ab4059871586fe1c160bc8f9c8d5b1ab41bf87052d322a7c058912d0562155c7e9470581623e32091d45f024655d2371c0eb01251b161d490968d5b02c4196400daf7a350c006468d8d1a3e72207c40f1c3d1a76205841109fe1a4c57d4685a19a43242b390c48c3f0f2c35a84e08bef159c19bc6752211059e7768f5502ce42ba131c3372085015e02b8262890312043394337a0763a3481a88f71e890bf6a4e850284830904125833705fa26ea0e8c0ed03a25aaa2dbc13f245e067217dc2fb0a0516d64cf84db301214022d7c40109bd166eb4c8557056101d621e807484df140428186d510c1093e137824e8a1b14bc06986e289c704c40968eba816302c423f8018821734544e740cf859a042a04cc0cf0132122a262c56700b1123e80a86ca88031a4c28143d981b611d49f94263842e068c131400180920002081c4810a0101b6081806d0b6d0f1e32586492cc902c6058872e877b13dc34f42b1862a0ac2074c0e9078d0cbe1de832f21f6100486b423d847a171c18f43bd88060ef20d1d39b03460a3a031c6d500c50f1e24184c4877b0ff420290de865f0ffc20390da85fb098c66c81aa85bb0e3c364927d2d150b5e1e3884684b7348477c424f84e639fa0d3c7f5077905e61b185b48163006405880e3885644548a5958d2256062c336842b091e15ec39840cb8bc217ac5b640b181c6143400c86d301621ac406581370a0e140c3a7800d244e35ca065c0b10d621c9400c80e32e921b4c0658385073e05e426f896f09c61a741a58005164e))) (q (ReplayFast.packedGroup 6 0x413c2c1904909de15f4826809b1dae0a0c7a2849f1c6605cc356409b87f20ee408f809b101a56dc36a922e8137413c2c1904909de04bc2be904d023e1584746809b1e8a03f4044804530721da43b8816f001a1dd43e1902f0d7205542ad82e7065611b42da815281370fe4079813f081207841dc80550afa41342c19049209e040448b849f1c6600dc06b8251080e414422888150d2a170c04d803511a61dfa24fc4532f750fe68278583209213bc097856120760fe42248e8d2a26143c23b80130fb21fe224dc0c902da021c21f9417014d0c6627786ac80fb01f474f904d027204342988509209e158c2d7804685e71514bdd41598b3a39aa054c56114a20bcc054855502b10bce1c582c30d92501c437913f0e6a4a5c56f8a5106a20034b09949130da31aa054c0a90aae30ec89588930296317c528839506a25dfc8fd40a9815221bc1ca871318be224c9088c3a815325644aa913f05860e54364929706a20bcc4a4936f297a25740f8814b101e0c64294912b0a6230ec2b7849b093e1274054441b88360204104984c8cbf197c0e7879c8dbf17842ec8c1882e305c442446c580a24af2352c6b10c5919c61cf800d0ce2003a34ec31522424972338c6d32591183e336975f008d17d61c581928bc718d4b7745718e4a51ca2b6c9b10a5d0e663078c5d0a7e1cba0adc399054a15b40ad84e5006227ba1ccc2a511720a841cc8aa28adb0a940ad828d15b1056e1528555125e21d439b815b0ae2178c2b645718bea056c497886f0e6a0a942b489ef293e15c22fac15b125e21d439b8555054a15bc2f1c9ef0a6e15c67248ae082b724bc43a87370aaa0a9456a849d0ae20a940ad45c1863a2aea249c34f2da9064e0c9850905820d34bb987a90d4e0c7424945b1854a168610894150761160635186bd2ef114f62f1813a88f705642b081b7148d107629f858a82b331240ac8c4d0b821af4523800d08f610741ba969d16860e44bc288770f9a38a48f78ad6883b14c4523800d058a107223dc00d188226dc23d800d058a313420ec6bd18961a8c9ea97831685056620e815928e62d0a24bc9271f4d05666238659054231240ac8497083a312462e8c430c621a942f59536892f31246238c4b071a125cc038b9882b314f46248c4705420d2c0ac8c4b0c6655a443487cd059505661ba8159173114f66238c4917b65d0c5cc84978a7a2f6c24b87208a7b064462286670da20c6c1c682a107661f2c3e4882110062b5c3c4890f1885056662382a118920e340c88c4502521f240ac8a46803b44fc39a89390039132e1a9821324a244d43e283892fe9107620e84cb0f022f6a20eca47188e003429e8bdb073e5964b5a8375083a2d0c0ab82b3071a409229ecc470a7a0d443908b428a7b132c3928c470cde0e8418d83872dae2b5c3258a47001a0d441bc8f8f20a65754b4344cb989614f45a1866f07420e1c265453d98960d4c3908c4689970d4c351831b0d865e1c161985515ae1ebc3e382172dc60c2a24bc351148d10761b3835115ae5ad45ed4345940a0af450c830d14290cc61738136857b28541988a0b057a283428585f51426000c96f8e49140e21645044331940a0e1c36983310e46188c16194a32f6e1364298814b27de445450b43318662038c50982bd141a1cc496f912f0792151c25e817f019e117a198c2bd2972283215ed4cd0ac22814a518497141615041a28a07142218f420e835306621ae450c862d070e179415e97c2868b125c50586d50ac221fc1a28a190556107428b855e86635334502838b06a6528c8fe91fb0c1a18f44378a07227e0cc224bc4e50dfe17d220ec47f14190d1650294cd29460d12179c3b10f8e1f1489f911f0e1d06966b6975d0996125c575829d169d03c636e800d2baa0a14a3180f1027e19c4179918b0382235c0d2432f851e0b561c6869c81171534358808b266d08563648a730d822a6a045c5a10e4a16042a685170ac2479c96f85290a4e0f248a5814b083a0d2c375808b106a1b2416a85b0811728f45218889146a28c4519832f0caa1b9c481863523ae12640cf887310de43fc6ea87ed100a0c8c29e847d12662b2c04587e10429168628b826d8ac209b2065c0cb0b422dd42f58b7681972dc40658b6e8d3b0e3c34e4461843a11821cbc0db08e60e5a356c12f01f250e234fc6b92c851a761c38b3e8d3328f451f819107a106c62eb85e1036112962528a308d2f273c4fe9639145519761ba894c8ca32a3451f8a61162e29ba2faca17142a282c0ea8a048a572a3c0c88a94812b0254af543bb8bea14ac1dd43bd992e0a845a940d381a60ef20d2c0d30349091e0698246848b034c122463f81a6256a1a4c0d3069118b6069979a8137034c04d462781a640522ffc0d32dd916de069917e8b4b034ca74409181a602422cdc0d32879166606995108b23034c9d4458d81a61cfa28fc0d3288d144e069862c8a1b034c34f44e98c6660ba271c36b277e527c4e744b58e16491c3638a6a896718cc31e8a4e894b0c3452842fba7660bea19ec0d30679123e33094ce891318fc31e89ee844b101c67440b9844a02e2061c8a501864e52242c30d17c50e9e5fb873316a507969f692f880971a8cbf0886310062194402863313d2225c2c796b32e02012c0f284a5074d120e35f85e1091261da235c65d0d7e0cda234c6970d36) (q (ReplayFast.packedGroup 6 0x38c3c68be30a62062c51e863d2a2a0dac24a89ae85f70d4c1d292a50f8221a496f914b0a62138c17d40e38cda0a340718046874b095c50983a5051a2d921d2c38705860d4c29b92df2256119c5a440c385860d4c31986a303aa615498e87af109a53142f880c2867714ac54c418792924a3c0c343318d72234c28642e58cda038e071922c85bb0d7cc1f94908547042c0b9425784ae1584c3d4283879e12542108b2c84f314dc1b5920d293d09de36682a1255e197c8dc860d0fed098eb13880b10650986383859084af0a343989291008d0956a27812910c509462bd857f0aee1072120c635232a52fcb774179848205e4520424182f20d941a98a1a843b195c20f849908f907be31e86610dca14cc2ab92d910ca21743f287ed223e26f495c92110e1612bc13b868b0e75078e0068a2a83bf195431b82a504221c341a78255106e181a0e9c5010802602c26d41c78d2e2a6a0ccc48518d105ce159801280034ccc00083c8813b000498f8a7914f6011cba486a5068a027451b8707073e183c1908a9f13ca12f41c69062813b011cba483450d4a0cacba18a2305ca0b2416387210322090453b864b0cce15d4048821d04cd000637e86f7008e000451b809d2e920d1453d8a792e8600140b98a22813b29fc0e38001af2e011c27286f706960dd41bb833b144627d415f83150d4a29fc1c78a7b0d4e143436a8a770cb6550ca2482dd013a17a42f382a30001064e35e85f482e71a9417384de82d31af40c9415594f61f2c165412d832229ea090c6a309865dda070c63906d655a2055c38b0925029e58c801281372d5c9f9401380263dfa042c2e70a1901f63bb814e8027004c8274061801a0d1201fc00d152d004e04d8f0f02e600fc824814700263a3402780e515e6241404090432076104c27990352b3e1f3c3d188070ee2077c424945d2099004e0308f45007e41240a3809b1e1e05cc009807d09ca13cc81d8055081a2414ad780d501e6011c82185650aa6413432284cd04ad01f605e8061007e412403e841708261034131407d81363c3c0308f45007e41240a3817300fa0204ad78abf01aa38cc821847527e651bc3aa904d0ed62124a2e407d80c2026c7878f4501fa004c02a8065207611dc03e876d0242238c811407d8eae1f74ad29581015638cc82181d32069018601f9049028e05cc009817d1d1a01f48218475010a3b5c266904d09a201842b29035008e0ff4272851901be55c4719903b00aa55d2042c17d1d1a01f4821847501c205fc819803f2092051c04d8f0f02e604ac07c86f52076015420689052b5e38ccad287550ec20c0c81195b12a5901f60bf9033007e41240a3809b1e1e05cc07984171a720c24800403f81363c3c00984ef02d23d140be817f1d1a04b409f81451dae212401f87690eda410c3a58757010a01f47194085a0663c3c0b98013010a035cad2888d061211b4135900108c610cc0538199001904b600994750dba05a47a2809b1e1e13bc097804902e604b40aa819d2aea06cc06a8e33208600dc262416981363c3c27781e32086026c78780fd008a1da43af814b002651d40d9816928763b5a0f1c4ef0ace2b6a0aac17f0136123409685090136004c40c8fe103de078c828900100a610e48218567008e08f4280412d82fe40cc0be8e8d01363c3c277850902e63b5c07c803f208603cc0aa80811a721b14800828f04f2239a090c09b1e1e04b409084f3209d077eade903b08e2413a0b9c1731efd074e009938082e7004c3a141699e8a3b5c009816904ae3a7c82641559dae0fcc20b84110816412481a903b02660edc23b84ed07ae1f6c3af81138222044c080c2d10019026e0098139033a040476b817b1e8a03ec82780eb01e6095c04d904282030554198902f0202408c0c183a482ab05ec7a281390026055482684cd09aa412481a8181209e0ffc746819d036603ac8218e3308ea10f42b3872a82ab05ec7a281390026055435c950d033a06cc0c08599209e03ac8218e8d20760df47198565087e0fdc395415581fe04e408e410182725d54009cf7f0a7e004c78780c582f614a204dc1811d1a0384044847500230044060408d883212da030c433087e040202fc0fb0ff5004e7bf85610026410c04d8f4501fa017c2bc904f209213bc201951280bf004c2c480c51dae04fc826809b1e8a03f400990430ac2413c24d8e3301d6055481d840d120a018402f84e502e60234ad041739e8a3a3407081b70c8902362069189011a1344130406181d6410c23684751d1a0234ad0953929b2061410b81d3233e44e4ae4405f81fa56f440388090ed61f7c3ab812100c2017c9f984ab1d1a10ccad0415581fa0fdc23884f32b7a201c404876b0fbe0e5c0908e8d00be56d4ad040c5a09a004c2c4812b01363d1407e816902221d943f0875d0ee6004c8218561028e413c141853b0936115c27284f3086610ec7198e8d20764f3481a80eb0812077c35b409b8026410c2248e8d02e6413404d8ed7025603e40aa80c51c65026e0b9809b206a004c268858882e7026c81a8013208615842bc84d5209e412476b84ef080618620aac1732856570a04dd04f0026410c04d83fd0ac2112474680e108ea565a04dc433087a0402009c5610b0615f48279049209a04bc277809b206a0ffc0568f452a26004c3ea843308820406bdd8e328137) (ReplayFast.packedGroup 6 0x13e366800d03220c6c5978b33009e142c0b08b30809f1784341885310aa209c4028737066e25e4141857280470e940118511165e1f9c5fa40438f020e8433797490006003c02183a5009e14441c38ae315da142c2f0831b218e0794832404f8ca62b0c5fa8637054a0d9c2f0831b2899010e006864b06f24e64021804f17ea2fac2f0831b0a161a0c429880512f210945ec40518bf207949c14043842e5884313842d00850096006986d0049013e1a88387001a39942988379092e424c84794750c7e159c25c908d01e21732018c351030d009e3998c8e804b1e041e883a515d25b5c6474023954a0644576402180d60144027805500ce087c0e880990916059c01880210e4a148c36e800f038a124c1a882af1a0e248a010c031181e059c027805503a2122c10f80230042009401380530f3625b400694730cba4e844728923117a0a7c1ad84be80a7026410f805302b2003a029c0310132014c2a98309000610fa029c031181e059c04c81d1043e01940298069130e0034a39849d27420ad4473846711820a7c7fe403181320454027805503a2122c4ca803103ba0264027805503a2122c4b086dd0a3900c610f8099001a1ae4027805503a2122c4b0898702ce019401080690ac200c41ba969d2c060ae423180b51176069c1b388c0822b059c027805503a2122c04c821f00ca00840288069022a25fc00686b902b6158401881db06ea5a74b0183bb057202d41b381a71179056e027805503a2122c04c81dd02b60264220415b813233aa0acc21f001a059c027805503a2122c04c856100620dd4abd4115843e00340b3804f00aa0744245809900a204540ac85610062076c1ba854d244a0eec1b388d482b304544ec821f0132003c1ed8370822b02640e8821f00ce0154027806b0ab219848eb88730fda04540ad800f02b2148c7574159809e015402881d102b213c496f948b12a5056e10f800d0d72059c027805503a2122c04c80650042014403485610062076c1ba960307765a7405a83670572069c4664115a3ae21cc3f6804f00aa01440e8855902b2087c00686b902ce122c04c8065004201a41b885610062076c1ba8eaf2c065a7427880b5057204540d3815b05310dc604c821f00ce01ac0078523087d076e04581678132087c0db81db009e01540e8848b01320dc40018167131a25ec2a9843e82cf1584027805503a2122c04c816712c2127436e8c1682cf013c02a81d10916087c29b8099181e059c228855312ed114604c80030ac21106027805503a2122c36e8492887f074402a804f00a2127421f815886e3087c006837107b71584027805503a2122c04c81dd132a154c4bf437183b6013c02a81d10916026410f83db12c225fc4bd86cf0a6e167c49586a906e20d7c4b588bd121e248a1edc56103a20154027872d06f9076e027805503a2122c04c898712e20df40ed85610aa61cb4184c04f00aa0744245897100a2056404c8053181e11444e0900f0612073c74e83a111e1076e10f81b701331104669872f03a201540118021004a013c0ed80990d8a00141be897083b71b7410f80650936076c1ed80930d19076e0e881da89370744027805509161c7a1edc1d1009e0154c0d848b07b60df44bd43db843e0f6c36288b5099a0d7c85743db87b6003410f41d183a2019403592df051a1302228c98708a225c20e8d2df03a1124e02a80511f6a3c0c7e3851d2509077610f81dd001d01fe32a807e891b441c5e790f4890b19240ef447386a61a8c15086e088cf239c0e7898282cf1a8cbf088670e6e119c4c1816712c1119e285856b13d225b2231c2a111cd11461ea89c0887f176c87242af80ce0194034806b1a0a154c21f8451055e334c4c5445199a6261a157c49d0bc20aba21fcc0f19a6260a157c055009e439c23b8eaa85330154027843f2071087e10f82990792229a10fc46311120d2c14c88a700ce0194034806b043e21ec1bc8881062a0abc2288c0f0742226c2d18344843f118c4448451252e1ef43cf82af181e0e8444d821f06890abe157846388a20a64453806700ca01a4035839f07360ddc1ba88ab068a21ec44097751145114603380652d0a067445782af0532229c60785711136228c1a28191113d0a6614c846308a10a6614c88ab113e59a41c7886f10ee1cd43e6944f110a118c44496b72e4621ec1fc83690761118e44f8299115659a44378735289e221489f8873100a1954319806500420d741a988a110f6494444c820d0c8e016c0e091490bae02d4b96832488a3057c44444418a2e1b1214cc89f1146303c44d829903220d1214cc8a30d46303c44d85e1248621ec3298053009e19bc10b933505320a6c1ce864106a6222214ad47909be137427f86b5052908c63668990837f06fc118856510f910fe7458473208110a615996830025109e1c68387167510862f7836b06a230b220cc31b062a078a209c29d13f51026368861a8803109c5ac43f985420d121f9c9f314de5b5c51a43afa07e0ebc82043d78ace15a482543af8ac640f21d2ce4901c50bee0dd83790b19095e264850282c31b4c2c882c70f6a56348a5855f02c2132421440e384ae1e0407194732e921cc44e78561036e2a5451e81d514d9038e12b80e316fa1e046148a95129244d43e283512c2211641d740e384ae1e0433682fb060e0a3496f914b2256))))) (q (q (q (ReplayFast.packedGroup 6 0x243c51042fb8f960a84165834b10a61e244888a6880a7199c368834505421964ba18213112a28842e58a7110a60de4325802505f61b0c16187890f664c7c53481cd10524d4c2ea805325850d6e398837114e20d6c4f98a6f0e4a0e74b2c871d14421c0c535437186b627cc152863714de223c43288052d6629ac1b8830914e50dc61b484ac86b729bc1ad8a7106e229cc10e8a2106ca0e3c2c043718d460e74b5a8a21289e0c7443188032e020c24535435b86ee0fc210ec21d121e29a431896b5070a0dcc162870914de085429e421d83be29c451a838b06a6160453741df946a19540ef8a672cd2088c4378805043a44fc1a29297054227ccc188e650a9211ea0efd6ad13e610d423d86490a9e077a111c8732cd108761ad8223043a11ea1adc805104e29ac1b8883f079e0dec4f9835b17e2295a1bdc82714d621440e68805295a11ec3f686550c4e295c24e8557307a181425a860d0c1618c414d886f08fa29a489f80bd051e0e141cd8a3524a226cc1a597c714410dc653585d70bb229a410e92c708f50d6e32a849d2495088e32486550cd610942a485130a5a0834110814b10b628d210ec8050caa128c92589f30c96085c10e866b0bfe295c2ab82230d365e0c273421d93e6192c40294ad0bae128c31a87ed0fca09ac32a8a6b262229a4357893b22da2fc452b8557083e087425785de856f14cc251880f0add043e536856114de020c398810f0da2199ca9482b7057a28d4ba183f330da2882087c56114da127453780830e6218d420f865714d61afc2f08677048220dc510810f0a6239944f987810d1228d2087ca6b14da195c53785e1093a18d433b88390fc615840418731000622cc087429583a604dc14a433f952e2a6c40e8a0086631cb42144315870e0c54b974313a79209444e2431186ea0e6215ac5eb054a18c42d381ad05ea0c4c1d687cb100a5bacb2f426184c2286a157c1dd2e92011a0eed7490ac20abc0ee8153147d0abea3997490e4a30b460294730e4a0774520856109ca054a0eec28d0ac25d2415782b5147a28cc0ee83d106131b44a9442b58ac2054a157c15314690636351850b03190a6625e8731220506362a9927481c30a64599806125be0d141578b2d0a6a038459e986d1c922a8459785b31671038614c8b3316760634598850b0d821a8c9818b3b0d464cbc55080e10c222cd48a48b2c853315840c681530689063614c8b3f031a2cf415a86a5001a0ae6163854701950ad614c82bd167d0a6615c829906122cec59c8709031a2cf41988b3b16720f442f0880516761af41888aa12d5a2c7c12082b485732cec59c829907a21784184818d167a2ccc43c8873100a25e4b7486b105722cb214cc30916722cec384818d167a0a64599887910e62014b748b350a8e06343178b3c85331b540c68b3d0a860a62198c87305aa04ea184cb2f031a392459e42b98aa24c7c59a800525d906360c682b5a5be2cb20c6c18d16662cec59c86eb26e614cc251885d0b1e447c1e88893165e21e4c3e8b3e831b2cec0c68709167227442eb85eb166a0ad416a8580831b2cec59c86a3167e145cb8583cf055e11ac1e8818d29562cba0c6c46d16722cec3518b3f055e145cb8583cf08d60f44155838529622a84998825107ca0f7c369922f04aa06240c1818d163e162c35c802129ca137c1a2959d05ce24a403642b58dd605e41b4805b15410abe18d8b3a8533149c1a280cd00190a0e152817284f328ac4b48a3e84d304dc917408b81163d4210cc2192d75014e134815b00a509a633483e284b70284133421f8c4a1c648cc41e5873e5ad20e2c6b906f22eec0e293aa803b0d4c1c482a1003a1f1c1d8401d86a600720eec6330d465ff41ea8823237211ac39a883b1e8e0eacb5941db906e074688f9668838b153439741a78d72180a0c3c2a100250086010833082cf008420d4161804215b20adc02108c102e601080b882b30084310413d804210e2091c021138504560108914820f008446340af804202ba078c0210279006e010801a819b00844d840cb8042240a05ac021067d0266010852081030084479406b804223ba034c02111b9019e01088d280cb008442240558042233a029c02111950146010883c806b008401a404f80420202013c0271aca048a013c25b1df9009618d8a6e8047008c01287312e9215841bd40258f02013c01180e3004a0f44597819117e9009601180e3004a013c0288387004d01465a983bd04d1009e01180e3004a013c01387310ac20142013c67f004d013e01180e305560e141cf83a1009e08a433386d11a220194029805504f2061c5a94055990a22545a640538cce1b442b0805300a9019668886670da22b0c59788210f960b2c5fa404f85560e841cf83850cce1b4401180e3001a0b440278561004a01540298b2f17ea1964b2a82a10726033202ac3a71935014e44a805181862d42027c0230e6100961b5835117ed008e01182ab070a0e7c1d086670da20034c3683a51a220094028804f0f960ec2028caa500622b0a027c8210a222cba012c35106ce2b0a011c72500460092021c74328ea1802011c781001a010c0118e6506f214c4083804f06a200c41c3805300aa17e402884d526a5015680390951f361d0c0c1935f1e3a0c1482e40538bae016c065404f804600340278427167609dc2eb805b0dbd) (ReplayFast.packedGroup 6 0x195c0e880cf0dd602ec11582a508be1d0c49883ae83a3086c39787012612192c5448a010f560a941df81d084371c2402a96690e5e21cc8809641043d07d60e281f515361cbc02a87010c9627f20fac1c5014a033c0fa86eb017610cc25e80a50116086c4fe82239cca0c8420c835720e9086e4998479107107d651f882d13fa24cc42187cd054a28fc1ba834b08320ed20e2c34b03ea07149368a9a838b1c2402a966913fa21bc0e2882d227e078c51f82c1071614120fac0a503ea0c3410d421f8e024c2432580708437010438093090c965b5c03888ad041f20ec401878883eb029410780410e02192c0fa8a4313da51cc14141f580824c241ba81f5126620ec401878924da2a220fac7010c964c240fa89eb0bd61b0c120420f86961c2402a966910e621c440288ad03ea190c10789ed06ea0b6c4f5420f8c86071441682db143507d651c882d00e107760f385dc83b714fc25e4197832e40f20e8c43317965a8c82140a594c2077453281d103ba0294531864b14ca071450f81db30dd07763c081dd068a28cc04586352e82210c3e6838905420c6c1d941dd94660294531808b0866077425e8a592e920e8452b80030a160e1c85f41dd94665b5c24389f0838f54a415e40a58c6a29840e38a6503ba196405283090579077653081f50bd6077452d41f58116298435186352cee19da0eec08b14c21a8caf189f10c6a071c53285d70bc2016c52e8a1f05560e1412a41c78d46195435e89d100aa59a40ef98750bd627c44398a1f1466296c1b9821b2949022e10781dd0932071c532808b086629145309129289e223c1a98a1f13e228cc35c96b5067a47920eec499038e29940458433148a18d4432886310d2201440187cd03ea295c1078a610d46479410f82bd298a0c6c0ea8675076a07741a59214843f052cb7e96532632297452d8a3305561ad419e420f893207d42198a45092a071c5328003261d07d624c81c7086607d42198517148907d65228a65092a177420e81e782f6060c26c41c78156022c24c8a610d46071c52b8433148a1254bf085170a6214a420e817b03a5077e055944e8117126453084990116298a0edc6bd00aa59a44f888710f52200c8ca85d70bd6296c3578751035a4a6c51993b504a220b2045c499086629149368a650a861ac4045810d03b6287c35380552cd20c744f88871105a2eec3d48a3306964a0a0edca65148a5ab40e8c0b913e1071e363849908662914055966910e621c49468803289e287c02a89f10a7e1c2453086b9293211744878a5a8157074442e40a394f6155c530405580aa0da4152838f03b60ec202ac1c703ea071c02a80470c6e0a94363855500fe127424a821f01460d1405596f902be2914bdc8a6281575be40558a32814708ac384826b0e5e0a0a02ac6c70c6e08ac0ef81e7068a0a0c1c8820f2f0a094443987950f3e057c02a9233020e032c1a580a2843f07443e24201a23e588a0fac0b914dd076e32a87c70f8a1cd488f8aff265d071e0fa81db0bae02e40e38a61274e2a320e3c6552cd221cc43b87cd0f3e02e41158709015628fc0e382b1058a5e0c1a241f58456195437381e7068a0acc1c88223041e18dc152879f100a09f4925846f08ea366c8d041e7861e077e05c865505ee28fa0edc637054a076c19240bb800229f205cc637054a1af405c838f040102e62f581df095a0d2c1a780bb18ba28e425681df0bc217ac2eb822b06960d8405d80b9050502ee0ef85eb0e1202ec39740b987360a1cb4e92f3017228945138643264102ee12885ab0175077e152822b0e121ca4141801303be0e3c18d965d073641aa0efc22b045212b205dc0bb147210d42428a4a81770a9405d9639144902ee35e865515565734324838514964724439880524420a3452d40418e4a094454b80bb14020a94b5480410e4a0c6c54d40bb95360fc41bb8cde80832a6c54b95a7065602ec0ef870714022aac18983752b9a0c4432483c7070a2a2452a85eb105e0ad40d6823500820bd434f811b2a76082471841df953628bc3588a970176280419f82a506c22a2432182db0f920b2c1878344817b4b7c52a40b583aa29ea012ca6d004a139c51a8a7106a60d6c11c4025804a29b42738a73090e0fca012c4e714e629b453383f3004a07d42158a6714da295c2738a7307e600948bb810f08f5014e32a8a3500a6077c10e8a7106ba27ca029ca3514420e2c1a6869c804b0d143848a6f004a0bec510837900a64c7c23d4053868a1c2401282fb144202d451a838904261ba415086590c6a60c4029883714d61e642ca848303ce1cec1e780bd18a6295a05ac3792742192c10f85b701690bee384802505421964ba18a3506ee0644b6f8a6b14d2199c17d91c1100a60c423d842306e108e6319883710ba513ca4092ab144229a411c89f300b645242eb847b0a665bbc1b6423990ba4aac5348633290220dc3c782a5042208e40d6914708f614cc499836d94ce0a3452b435ba26a4a5c4f98a6f004b29c453986a306f6218c55e880306b628d401294c505860e1c36197010bae0c2cb668a6a86b729c41bd886310061a8c01287892e0229a4535890f0da2288417f82bd06b60db21bdc633289e55a4510834b06a628d4383890f2e9629a4b2a834486e30e7c1a180b885f70a843e582cb10a61e24534886505f629c41a9944f146a)) (q (ReplayFast.packedGroup 6 0x42840868031002609cc06c80bf002a1d541fd8761216604f40b3820320be0034a168fe88063081460f905f0602402200ac0391d3202240f0804d018200c43aa80150e8204c482f8209040a07ec85980b107ba4022055c17b1e9e004427c90a109ca42c485383f708e2060474c88f7072e426440495bd099242ba008c139024e05ec7a780ab1c8a021c07f8ee3089603dc858818103060d0c74c80d7002102ce858846d08ee0cd48504011800200942a98010815703ac09c819c814b05ec7a740a38752004a00dc405080642cc00d90aa81430edc1fa83c081371b4c917408b88a6568201ad567092200d203fc57d036500d627881ea806311dc04d4023ae92008c5b280310f020382018ca7b00020034ba483872dae030c554986d16d1008e01180310f0230341c48001001a1b4c4a482c30f762af401a89cf0636132c36188a50b460c2c667811f198a07341bc8e650a06095cb6d851b099a0bf40b34035ae922bf4bae94b3139d00c6000836b06a2022c3388c0c8047000400686b92e921b4c018802306960dac1b3808b0ce22b1c53d864b03220f442c8866708120b2416381bb07ca00d40ad807e81170d2c000800d18224cec580402380020034018808b00460a843c080a101462b1c3988e6514f60b2c3e58551100a48845ee40a38cce0e3415086d310420552050c12d07a1022e1509749266202ccbb3801307a20e14159827704c6175c02d8c0880ff024413340318062000605d800114f201fc51b808b01420d140718007149253ac0fe40a181165d24533807f146e02d405d408b83ee01fe53c8001017629ec35187310636022c4fa807f14460bfca2781df068a218c53f8803073a5c0438e8a7681170c6c05d86a314f20154b3c94b114fe182453b407f80fe0d1453d831b14f25ad44878385073a29d43c98a7e80ff29ec53c80bb04d6595403f890f14e901fe53c89f500021cc4141405389960d12003c1c50096029432b808b0c6a001c54e8a990d7a0154b3489ff10e621c440287a9157a22b433b867d150e175c2f985f1055235c402d81ad145a5abc35382bf071e4ec416982de800f043c0e2804b014a195c31a8007014227f4029807f03c61aac0f78a7b0a7e11fc10a94df0696041c1ac407f800e02844fe91ef021e001c05280a30d9201fc53d40a38a7e28fc0e28529044e052c210899a80a710cc051805324be479429f847f0c3a18ac218814b02be032c1138a3f036a266c1a5955e81430154087407f8cae155ca4682b6800f029408780ab014201fc003847f017227d2055c5570a661712050c07f021e029432b808b000e028405580b913f102ae35e86350bc260bc41b911f091d028635c82d10daa4e3c1948261161e093c253400780fe043c35180a50cae022c31a8433014221cc43788050e6a19f489492d7069614c4bcf8107000e129c2ac8233045a345c41840a1814a1acc43c91d700a6299a03fc10f014a022c03f86a3045607bc050821d23ae21cc40288ad09d2175c02d8a75061a479c51c40a181420d2c351822b03de10cc35c812303da14fc28b925f23ca591c06584db0c3a20a411f8218814302ac894407f821e029432b8635014211fc03f80532b9d0286052810f0d4608ac0f781df144501fe1a5810f0d7a029420f8657011618d423f80530d6601fc439829b0fca201445684e90bae077c2198a25061a1ad432381bd1052286c2ef80a10291043e0258a9b0d46029432b808b0c6a043cb3b96ee821f2a6c35195e31402175c2f58a890d6a191c02d8a2f289e0d9416d886280a702942ac91e502be014a025c1c502f261f408781c502f2022c0528433097a012cc3d8a7a80971b4c27281c70176224453b804b038214c41e785292fda5eda0e3c6d30c6a0794284851903ce16542f086bf2dde20ec41b880309d61b6c35086a70c5a28b438397cb038d079e32b8635151e14cc9b988650fca2014a948443115a19f41a283bf15020a7c35a8a0f13f1079636986352e16140c1e781c10da654a40f2834483831afc0e041e5951e4dcc3c081e710ba0f446b497ca821f10cc0bc84bd038a029420f808b00060794c3e821b021e299a10dc21b0aa6011a10dc31721f2142c53b41e5886605e40e280a5011629bc53d8553053105e604580a5038a05e42dc856104360d1419d86350b2a2b2c41b97cb0fd220e439a883b100646e41508709083e195c3728711289e0c8c0f285e10d7e1a8c19b97fd0b7e531c27583d304ea04d423e850f0aba1d1c3fc41e5947e27f40f281e28437022c05281c502f216e42b084330cde51cca9497490742094434986bb000608ec26d84df2a1a1e04157802507aa070421083bb070e497c1c090b70c3a44ec49041c18c6a178419b880b2ddd05e63c0856102f2070415e8309151a2a3c0f4c3870185070632b81c1151a11cc54741c18da2199c15583850542084c374841f0cae18d491085cb107220dc3de87e306461e642c9861304f607a41a58629045207343239353038217541df83b90b1a11140ad825a82f3158432b8a41147e0abc1e886a3068a1b4415086e102f2033492f41f5ae920af20e2c1c50791074602a89fc838b1ac42a386eb014a195c0458433038a12f405d81f503a2033c10d822303a2033c37580bb0fe60efc3d5821f00e21bec26f845f225e1d0c48b817f05e208d615596728437) (q (ReplayFast.packedGroup 6 0x3d82058c6b901da1cf412682f105d24ce4b518011068e4aeca0140ad807602b405582ef0dc63d82056c03b006e389c17780aa814b0294055c00d0001029601d803d000202947f784d51fea01344d4853925be252a052c0a505e2552419640a5806e00ec0098e27014a38fa053c36f0001029617883ab002102860068034805341fc0149086813b3e847d185651f3d023e3938010811b0e5416186c91309021e0c4802c80ff59a43d09480806b01f40f1842b006a28bc8de881680fb021c514403583c628a401a8001051a021a01ac035000601f451085610a161cc403f808c810f001c043408d8832022e190907c80ff00d451085531c92287a03eca2928e64cc41a28a270322078a03dcf351ad6441a01ac07b000200d40418a2880f728a417280070a82287201ac2e50da61c240458001006a09a41288a2d1452145c03e82950c3e137451283bf00f601fc30b408ba6ba0b949078a1d000e28a2043d2df143901fe3148a1a80fb078c2eb85eb0bc22894513807d068a01fc50d96d713d64b1c10b8647143a03d4003407d8bae28bc0f185e1144e1b4433385d10bd601f4512407f945e078c2f09397144d01f620c81e304d650d48e28a2d0d464cb46b889ea80f701ec0f18345041e18c40f185eb2d3d01ee3188a2f03c60e74110866f0f12214c413880500f6289c2df96952d6501ee9cb8a2e80eb294c0038a9480cb001c529405f8566029a02ec2b3002601461a283f90825013635c93368093055c20040358e4a0272011c023008d00ce00384a4805b145c0e94015996604040b84011803642ac008886b1e3e005477180f9025601143b4875f2c1e0404088401b9f3a00b48588583214e004478f80151dc600cc3ae8767109213cc850840d006a42c40088f1f0eba1dcc08a81e100363d3c22b81511d320e1c0c2909680371d7493c876300223c7c00a8ee3025600e4024817d02fe3a6484b80db2bfa48d4139801b205d00d60088f1f002a3b8c019875d0ece2124272826d005900ce0088f1f002a3b8c07c812b022500b60088f1f216200547718f9d028e00cc006802d196500ce0a380111e3e42c400a8ee305a205c4016c4e509e642842068522802f0fdc1cb40159f3a0134853813f2be63e7402690a7002e3d3c48b8015002215842c1886b02fe425c0db8025129a5a741a2839114e5005e0088f1f01fa3e7402690a701e6005c16780111e3e01f48554017802e42ac7ce804d157e429a00bcf9d009a429c00b807f215d005e3b48775002e3a64016909907fe00cc0088f1f0ac2017a019c7870eea013485380331c8a5684074843301424282019c0111e3e03f40438032805b004478f80fd009a429c0458e45010e00b4857803382da053a016c04d214e10447ce857d089e57a200bc0111e3e03f47ce804d214e03cc09f80890066017406b80d91c8a40bc0328017213210442299591009e4f4c03d802d00b60f3200bc04d214e3e7409f806521661da40088f1f002e402401a90a108160144182905e806b16ec01a40179f3a013485380f3027e004478f8049183e07e420590a1076e00d400b85b9033e076414482810a3e0d22019c08900223c7c097876d0eae1da407e8f9d009a429c079813f009255841358075205e019485993c31fd207fc027841108164264850803d076e00d401980170b7240240cf81d880eb004478f812f0eae3e7402690a701e604fc024957f20120234859840703e64f0cab182651fd242645598e44809b3e7403a804d1e9e03540728e99011e42ac0088f1f01fa42c4435847522b20112047cf9d00ea03ac72280e51d3201347a790b108ea51bc3a640759f3a04fc03a8105009a14a203ec86b008901d67ce813f28e242ac20180111e3e01347a7805f815a42c2026c04d215e42c42b28f9d092a0054023817d0b12066c74c84d121320ff406f80931c89013600a84cd215601340238567216101360088f1f1f3a1334855812f09aa4264224854b216221ac74c97bb00ea391200acf9d00be013400a89170d72136c1798e4500223c7c855812f213213940be90b11d3201f403ac0d70ace11d403a405f809a426400a90ab07fe004478f8f4f216202b400a90ab21623e742b0856700bd01f603f90a6802b3e7403e8f4f002a05f474c4015899a42bc02690990a2e01f47a780a5214e10ec1fe8f9d122e42c4272847501be55c472290a1011e0052052c1b31f3901f60a58d0080bf06cc853404d89a213540088031a296074a00ac4f72c8e0082008cf9d216200c4853801108ea060474c4011809a05ec7a780ff002242ac01890a7080642c42b3801509ca060474c80db27e61d543ad87cf0ffa1f0cade90af09ae541426a90990a1e56ac09a90a120be0b8c2cc404d9dc601340bd8f4f089603ac1f3404d8022005427290ab0062429c20190b10ace3b8c0bd805f1e9d00c6018804d036500c600a817b1e9e013400890ab1dc60a4c09980fb00fa0294088876102f63d3c0c080311d31029674f844a80fb52bc7a7404d814a15f4a57401582f63d3c00890ab03023a64044950d1dc60054026844b0c7e14ba026cee301f642ac09980892b8e0442018c08900f900567a78ee301f642bc0b295c70fa50046008857901890046055841711b205ec7a7801109f2139409c90b10302060c74c9097016600546808ee2802b3a6404480f3082e) (ReplayFast.packedGroup 6 0x151c88a83c902ee136c0bf861d05e208d45b040adaf72574c12940abb0da003204ec00d30da02ac24a8781001a392400f92df2666151c88a89db019a1c5c1c3809c81570034724801f25be4ccc2a3911507925e7c25e80cd016e117c38b86d305da0a5ca3382bb037d01360068547009902a65f2808b815231b2042c9db069e173c0568ad5093a2b72038c0ab1fa90136026801f0e5d012e29b86f2804f03043c0831d004e0304168800d010a28f402580250006142c7248a330aa6022a025c02705a2003451e831d01821a9cba480e1054219640258a3303621a6415f86c3071a531c8fc860d1359012eba480e1001a11b49078070804f012c042832b05a2003401391270049009e013835504220b04426913f2ff60cca025c31d004e585c168800d03ea0302013c2d1001a007c000834d063a0b0406082d1001a1a9c00f804b0c960314360850b224e21344258857227e1e9c3d687cd2ada0d141d0821706420e1c0619295062a419408f81cd28be009a062c31d05820cac06082d1001a1a9c0129749068a0e243d2956d002a1eec55e88a4809700341d292df13de012c4fd40c3870e2292060c91b010a0b440068cdf0a8e392435882d1001a1af40c98a330aae1acc4388803224e44942738509241e0a52042c2d1001a021205cc72f1f19021600f800080e3024400382ac807b00ac012401f9342007c28a801f00790156159818680830f241ba800c803f479c00f85610182010200fc01f018a01c44e7808503a1007e03889cf003e030c1ba800d00a9007e00f80c3010a01c45678375001a27f200fc0c3069601c44e7865529a21504038808501ae042c06186fb041a17fc12889cf003e02e456f8aed07160cac36480cb239621cc4378805227e178c2eb91c5037200344a340d780e2273c061801f0696195406b94d10caa18343c1883729e619e206bc071139e030c05c86fb0696021406b820d0bf61e0c56f86350caa20dc33e85ff1a19035e03889cf018602e40428adf0c6a0e2c1a5978b051a2bb205cc38b069619542d8401f8716030c1a58071139e195405c85a10172021403889cf003e030c37d834b0caa0944a688783119208342fd8837029617fc33e91551a1902e60428071139e0a9408580c30df60d2c32a82510056534457b820d0c2a17fc5768a93162219ac289842515be02e400340c380e2273c04281d104a21584015810702a502e61a894af119102460038a50810b01c41288e65139e02141bb800d0d9219549ff8278810b0944912407184a20244912807104a2024405c8085020e2b32038c2510122489412880910b5602e403880d7071e030a06bc251012216ac05c80710d7a0e3c0d3813a81230244b5680b904a21bec555808513da03162b080c081231bdc12880c50716035c0b4809081af5fcc062c00d0dee02e412880c5147a20b44fd40c5801a1bec37b834b01720944062882d13d61064b34838f10e21e4c16d8070818b003437d86f7069602e4062809115690316b348871071e0c743c982db1471030e5a385c10f2502e604280b901860d2c22c80c48187030c06ac251020d0316183895c818702e4032856101820a2a05cc0b909590306015815281730d9c05c40bb8e520194398409b8096294201cd64f19f500c61148038805b2a5454b84b3095100ae015802d0a2e14fcb23914b28421404aee8588805b00b401582510b0a00c2016c02b090209448a5802c8057150429f8527229614a4905862303124d64015853f0a52149c0bd861d0196591c8a581250a82003406686d52bb2107435c84db13c224840dc831f30c5008627f83e12256057401040498092004a048d6ad014102160b180658e4a1e040428065139e15840438a9505860e1c18d86c306a2054cba4809b16fa047c3d892a4810f273c036c3532f450196042878104a21c9404380bb00da038c2b081e925be0192043c0bb0f02094439280e300da012c96f8a50810b1e0412887250ac2021451e81530a2e01b2042c0bb00da038c02581c880db038c2b0800d02a61ae4369809b2e1618b426f84db233e49841ef8067010a0aac3338183010e01b4048841c817f0b1c25d81b505ea07ec34f4091a88a024205dc517000502d6175936d0355021635c808481671ae4170850c816307cc3a040ad89462932019c207000100ae019802b051502ae0f9803701ba089444640a78a6e4cac42f8236814b15542858c0a806700cc145403b80ba0514190935f2a760b140fd803a807b14fc026403bacce0e6c0be828e80730e04008402b800e295200cc039007600f400c8ed3014a16b4963802a814b02ac01c803b007a3b4c01b8e07132e029c0e180a4814f02ac483927f1352029c2d440ab806e00e401e8e0700320004015845b009a26a41e5899706d616a2015c02b014b252c01c803b007a3b4c01b8e07003226749c0825d1dd610542d682030bda12645b085fd12c619a4123402b806e00e401e8e07003200ec769824d270203b48ce95072d4600ac22d921727bd00f601b803b0156389c05882f1002200f44618367000100f601d80370156389c05882f105d202b401e80a525de4e844cb89a92b9614c4000954b028102c601d80370156389c05680a5120e02c4125801106c60002058c03b006e02ac713803d1c9e02b40e584d1086e29ea055c0ab015a029401d80b12a96)))) (q (q (ReplayFast.packedGroup 6 0x3642b0830700ca00e4ba480c304260e9406286650da60cac00681610296040440d87bd0f3e209c08580b7039e08c423b827e80730c1c195803880cb019404e87810181027604e80a780d6036204ec06500a2003406c405182be1c248f7972300a1019603280398072273a032c3a5018a02f406b809d00ca51cc99880c3162e02da04ec3a5018a02f406b80eb0aa6001c08a80c312921efc39b92df0156044cc07409b915e001a046c53f0119024605d8140811b113c573408b82221a8c1e886c319962734bbe403ba6be00ecba7857903f60c8425d80ca807700ec015974e80775d3c2c2826d0076001a042c0a106be040a03fc035002101f612582f880eb14dc046406b8ac200ac0db40498176012428582a280b700d49314053801a001a01ec085002100d601e836506d600d48f7803d0696041c029810f06d20dac01e8365006a1e0450085310b4a1aec02d836b06d227cc2aa89fd0d462044995405b86d60da496f8489007a0d9401a83530e0e1e0450086b9271e0e3c4fc91ff13f9014e29f803d0696041a01ec36b000d00960a9800780a600f4032800700fa036c052802b004a4cc406e9473162e0d1201ec00700fa036c02980ed014a000402d8035013604b418e806b004a00f4ba48345109e168c3dd812901b901ae096855329cd016e003807d00a6016c01286d30d7214342f28109058e01ac2a2807480b70004029800701da01f406d807f0a16154c02d80dd01764cc202dc6c11152027402d85d710da13d441386872e8901fe029803100ca001c07180ed014a52cc14e83450742024203ec3a500a7001c095403d870a0e240a14007800e00f405280530176337c96e807e80a7001c18680a4800f037c01e8217014a0d4c0038a9b00a6273cb34886f0e6a4aac5428647229217fc03e4007807a001c000808780ca51ca03fc1d5004900f60038001007a001c000807f00ca0d1405284e5074a4cc408b407f814a20d40528353068a0294109866329a1001e043800700e702ec04140078c66037c0528353003a0d1496f80070716160403f85330115001e2b08a5500e6001c9d9842b099e218c5448803014e2a444498025045e2a6a043c0870149045e0ea865081bf02ec0184091ae0e009407a8091000202941d280df2126154c06d81d514c1037e1c380a581be0294146800081bf037c51880071479037e0528541000102960528a43074a28fc51980a51486045c06f86a325be28c431e93730a6606344328863004a1f9440186d3308a0efc9ca82610a1218b4168846909b5029651e8a3f028a037c05284a30a66111a0a2d2df014104e61a980a0814b001c052889309cd0296003828d000214cc0524053806a02ec04d81390021007e00f87810176014a0a1d7070689007e4e78531152e0a2c186815f060e476c00f405381b228f44e7828b28e6014a046c35f011904f67e7816f1e850486190841901763e32024c0bb0091029e2ec897923a206ba050cbe502422f7c18d80a717d202841c79763146104865f280a102422b040538be906d212b45f14121824202840538be900b6175c4e88be28243029c5f480a10d461b245c28be30c661954090813d264d0486053838f17d104661648118814f28c405080a700562f7429b974901c22f941c68120814f050c1d28bd9014211ec5f28bdd0aa6029c51841438ac2054c518413d86de28c209dc24b034503fe07f8172827304b41b280de81d30b0c05e402d86d60d44074401f803e00b201cc01f007104c600f8900811f007c0474075803e01d2097c01f066104b600f86288257007c1244127803e1082092c01f2c9d040e00f810281cf007c073411f803e0b5a08ac01f1985044e00f82588223007c121410f803e2c02086c01f0c7501ce00f80728217007cc3e4105803e61fa080c01f2c2103fe00f8b188177007c05d40f9803e1cb207ac01f070103ce00f8c7a81db007c54c40eb803e333a074c01f1809038e00f89fe81bf007c52040dd803e2a3a06dc01f14c5036600f8a9481af007c65a40c5803e325a061c01f16f9030600f8cfa817b007c61440b7803e33b2056c01f187902ae00f8c668143007c5f3409d803e2a1a04dc01f06fd005e27880168123007c1144017802e32340ba4085803e0e0a02cc12f00b100c600f803080bf007c006803506fe00443148aac80a3007c396805e809b0cbc37c404985660122020c0fb254e0442013c38f152d007e00f80270e126002013c01f004e008c0138041003e01346094041803e0104000404d803e009c1958454804f013401380bd009a009c7248007152d009e0138e49003e00ce96f84bc804f01443c08e49003e1ac496f8547079200cc22f8fbf00fa033c0138a5f0142154c39c862d004901f604889ce80a301443c08e4900fa009c51f89cf194a026c1a291770159014602893a128e60172028c0b7003e1d0ca3a86b90f023924c368931010a0f2437e80cb2c8e0b1c316802507d202741d0818300a10276498852902f605f46aa805180a2065a026c00d009a027405b80c10155021600f874328ea1e0472480ad1262021406181a507425d246aa82ab0d1e0fbc0be81810a521bf41dd40c3818614c437e902d2055030e1eb90450aca411a060c01f28ea39240a140b78d72007ca3b82b90c5902ae04e81dd013a02ac056801f0e8651d400686b9225e) (q (ReplayFast.packedGroup 6 0xe05d801d00060024326800b1f85002600484d30a5d002605d801d0022062c00a801b0c9a3e9c00482d4803702ec00d4015802202ec068801b01760074019864c802302ec00d801500223f2200ac003003a02ec00d864d002a014c0c4950d1f4e5d9c02e802109fa2fc416a40118006007405d801b0c9a0054af88525003e51cc008401f8006007432684d500a6065401393531e0e387c02e83a304d6189c8b08981081603c4263801300f201c473c401581763b4400f84e500460054783402380a602ec00d8003003a1ae432695f11f92007c04c8ed1026639e470f8037081e00bc2a284bd09c211b40108b0d011a569427e831f00261d542cb80b11fa9007e05d801b003a19347e48ed11fa6007c78395a325be260200fc4ef0029006e00184cd0036000c005868d1f86001496f81a08037000c00595f11f85004604182d50dd900261d2809480070044001801d001e008c01e8005021e023a001c0030036007c004400380061cba00fd46b244603ba008c0110036003435c8009003a008c01e84df0e5e5744afc8027023601dc009832700dd006e004801b02be007200dc0110122001400f8047052219ec00d401181761132004c01101760022008c05b017604f4008405b80c20034032837301760074a35805b0899019601396c480c302ec232405f8916009202ec54503b5016e002867a80ab000400983a90785007e067872e803b008c53d811104e2193c53d86a325be0284308885d223e59a4000401b8c9a1334a35400b8036002c01d84cd28ee016c02a400b8036132401d801d0a4a13340ae815f02fe05f40bd947729de014c057874301f2002c026401b8036151400e80f9003e01740af84c91f62387c21e80a102c602a202ec01f003a03e47a18007099a4a8a00fc545003a007c00e801b0a8a057ca128007052e00042518005010a023a00fc0f90a5e568400f8093031e033427d82968037151400e801b00ba001c26684c914f61424298800d008e048c08880650a5e0574057806102220dac02f4065800e003429280cd125a13ecb79406193d2000202fc08b05860f4202ec05b008d006ea3b801b00b70014000401b8076133402a852514f646f400d811080ab001c0ac800c804b2fac079807518f9007696f83a50002008c251849d015a1e04012801c806b275c0b582d8800f001c01a809b073600f402e4035806a0114397403f807e123479584ef21dd007e00f805280a301f49854045a3ca01ac0af800680573d4c0158012803f00f400f40418e5e0df46888012807b22bc8f78041026e0c8420c803d06560034028805502fe04fc08e80f701763d347498f13011205343bb87790ed61d5c1ec9079157e41fc277804480ab01443c091ef008204dc1908419031e02e4a7e80bb068101060208051830a017a020c051007a01548f7832108320cac020805b00bf47bc090405b8306017c02d8e611d2639a42c283191d21017e7798ebf1e9a161418c8f4a80b7016c2c2858700be0f643a9877502a1017e8398edb06323c4202dc0891dbe3c4c07d814d0eee1de43b5875710920f6427284ef20f2563c83f40418f020cac07c8f4d1dbe3a4c0448f8d030612c40204055a3de04340914051a3de0032024c4b9013d00f605d91ef0642106484340038f02000c3698527019a014a01ac781000d00ae4e98000803f007c01e40278092014401583a323ce1cbc02a80270069015601380e080570e6c0248055073601442b0802b036e029202ac72f00610146024832b0062001c035872e803b028400e8b4080931e0406f403f879e2f3c967848c8073100c2039104806b22bc3c08061006a00e403f80f901aa01fa01cc06123de00e201ac78106e600d405d8428806b0dcc01a8039817603fa01ac001070a0d14590820110b9009e1358054804b021c08a401f823e04c200dc035011d000696f80250036011c4e7801b0072000400f806d1801007e02d88631006000401c8027004a273c351801b0ffe007c07c80490a66063401f8b7318560144895401f800200941d28007022a007a02dc0010072009c4e786a326e604e437740518a161554254830300f501260cc89ce807f273c64c830d17e5007e01c8027139e00fc032801f05ba028201fc039004e006c60082dd16b1007e01c8027139e01940c682dd17e5000600080250f0203e419583070072273c351801b003e01249ba8428800344b43c08025139e47bc0068000804f00944e786c300721a8c00d863d013a4b7c23d802706561e04896830700a2616a013d2df007218f400d847b139e07540504025a3ce158400d8024803f057c3c0972324160034013801e800300e45278a970002246452f401b807e1e0401f86d3005600e405d869122d25e9cb4892dd2662016c1c2817f003e017c281850706d6006c1f580b30415016ebb381892d2100fe01c8035007e273c2508338807f00ac01c815f115e0c3c01f838500b6273a04ec03925be1a02032c039169e06345a440518072213439a805119a24b6463440519096447c42687350072174c8eb92d9187100fe09796b7007d00e606c80a7001a00e40608051024a273a01cc0650d7200e43c086d32e92179431680bd01d2166c06181010296057416391b50f7a209c04e86670ae902760618065016e470c0e7823120160f3cbf6403980ca00e401580ea8073) (ReplayFast.packedGroup 4 0x3cd475a91070b7a0fb400b823d21e900562aa855704de0092007c72f0026000cba78009001600c400e800f05aa00541d48028802b517c95a80e500ad003e00187430012002c3978031003a00341e190c50d0a4e9402184a3093a51dc8a488930351002e01e80271115002600686b9000605f4004803d058a002ca3b94ef018e034c002969d0081002e0018009007a574c397817d005e05fc0bd800d001629ec00c800f09ca0ca4021974f0e8610dc49880c9002601541e282a7012e016483c400b801200f4001817f0e5e1a14ba78743005224c405140098006002ca3a80088017000c0be817f02f600343979477007653bc00280310e86517c02b80bf05aa075c37c4009803a000c0be817b0e5e002c004837d0023140401f805e80170074001817d02fe05ec006872f011e049cba78105059a00b49f5930b05ea04fca108e41050a0132004c00302f600243979423077210bc00e974f0052003435c80f50e86002c17384e08017003435c850d00065d3c0be817f0e5e149c00582f9027e1354142804f26a601e402a400b848a04ec2e4867280130074001817d127a05fc00686b90e5e5be4a8a94630c4a19a400483e107721b5cb3f80b30bf2015401440098006518c0ae817f001a1cbc0408067016a00a402180548007000c01e8027115d))) (q (ReplayFast.packedGroup 2 0x44a3b945f000a0464047825f017e526c024803500c64632008c003001e0614004800b07461cbc01896f9005e060c00994752e9e00740148017002a041407382a90c66012c43288050032175c021983d22e6171c0084019802607c40158097078a00e42fb813509de03f488292eb0db2277200bc72f2206) (q (ReplayFast.packedGroup 1 0x72001c003000a4b7c36540058012002c006872f000600c4ba78005050a04fc0348050800b000ca3a800900161cbc018800d001e06140c183a3042e) (ReplayFast.packedGroup 0 0x700020114001878100e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36180 : (runProg 6 (evenMask 217) (s36180,get4 s36180 0) p36180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h32 h64 h78 h79 h91 h96 h106 h109 h111 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s36180 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R Z7577 u64 64),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R Z4767 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z5555 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6740,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3986 u78 78),(R Z7727 u111 111),(R u68 Z174 68)⟩,⟨Z1156,(R Z4889 u78 78),Z1156,Z1156⟩,⟨Z2009,(R Z5734 u120 120),Z2009,Z2009⟩,⟨(R Z2885 u64 64),Z6964,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4266,(R Z7839 u64 64),(R u65 Z418 65)⟩,⟨(R u27 Z1346 27),Z5176,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R Z2237 u105 105) u111 111),Z5958,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R Z3205 u125 125),(R Z7198 u16 16),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u79 Z736 79),Z4598,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5310 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2497,Z6394,Z2497,Z2497⟩,⟨Z3491,(R Z7434 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,Z7641,(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),(R Z4790 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R Z5578 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6795,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,(R (R Z4038 u78 78) u124 124),(R Z7753 u64 64),Z228⟩,⟨(R u32 Z1191 32),Z5059,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2040,Z5797,Z2040,Z2040⟩,⟨Z2946,Z7009,Z2946,Z2946⟩⟩,⟨⟨(R Z515 u15 15),Z4378,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5196,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u106 Z2281 106),Z6034,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7258,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4660 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1599 79),Z5361,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2575,Z6494,Z2575,Z2575⟩,⟨Z3543,(R Z7457 u16 16),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3831,(R Z7675 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,(R Z4824 u78 78),Z1104,Z1104⟩,⟨Z1942,Z5673,Z1942,Z1942⟩,⟨(R u53 Z2763 53),Z6839,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4156,Z7783,(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),Z5103,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R Z5839 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3002 57),(R Z7067 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4416,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u125 125),Z5247,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2376 109),Z6138,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3353,(R Z7305 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z908,(R Z4696 u120 120),Z908,Z908⟩,⟨(R Z1734 u42 42),Z5403,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,Z6614,Z2639,Z2639⟩,⟨Z3596,(R Z7477 u16 16),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,Z7698,(R u4 Z156 4)⟩,⟨Z1124,(R (R Z4856 u78 78) u124 124),Z1124,Z1124⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨(R u53 Z2820 53),Z6890,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4210,(R Z7814 u64 64),(R u4 Z353 4)⟩,⟨Z1315,Z5136,Z1315,Z1315⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z5857 u120 120) u124 124),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3077 u64 64),Z7131,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4520,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1511 32),Z5292,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2454,(R Z6310 u16 16),Z2454,Z2454⟩,⟨Z3415,(R (R Z7410 u16 16) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z970,(R Z4727 u124 124),Z970,Z970⟩,⟨Z1802,Z5527,Z1802,Z1802⟩,⟨Z2671,(R Z6678 u111 111),Z2671,Z2671⟩,⟨Z3651,(R Z7511 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R Z7596 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R Z4773 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5566,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),(R Z6749 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3996 u78 78),(R Z7732 u64 64),(R u1 Z186 1)⟩,⟨Z1162,(R Z4893 u78 78),Z1162,Z1162⟩,⟨(R Z2024 u111 111),(R Z5739 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2918 57),Z6976,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4286,(R Z7848 u64 64),(R u65 Z430 65)⟩,⟨(R u27 Z1358 27),(R Z5180 u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z743 79),(R Z4610 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1555 32),Z5331,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2501 u111 111),Z6414,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3505,(R (R Z7441 u16 16) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3791,Z7646,(R u65 Z28 65)⟩,⟨Z1070,(R (R Z4795 u78 78) u120 120),Z1070,Z1070⟩,⟨(R u117 Z1909 117),(R Z5582 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z6808,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z251,(R Z4046 u78 78),(R Z7760 u111 111),Z251⟩,⟨(R u32 Z1202 32),Z5066,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2050,Z5806,Z2050,Z2050⟩,⟨(R u57 Z2951 57),(R Z7021 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,Z4398,Z546,Z546⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5205 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z6054,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7275 u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4665,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1611 32),(R Z5369 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,Z6526,Z2585,Z2585⟩,⟨Z3566,(R Z7461 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R Z7681 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1110,(R Z4842 u78 78),Z1110,Z1110⟩,⟨Z1954,(R Z5677 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2787 117),(R Z6855 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4168,(R Z7790 u64 64),(R u79 Z315 79)⟩,⟨(R u121 Z1271 121),Z5109,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2173 106),Z5845,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7076 u16 16),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4478,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1499 u125 125),(R Z5254 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2382 109),Z6202,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩,⟨⟨Z915,Z4704,Z915,Z915⟩,⟨(R u106 Z1752 106),(R Z5408 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2656,Z6630,Z2656,Z2656⟩,⟨Z3616,(R (R Z7482 u16 16) u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R Z7702 u111 111),(R u68 Z162 68)⟩,⟨Z1128,(R Z4870 u78 78),Z1128,Z1128⟩,⟨Z1975,(R Z5704 u120 120),Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6906,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4226,(R Z7822 u64 64),(R u68 Z367 68)⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨Z2191,(R Z5861 u124 124),Z2191,Z2191⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7160 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z659,Z4530,Z659,Z659⟩,⟨(R u32 Z1515 32),Z5296,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2465,(R Z6325 u16 16),Z2465,Z2465⟩,⟨Z3424,(R Z7414 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z980 4),(R Z4751 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5531,Z1813,Z1813⟩,⟨Z2675,Z6694,Z2675,Z2675⟩,⟨Z3680,(R Z7530 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z7620 u111 111),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z4779 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z5570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R Z6782 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4021 u78 78),Z7737,(R u65 Z207 65)⟩,⟨Z1177,(R Z4897 u78 78),Z1177,Z1177⟩,⟨(R Z2028 u111 111),Z5745,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2929 57),Z6987,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4302 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u27 Z1367 27),(R Z5184 u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2266 u42 42),Z5994,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3235 u64 64),Z7242,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4618,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u32 Z1562 32),(R Z5337 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2505 u111 111),(R Z6446 u64 64),(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3528,(R Z7446 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R Z7657 u111 111),(R u65 Z32 65)⟩,⟨Z1088,(R Z4814 u78 78),Z1088,Z1088⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5586,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2754 53),Z6827,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z270,Z4126,(R (R Z7767 u64 64) u111 111),Z270⟩,⟨(R Z1229 u96 96),Z5071,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2057,Z5810,Z2057,Z2057⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7030 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4403,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,Z5226,Z1471,Z1471⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7286 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z885,(R Z4679 u120 120),Z885,Z885⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5384,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2608,Z6553,Z2608,Z2608⟩,⟨Z3575,(R (R Z7467 u16 16) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R Z7687 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1116,(R (R Z4846 u78 78) u124 124),Z1116,Z1116⟩,⟨Z1962,(R Z5689 u120 120),Z1962,Z1962⟩,⟨Z2806,Z6863,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z327 79),Z4182,Z7797,(R u79 Z327 79)⟩,⟨Z1288,Z5113,Z1288,Z1288⟩,⟨(R u106 Z2177 106),(R Z5849 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3036 121),(R (R Z7081 u16 16) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z622 u15 15) u45 45),(R Z4498 u120 120),(R (R Z622 u15 15) u45 45),(R (R Z622 u15 15) u45 45)⟩,⟨(R u32 Z1503 32),(R Z5265 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u106 Z2391 106),(R Z6230 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3382,(R Z7385 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z940,(R (R Z4712 u120 120) u124 124),Z940,Z940⟩,⟨Z1770,(R Z5414 u120 120),Z1770,Z1770⟩,⟨Z2661,Z6646,Z2661,Z2661⟩,⟨Z3633,(R (R Z7486 u16 16) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R Z7711 u64 64),(R u68 Z166 68)⟩,⟨Z1135,(R Z4874 u78 78),Z1135,Z1135⟩,⟨Z1982,Z5718,Z1982,Z1982⟩,⟨(R u117 Z2848 117),(R Z6935 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4240 u120 120),(R Z7827 u111 111),(R u68 Z377 68)⟩,⟨Z1331,Z5147,Z1331,Z1331⟩,⟨Z2198,(R Z5866 u124 124),Z2198,Z2198⟩,⟨(R Z3181 u64 64),(R Z7172 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z669,(R Z4540 u120 120),Z669,Z669⟩,⟨Z1520,(R Z5300 u124 124),Z1520,Z1520⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6338 u16 16) u111 111),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3430,(R Z7424 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z987 4),(R Z4757 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5537,Z1817,Z1817⟩,⟨Z2683,(R Z6710 u64 64),Z2683,Z2683⟩,⟨Z3690,(R Z7554 u111 111),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7632 u64 64),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z4783 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R Z5574 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R Z6789 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4028 u78 78),(R Z7747 u64 64),(R u65 Z214 65)⟩,⟨Z1181,(R (R Z4901 u78 78) u124 124),Z1181,Z1181⟩,⟨Z2033,(R Z5749 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2936 121),(R Z7000 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4310,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5188 u120 120),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u106 Z2270 106),(R Z6018 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3246,Z7252,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z791 79),Z4650,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u27 Z1571 27),Z5354,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6469,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3536,(R (R Z7450 u16 16) u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R Z7670 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R Z4820 u78 78),Z1098,Z1098⟩,⟨Z1933,(R Z5659 u120 120),Z1933,Z1933⟩,⟨(R u53 Z2758 53),Z6835,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4144,Z7777,(R Z279 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5081,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2067,(R Z5814 u124 124),Z2067,Z2067⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7038 u16 16),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4410 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R Z5231 u120 120),Z1476,Z1476⟩,⟨Z2368,(R Z6090 u111 111),Z2368,Z2368⟩,⟨Z3339,(R Z7295 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z899,Z4690,Z899,Z899⟩,⟨(R u65 Z1689 65),(R Z5399 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6594,Z2613,Z2613⟩,⟨Z3591,(R (R Z7473 u16 16) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3866,Z7693,(R u4 Z146 4)⟩,⟨Z1120,(R Z4852 u78 78),Z1120,Z1120⟩,⟨Z1966,Z5693,Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R Z6877 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4198,(R Z7805 u111 111),(R u4 Z340 4)⟩,⟨Z1305,Z5131,Z1305,Z1305⟩,⟨(R u106 Z2182 106),(R Z5853 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3072,Z7119,Z3072,Z3072⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z4503 u124 124),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1507,(R Z5281 u120 120),Z1507,Z1507⟩,⟨Z2418,(R Z6294 u16 16),Z2418,Z2418⟩,⟨Z3388,(R Z7397 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z966,(R Z4720 u120 120),Z966,Z966⟩,⟨Z1788,Z5521,Z1788,Z1788⟩,⟨Z2667,Z6666,Z2667,Z2667⟩,⟨Z3642,Z7501,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3963 u124 124),(R Z7722 u64 64),(R u68 Z170 68)⟩,⟨Z1146,(R (R Z4885 u78 78) u120 120),Z1146,Z1146⟩,⟨Z1998,(R Z5722 u124 124),Z1998,Z1998⟩,⟨(R Z2881 u64 64),(R (R Z6945 u16 16) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4246,(R Z7834 u111 111),(R u1 Z389 1)⟩,⟨Z1338,Z5164,Z1338,Z1338⟩,⟨Z2224,(R (R Z5870 u120 120) u124 124),Z2224,Z2224⟩,⟨Z3198,(R Z7191 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R Z676 u16 16),Z4546,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1544,Z5305,Z1544,Z1544⟩,⟨Z2493,Z6362,Z2493,Z2493⟩,⟨Z3446,(R Z7430 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4763 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5541,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6725,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3725,Z7567,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3749,Z7579,(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z4768 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z5556 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6742,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z175,(R Z3987 u78 78),Z7728,Z175⟩,⟨Z1158,(R (R Z4890 u78 78) u120 120),Z1158,Z1158⟩,⟨Z2010,(R Z5735 u124 124),Z2010,Z2010⟩,⟨(R u57 Z2914 57),Z6965,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4270,(R (R Z7841 u64 64) u111 111),(R u65 Z421 65)⟩,⟨(R u27 Z1347 27),Z5177,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R Z2238 u105 105) u111 111),Z5962,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨(R Z3206 u125 125),(R (R Z7199 u16 16) u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u79 Z737 79),Z4604,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5311 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2498,(R Z6398 u64 64),Z2498,Z2498⟩,⟨Z3493,(R Z7435 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R Z7642 u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),(R Z4792 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5579,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6798,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,(R (R Z4040 u78 78) u124 124),(R Z7756 u111 111),Z248⟩,⟨(R u32 Z1196 32),Z5061,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2044,(R Z5798 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z7010,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4380,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5199,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2293 u124 124),Z6038,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7264 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4662 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5362,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2576,Z6498,Z2576,Z2576⟩,⟨Z3550,(R (R Z7458 u16 16) u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R Z7677 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R Z4825 u78 78),Z1105,Z1105⟩,⟨Z1945,Z5674,Z1945,Z1945⟩,⟨(R u117 Z2784 117),Z6842,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,Z4161,(R Z7784 u111 111),Z304⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5104,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2080 u120 120),(R Z5840 u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7070 u16 16),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4418,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u125 125),Z5249,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2377 109),(R Z6166 u64 64),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3355,(R (R Z7306 u16 16) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z911,(R Z4698 u124 124),Z911,Z911⟩,⟨(R u106 Z1743 106),(R Z5404 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2645,(R Z6618 u111 111),Z2645,Z2645⟩,⟨Z3613,(R (R Z7478 u16 16) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,Z7699,(R u4 Z158 4)⟩,⟨Z1125,(R Z4857 u78 78),Z1125,Z1125⟩,⟨Z1972,Z5701,Z1972,Z1972⟩,⟨(R u53 Z2821 53),Z6895,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4211,(R Z7817 u64 64),(R u68 Z361 68)⟩,⟨Z1317,Z5139,Z1317,Z1317⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z5858 u120 120),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R Z3078 u64 64),(R Z7136 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z645 109),Z4525,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1512 32),Z5293,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2455,(R Z6314 u16 16),Z2455,Z2455⟩,⟨Z3417,(R Z7411 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z973 4),(R Z4728 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,(R Z5528 u120 120),Z1803,Z1803⟩,⟨Z2672,Z6682,Z2672,Z2672⟩,⟨Z3672,Z7516,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7602 u111 111),(R u1 Z12 1)⟩,⟨Z1018,(R Z4775 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1851 68),Z5567,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z6754,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4002 u78 78),Z7734,(R u1 Z187 1)⟩,⟨Z1163,(R (R Z4894 u78 78) u120 120),Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z5741,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2920 57),(R Z6979 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z436 u105 105),Z4290,(R (R Z7850 u64 64) u111 111),(R Z436 u105 105)⟩,⟨(R u27 Z1363 27),Z5181,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨(R Z3232 u64 64),Z7228,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4612 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1557 32),Z5334,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2502 u111 111),Z6418,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3506,(R Z7442 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,Z7647,(R u65 Z29 65)⟩,⟨Z1076,(R (R Z4796 u78 78) u124 124),Z1076,Z1076⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5583 u120 120),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2751 117),Z6818,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z253,(R Z4048 u78 78),(R Z7762 u64 64),Z253⟩,⟨Z1205,Z5067,Z1205,Z1205⟩,⟨Z2052,(R Z5807 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2953 57),Z7025,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4400,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z5207,Z1447,Z1447⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6058,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7277 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨(R u32 Z1617 32),(R Z5370 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2598,(R Z6530 u64 64),Z2598,Z2598⟩,⟨Z3568,(R Z7462 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R Z7682 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1113,(R Z4843 u78 78),Z1113,Z1113⟩,⟨Z1957,Z5678,Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z6857,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4174 u120 120),(R Z7791 u111 111),(R u79 Z316 79)⟩,⟨(R u121 Z1279 121),Z5110,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2174 106),Z5846,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3013 57),(R Z7078 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,Z4485,Z599,Z599⟩,⟨Z1500,(R Z5255 u124 124),Z1500,Z1500⟩,⟨(R u106 Z2385 106),Z6206,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3373,Z7348,Z3373,Z3373⟩⟩,⟨⟨Z916,Z4706,Z916,Z916⟩,⟨(R u106 Z1755 106),(R Z5409 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z6634,Z2658,Z2658⟩,⟨Z3617,(R (R Z7483 u16 16) u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R Z7704 u64 64),(R u68 Z163 68)⟩,⟨Z1129,(R Z4871 u78 78),Z1129,Z1129⟩,⟨Z1976,(R Z5705 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2845 117),(R Z6914 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4230,Z7823,(R u68 Z371 68)⟩,⟨Z1325,(R Z5144 u120 120),Z1325,Z1325⟩,⟨Z2193,(R (R Z5863 u120 120) u124 124),Z2193,Z2193⟩,⟨Z3158,(R Z7162 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z660,Z4532,Z660,Z660⟩,⟨(R u32 Z1516 32),Z5297,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2475 u64 64),(R Z6326 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3425,(R Z7417 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z982 4),(R Z4752 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5533,Z1814,Z1814⟩,⟨Z2677,(R Z6698 u64 64),Z2677,Z2677⟩,⟨Z3683,Z7533,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R Z7622 u64 64),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R (R Z4780 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5571,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6783 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4022 u78 78),(R Z7738 u111 111),(R u65 Z208 65)⟩,⟨Z1178,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1178,Z1178⟩,⟨(R Z2029 u111 111),Z5746,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2930 121),(R Z6991 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4303 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2267,Z5998,Z2267,Z2267⟩,⟨Z3237,(R Z7247 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4619,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u27 Z1564 27),Z5338,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6450,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,(R Z7447 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7659 u64 64),(R u65 Z33 65)⟩,⟨Z1090,(R Z4815 u78 78),Z1090,Z1090⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z6828 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4134,(R Z7768 u64 64),(R Z275 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5072,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2058,(R (R Z5811 u120 120) u124 124),Z2058,Z2058⟩,⟨(R u121 Z2979 121),(R Z7033 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4404,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,Z5228,Z1472,Z1472⟩,⟨Z2362,Z6078,Z2362,Z2362⟩,⟨Z3319,(R Z7289 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z890,(R Z4682 u124 124),Z890,Z890⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5387 u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2609,Z6562,Z2609,Z2609⟩,⟨Z3577,(R Z7468 u16 16),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,Z7688,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1117,(R Z4847 u78 78),Z1117,Z1117⟩,⟨Z1963,(R Z5690 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2807 53),(R Z6871 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z330,Z4186,(R Z7800 u111 111),Z330⟩,⟨Z1299,Z5114,Z1299,Z1299⟩,⟨(R u106 Z2178 106),(R Z5850 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3037 121),(R Z7094 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z623 u15 15) u45 45),(R Z4500 u120 120),(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨(R u32 Z1504 32),Z5266,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2406,(R Z6234 u16 16),Z2406,Z2406⟩,⟨Z3384,(R Z7387 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z950,(R Z4714 u120 120),Z950,Z950⟩,⟨Z1771,(R Z5415 u124 124),Z1771,Z1771⟩,⟨Z2663,(R Z6650 u64 64),Z2663,Z2663⟩,⟨Z3635,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,Z7718,(R u68 Z167 68)⟩,⟨Z1137,(R Z4875 u78 78),Z1137,Z1137⟩,⟨Z1984,Z5719,Z1984,Z1984⟩,⟨(R Z2857 u120 120),(R Z6940 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4242 u124 124),(R Z7829 u64 64),(R u68 Z378 68)⟩,⟨Z1335,Z5159,Z1335,Z1335⟩,⟨Z2207,(R Z5867 u124 124),Z2207,Z2207⟩,⟨(R Z3182 u64 64),Z7177,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z670,(R Z4542 u124 124),Z670,Z670⟩,⟨Z1531,Z5302,Z1531,Z1531⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6342 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3441,(R Z7426 u16 16),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z989 4),(R Z4759 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z5538 u120 120),Z1818,Z1818⟩,⟨Z2684,(R Z6716 u16 16),Z2684,Z2684⟩,⟨Z3691,(R Z7556 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7633,(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),(R Z4785 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z5575,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R (R Z6790 u16 16) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4032 u78 78),Z7748,(R u65 Z218 65)⟩,⟨Z1182,(R (R Z4902 u78 78) u124 124),Z1182,Z1182⟩,⟨Z2035,(R Z5750 u124 124),Z2035,Z2035⟩,⟨(R u121 Z2938 121),Z7001,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4311,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5189 u120 120),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u106 Z2272 106),Z6022,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7254 u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u79 Z793 79),Z4652,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u79 Z1593 79),Z5356,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6481 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3538,(R Z7451 u16 16),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R Z7672 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R Z4821 u78 78),Z1100,Z1100⟩,⟨Z1935,(R Z5660 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2760 53),(R Z6836 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4146,Z7778,(R Z280 u78 78)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5085 u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2071,(R Z5815 u124 124),Z2071,Z2071⟩,⟨Z2999,Z7043,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),(R Z4411 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,(R Z5232 u124 124),Z1479,Z1479⟩,⟨(R (R Z2370 u42 42) u45 45),Z6094,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3341,(R Z7297 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z901,Z4692,Z901,Z901⟩,⟨(R u65 Z1698 65),(R Z5400 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6602,Z2623,Z2623⟩,⟨Z3593,(R Z7474 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3868,(R Z7694 u111 111),(R u4 Z147 4)⟩,⟨Z1121,(R Z4853 u78 78),Z1121,Z1121⟩,⟨Z1968,(R Z5695 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R Z6880 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4200,Z7806,(R u4 Z341 4)⟩,⟨Z1310,Z5132,Z1310,Z1310⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5854 u124 124),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R Z3073 u64 64),Z7122,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4506,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1508,(R Z5282 u124 124),Z1508,Z1508⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z6298 u16 16),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3390,(R Z7399 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R Z967 u91 91),(R Z4722 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨Z2668,(R Z6669 u64 64),Z2668,Z2668⟩,⟨Z3644,Z7502,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3980 u78 78),Z7723,(R u68 Z171 68)⟩,⟨Z1151,(R (R Z4886 u78 78) u124 124),Z1151,Z1151⟩,⟨Z2000,Z5723,Z2000,Z2000⟩,⟨Z2882,Z6953,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z392 1),Z4250,Z7835,(R u1 Z392 1)⟩,⟨Z1339,Z5172,Z1339,Z1339⟩,⟨Z2225,(R Z5871 u120 120),Z2225,Z2225⟩,⟨Z3199,(R Z7192 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z732 79),Z4548,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5307 u120 120) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2494,Z6370,Z2494,Z2494⟩,⟨Z3456,(R (R Z7431 u16 16) u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4764 u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5552,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6728 u111 111),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3726,Z7568,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3750,Z7586,(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z4770 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5557,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6746,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3988 u78 78),(R Z7729 u64 64),(R u1 Z176 1)⟩,⟨Z1160,(R (R Z4891 u78 78) u124 124),Z1160,Z1160⟩,⟨Z2016,Z5736,Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R Z6970 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4278,(R Z7842 u64 64),(R u65 Z424 65)⟩,⟨(R u27 Z1349 27),Z5178,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2239 u105 105),Z5966,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3207 u125 125),(R Z7200 u16 16),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4606 u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1553,Z5328,Z1553,Z1553⟩,⟨Z2499,Z6406,Z2499,Z2499⟩,⟨Z3495,(R Z7438 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,Z7643,(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z4793 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5580,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2745 117),Z6800,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,(R Z4042 u78 78),Z7757,Z249⟩,⟨(R u32 Z1197 32),Z5062,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,(R Z5799 u124 124),Z2046,Z2046⟩,⟨(R u57 Z2948 57),(R Z7013 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4388,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5201,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u109 Z2330 109),(R Z6042 u16 16),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3293,Z7272,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z843 65),(R Z4663 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1607 32),Z5364,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2581,Z6502,Z2581,Z2581⟩,⟨Z3563,(R Z7459 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,Z7678,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1107,(R Z4838 u78 78),Z1107,Z1107⟩,⟨Z1947,Z5675,Z1947,Z1947⟩,⟨(R u117 Z2785 117),(R Z6847 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z306 u15 15),Z4162,(R Z7786 u64 64),(R Z306 u15 15)⟩,⟨(R u121 Z1268 121),Z5106,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u120 120),(R Z5843 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3010 57),(R Z7071 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1497 u125 125),Z5251,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z6174 u16 16),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3357,(R Z7342 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z913,(R Z4699 u124 124),Z913,Z913⟩,⟨(R u106 Z1746 106),(R Z5405 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2648,Z6622,Z2648,Z2648⟩,⟨Z3614,(R Z7479 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,Z7700,(R u68 Z160 68)⟩,⟨Z1126,(R Z4858 u78 78),Z1126,Z1126⟩,⟨Z1973,(R (R Z5702 u120 120) u124 124),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z6900 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4212,(R Z7820 u111 111),(R u68 Z365 68)⟩,⟨Z1319,Z5141,Z1319,Z1319⟩,⟨Z2189,(R Z5859 u120 120),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7146,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z657,Z4526,Z657,Z657⟩,⟨(R u32 Z1513 32),(R Z5294 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2456,(R Z6318 u16 16),Z2456,Z2456⟩,⟨Z3420,(R Z7412 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z976 4),Z4730,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,(R Z5529 u124 124),Z1805,Z1805⟩,⟨Z2673,(R Z6686 u64 64),Z2673,Z2673⟩,⟨Z3675,Z7520,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7604 u64 64),(R u1 Z13 1)⟩,⟨Z1023,(R Z4777 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R Z5568 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z6764 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4006 u78 78),Z7735,(R u65 Z202 65)⟩,⟨Z1166,(R (R Z4895 u78 78) u124 124),Z1166,Z1166⟩,⟨Z2026,(R Z5743 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2922 57),(R Z6981 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,Z4291,(R Z7851 u64 64),Z440⟩,⟨(R u27 Z1364 27),Z5182,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2252,Z5982,Z2252,Z2252⟩,⟨(R Z3233 u64 64),Z7232,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4616,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z5335,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R Z2503 u111 111),Z6422,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3525,(R (R Z7443 u16 16) u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,(R Z7649 u111 111),(R u65 Z30 65)⟩,⟨Z1078,(R Z4797 u78 78),Z1078,Z1078⟩,⟨(R u117 Z1913 117),(R Z5584 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6821,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z254,Z4122,(R Z7763 u111 111),Z254⟩,⟨Z1209,Z5068,Z1209,Z1209⟩,⟨Z2055,(R Z5808 u124 124),Z2055,Z2055⟩,⟨(R u57 Z2955 57),(R Z7026 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4401,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1469,Z5223,Z1469,Z1469⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6066,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7280 u111 111),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z864,Z4670,Z864,Z864⟩,⟨(R (R u32 Z1628 32) u64 64),Z5371,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2602,Z6534,Z2602,Z2602⟩,⟨Z3572,(R Z7464 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R Z7684 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R Z4844 u78 78),Z1114,Z1114⟩,⟨Z1959,Z5679,Z1959,Z1959⟩,⟨(R u117 Z2789 117),Z6861,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4176 u120 120),(R (R Z7795 u64 64) u111 111),(R u79 Z321 79)⟩,⟨(R u121 Z1280 121),(R Z5111 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2175 106),(R (R Z5847 u120 120) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7079 u16 16) u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4486,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1501 32),Z5261,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u106 Z2386 106),Z6214,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3375,(R Z7352 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z917,Z4708,Z917,Z917⟩,⟨Z1761,Z5411,Z1761,Z1761⟩,⟨Z2659,Z6638,Z2659,Z2659⟩,⟨Z3619,(R Z7484 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,Z7706,(R u68 Z164 68)⟩,⟨Z1131,(R (R Z4872 u78 78) u120 120),Z1131,Z1131⟩,⟨Z1977,(R Z5706 u124 124),Z1977,Z1977⟩,⟨(R u117 Z2846 117),(R Z6916 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4234,(R Z7824 u111 111),(R u68 Z372 68)⟩,⟨Z1326,(R Z5145 u124 124),Z1326,Z1326⟩,⟨Z2194,(R Z5864 u120 120),Z2194,Z2194⟩,⟨(R Z3179 u64 64),(R Z7169 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z661,Z4536,Z661,Z661⟩,⟨Z1518,Z5298,Z1518,Z1518⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6330 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3427,(R (R Z7422 u16 16) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z984 4),(R Z4754 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5535,Z1815,Z1815⟩,⟨Z2678,(R Z6702 u111 111),Z2678,Z2678⟩,⟨Z3684,Z7540,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7626 u64 64),(R u1 Z17 1)⟩,⟨Z1044,(R (R Z4781 u78 78) u124 124),Z1044,Z1044⟩,⟨(R u68 Z1860 68),Z5572,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6785 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4024 u78 78),Z7739,(R u65 Z212 65)⟩,⟨Z1179,(R (R Z4899 u78 78) u120 120),Z1179,Z1179⟩,⟨Z2030,(R (R Z5747 u120 120) u124 124),Z2030,Z2030⟩,⟨(R u121 Z2932 121),Z6994,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4306,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5186,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R Z2268 u42 42),Z6010,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3242,Z7250,Z3242,Z3242⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4620,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u27 Z1566 27),Z5339,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6462,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R Z7448 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R Z7666 u64 64),(R u65 Z34 65)⟩,⟨Z1093,(R Z4817 u78 78),Z1093,Z1093⟩,⟨Z1928,Z5656,Z1928,Z1928⟩,⟨(R u53 Z2756 53),Z6830,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4136,(R Z7773 u111 111),(R Z276 u78 78)⟩,⟨(R Z1231 u120 120),Z5074,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2061,(R Z5812 u120 120),Z2061,Z2061⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7035 u64 64) u111 111),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4406 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z5229,Z1473,Z1473⟩,⟨Z2363,Z6082,Z2363,Z2363⟩,⟨Z3331,(R (R Z7291 u64 64) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z895,(R Z4683 u124 124),Z895,Z895⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5388,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2610,(R Z6566 u64 64),Z2610,Z2610⟩,⟨Z3579,(R (R Z7471 u16 16) u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,Z7691,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,(R Z4848 u78 78),Z1118,Z1118⟩,⟨Z1964,Z5691,Z1964,Z1964⟩,⟨(R u53 Z2808 53),Z6872,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,Z4188,Z7801,Z334⟩,⟨Z1300,Z5127,Z1300,Z1300⟩,⟨(R u106 Z2180 106),(R Z5851 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3039 121),Z7112,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4501 u124 124),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1505,Z5278,Z1505,Z1505⟩,⟨Z2407,Z6262,Z2407,Z2407⟩,⟨Z3385,(R Z7394 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z956,(R Z4716 u120 120),Z956,Z956⟩,⟨Z1782,(R Z5416 u124 124),Z1782,Z1782⟩,⟨Z2665,(R Z6661 u111 111),Z2665,Z2665⟩,⟨Z3637,(R (R Z7488 u16 16) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,Z7719,(R u68 Z168 68)⟩,⟨Z1141,(R Z4883 u78 78),Z1141,Z1141⟩,⟨Z1986,Z5720,Z1986,Z1986⟩,⟨Z2878,(R (R Z6943 u16 16) u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R Z4243 u124 124),(R (R Z7831 u64 64) u111 111),(R u68 Z379 68)⟩,⟨Z1336,(R Z5161 u120 120),Z1336,Z1336⟩,⟨Z2210,Z5868,Z2210,Z2210⟩,⟨Z3183,(R Z7189 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z671,(R Z4543 u124 124),Z671,Z671⟩,⟨Z1533,(R Z5303 u120 120),Z1533,Z1533⟩,⟨Z2491,(R (R Z6346 u16 16) u64 64),Z2491,Z2491⟩,⟨Z3443,(R Z7427 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z990 4),(R Z4761 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z5539 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z6722,Z2690,Z2690⟩,⟨Z3692,(R Z7563 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7634,(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),(R Z4787 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R Z6791 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4034 u78 78) u120 120),Z7749,(R u65 Z219 65)⟩,⟨(R u32 Z1184 32),(R Z4903 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2038,(R Z5751 u124 124),Z2038,Z2038⟩,⟨(R u121 Z2943 121),(R Z7006 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4374,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1407 32),(R Z5191 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2275,(R Z6026 u64 64),Z2275,Z2275⟩,⟨(R Z3259 u125 125),Z7255,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4657 u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1594,(R Z5359 u120 120),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6486,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3539,(R (R Z7452 u16 16) u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,Z7673,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1102,(R (R Z4822 u78 78) u120 120),Z1102,Z1102⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6837,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z4148,(R Z7779 u111 111),Z281⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z5816,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3000 57),(R Z7053 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4412 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1485,Z5233,Z1485,Z1485⟩,⟨(R (R Z2371 u42 42) u45 45),(R Z6098 u64 64),(R (R Z2371 u42 42) u45 45),(R (R Z2371 u42 42) u45 45)⟩,⟨Z3351,(R Z7301 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z903,(R Z4694 u120 120),Z903,Z903⟩,⟨(R Z1706 u105 105),Z5401,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2634,Z6606,Z2634,Z2634⟩,⟨Z3594,(R Z7475 u16 16),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3873,Z7695,(R u4 Z148 4)⟩,⟨Z1122,(R Z4854 u78 78),Z1122,Z1122⟩,⟨Z1969,(R Z5698 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R Z6883 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4206,(R Z7807 u64 64),(R u4 Z346 4)⟩,⟨Z1311,(R Z5134 u120 120),Z1311,Z1311⟩,⟨(R u106 (R Z2184 u105 105) 106),Z5855,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3074 u64 64),Z7126,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),Z4510,(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1509,Z5283,Z1509,Z1509⟩,⟨(R (R Z2424 u15 15) u45 45),(R Z6302 u16 16),(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,⟨Z3412,(R Z7401 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R Z968 u91 91),(R Z4725 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1790,Z5525,Z1790,Z1790⟩,⟨Z2669,(R Z6670 u64 64),Z2669,Z2669⟩,⟨Z3645,Z7506,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3982 u78 78),(R Z7724 u111 111),(R u68 Z172 68)⟩,⟨Z1153,(R Z4887 u78 78),Z1153,Z1153⟩,⟨Z2001,Z5724,Z2001,Z2001⟩,⟨(R Z2883 u64 64),(R Z6958 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4252,(R Z7836 u64 64),(R u1 Z398 1)⟩,⟨Z1340,(R Z5174 u120 120),Z1340,Z1340⟩,⟨Z2235,(R Z5872 u124 124),Z2235,Z2235⟩,⟨Z3200,(R Z7193 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z733 79),Z4550,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1548 u96 96),(R Z5308 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2495,Z6377,Z2495,Z2495⟩,⟨Z3488,(R Z7432 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4765 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5553,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u120 120),(R Z6733 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3727,Z7572,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3753,Z7595,(R u1 Z10 1)⟩,⟨(R u68 Z1015 68),(R Z4772 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5558,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z6747 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3994 u78 78),(R (R Z7731 u64 64) u111 111),(R u1 Z180 1)⟩,⟨Z1161,(R Z4892 u78 78),Z1161,Z1161⟩,⟨Z2022,Z5737,Z2022,Z2022⟩,⟨(R u57 Z2917 57),Z6972,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4285,(R (R Z7847 u64 64) u111 111),(R u65 Z427 65)⟩,⟨(R u27 Z1352 27),(R Z5179 u120 120),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z5970 u16 16),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R Z3209 u125 125),(R (R Z7201 u16 16) u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4608 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z5329,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2500,Z6410,Z2500,Z2500⟩,⟨Z3498,(R Z7440 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,Z7645,(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),(R Z4794 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R (R Z5581 u120 120) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),(R Z6805 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z250,(R Z4044 u78 78),(R Z7758 u64 64),Z250⟩,⟨(R u32 Z1200 32),Z5064,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨(R u57 Z2950 57),(R Z7015 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4396,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5204 u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z6050,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7274,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4664 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1608 32),Z5366,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,Z6506,Z2582,Z2582⟩,⟨Z3564,(R (R Z7460 u16 16) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,(R Z7679 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R Z4840 u78 78),Z1108,Z1108⟩,⟨Z1948,(R Z5676 u120 120),Z1948,Z1948⟩,⟨(R u117 Z2786 117),(R Z6853 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z307 u15 15),Z4166,Z7789,(R Z307 u15 15)⟩,⟨(R u121 Z1270 121),Z5108,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),(R Z5844 u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3011 57),(R Z7072 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4470,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u125 125),Z5252,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6194,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3359,Z7344,Z3359,Z3359⟩⟩,⟨⟨Z914,Z4702,Z914,Z914⟩,⟨(R u106 Z1749 106),Z5407,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2649,(R Z6626 u64 64),Z2649,Z2649⟩,⟨Z3615,(R (R Z7480 u16 16) u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,Z7701,(R u68 Z161 68)⟩,⟨Z1127,(R Z4869 u78 78),Z1127,Z1127⟩,⟨Z1974,(R Z5703 u120 120),Z1974,Z1974⟩,⟨(R u117 Z2843 117),(R Z6902 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4220,Z7821,(R u68 Z366 68)⟩,⟨Z1320,Z5142,Z1320,Z1320⟩,⟨Z2190,(R Z5860 u124 124),Z2190,Z2190⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z658,Z4528,Z658,Z658⟩,⟨(R u32 Z1514 32),(R Z5295 u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2459,(R Z6322 u16 16),Z2459,Z2459⟩,⟨Z3422,(R Z7413 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z978 4),Z4732,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5530,Z1808,Z1808⟩,⟨Z2674,(R Z6690 u111 111),Z2674,Z2674⟩,⟨Z3677,(R Z7521 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R Z7615 u111 111),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R Z4778 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),(R Z5569 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R Z6781 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4014 u78 78),Z7736,(R u65 Z206 65)⟩,⟨Z1176,(R Z4896 u78 78),Z1176,Z1176⟩,⟨(R Z2027 u111 111),(R Z5744 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2927 57),Z6986,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z461,(R Z4298 u120 120),(R (R Z7852 u64 64) u111 111),Z461⟩,⟨(R u27 Z1366 27),(R Z5183 u120 120),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2264 u42 42),Z5986,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3234 u64 64),(R Z7237 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4617,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5336 u120 120),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2504 u111 111),Z6434,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3527,(R Z7444 u16 16),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R Z7651 u64 64),(R u65 Z31 65)⟩,⟨Z1082,(R Z4798 u78 78),Z1082,Z1082⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5585 u124 124),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2753,(R Z6826 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z264,Z4124,(R Z7765 u64 64),Z264⟩,⟨Z1211,(R Z5070 u124 124),Z1211,Z1211⟩,⟨Z2056,Z5809,Z2056,Z2056⟩,⟨(R u121 Z2977 121),(R Z7028 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4402,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z6070,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7282 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z882,(R Z4678 u120 120),Z882,Z882⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5372,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2607,Z6538,Z2607,Z2607⟩,⟨Z3574,(R Z7466 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R (R Z7686 u64 64) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,(R (R Z4845 u78 78) u120 120),Z1115,Z1115⟩,⟨Z1961,Z5688,Z1961,Z1961⟩,⟨(R Z2805 u120 120),(R Z6862 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4178 u124 124),(R Z7796 u64 64),(R u79 Z322 79)⟩,⟨(R Z1282 u91 91),(R Z5112 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2176 106),(R Z5848 u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7080 u16 16),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4490,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u32 Z1502 32),(R Z5264 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2388,(R Z6222 u111 111),Z2388,Z2388⟩,⟨Z3376,(R Z7361 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4710 u120 120) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1765,(R (R Z5412 u120 120) u124 124),Z1765,Z1765⟩,⟨Z2660,(R Z6642 u111 111),Z2660,Z2660⟩,⟨Z3620,(R (R Z7485 u16 16) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,Z7710,(R u68 Z165 68)⟩,⟨Z1134,(R (R Z4873 u78 78) u124 124),Z1134,Z1134⟩,⟨Z1981,Z5707,Z1981,Z1981⟩,⟨(R u117 Z2847 117),(R Z6934 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4238 u120 120),(R Z7826 u64 64),(R u68 Z373 68)⟩,⟨Z1328,Z5146,Z1328,Z1328⟩,⟨Z2196,(R Z5865 u120 120),Z2196,Z2196⟩,⟨(R Z3180 u64 64),(R (R Z7171 u64 64) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z662,(R Z4538 u120 120),Z662,Z662⟩,⟨Z1519,(R Z5299 u120 120),Z1519,Z1519⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6334 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3428,(R Z7423 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z986 4),(R Z4756 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5536,Z1816,Z1816⟩,⟨Z2679,(R (R Z6706 u64 64) u111 111),Z2679,Z2679⟩,⟨Z3689,(R Z7545 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z7631 u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R Z4782 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z5573 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),(R Z6787 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4026 u78 78),(R Z7740 u64 64),(R u65 Z213 65)⟩,⟨Z1180,(R (R Z4900 u78 78) u120 120),Z1180,Z1180⟩,⟨Z2032,(R Z5748 u120 120),Z2032,Z2032⟩,⟨(R u121 Z2934 121),Z6995,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4309,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u27 Z1398 27),(R (R Z5187 u120 120) u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u106 Z2269 106),(R Z6017 u111 111),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3244,Z7251,Z3244,Z3244⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4649,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1568,Z5352,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6466,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,(R Z7449 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,Z7667,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1097,(R Z4819 u78 78),Z1097,Z1097⟩,⟨Z1931,Z5657,Z1931,Z1931⟩,⟨(R u53 Z2757 53),Z6833,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z277,Z4142,Z7776,Z277⟩,⟨(R (R Z1232 u96 96) u120 120),Z5079,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2065,(R Z5813 u120 120),Z2065,Z2065⟩,⟨(R u121 Z2981 121),(R Z7036 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4408 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1474,Z5230,Z1474,Z1474⟩,⟨Z2364,Z6086,Z2364,Z2364⟩,⟨Z3337,(R Z7292 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z897,Z4686,Z897,Z897⟩,⟨(R u1 Z1663 1),Z5389,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6570,Z2611,Z2611⟩,⟨Z3589,(R Z7472 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3864,Z7692,(R u4 Z145 4)⟩,⟨Z1119,(R Z4850 u78 78),Z1119,Z1119⟩,⟨Z1965,Z5692,Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R Z6873 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4190,Z7803,(R u4 Z335 4)⟩,⟨Z1302,Z5129,Z1302,Z1302⟩,⟨(R u106 Z2181 106),Z5852,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7117 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4502 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1506,Z5280,Z1506,Z1506⟩,⟨Z2409,(R Z6290 u64 64),Z2409,Z2409⟩,⟨Z3386,(R (R Z7396 u64 64) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z964 u91 91),(R Z4718 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,Z5417,Z1787,Z1787⟩,⟨Z2666,(R Z6662 u111 111),Z2666,Z2666⟩,⟨Z3641,Z7495,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R Z7720 u111 111),(R u68 Z169 68)⟩,⟨Z1143,(R Z4884 u78 78),Z1143,Z1143⟩,⟨Z1995,(R Z5721 u120 120),Z1995,Z1995⟩,⟨(R Z2880 u64 64),(R Z6944 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,(R Z4244 u124 124),(R Z7832 u64 64),Z387⟩,⟨Z1337,(R Z5162 u124 124),Z1337,Z1337⟩,⟨Z2223,(R (R Z5869 u120 120) u124 124),Z2223,Z2223⟩,⟨Z3197,(R Z7190 u16 16),Z3197,Z3197⟩⟩,⟨⟨Z672,(R Z4544 u124 124),Z672,Z672⟩,⟨Z1535,(R Z5304 u124 124),Z1535,Z1535⟩,⟨Z2492,Z6358,Z2492,Z2492⟩,⟨Z3445,(R Z7428 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R u68 Z999 68),(R Z4762 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5540,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2696,Z6724,Z2696,Z2696⟩,⟨Z3721,(R (R Z7565 u64 64) u111 111),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,Z7637,(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),(R Z4788 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z5577 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,(R (R Z4036 u78 78) u120 120),(R Z7751 u111 111),Z225⟩,⟨Z1186,Z5057,Z1186,Z1186⟩,⟨Z2039,Z5752,Z2039,Z2039⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7008 u64 64),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z493,Z4376,Z493,Z493⟩,⟨(R (R Z1441 u91 91) u96 96),Z5194,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u106 Z2279 106),Z6030,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7256 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z811,(R Z4658 u120 120),Z811,Z811⟩,⟨(R u79 Z1595 79),(R Z5360 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2560,(R Z6490 u64 64),Z2560,Z2560⟩,⟨Z3540,(R Z7455 u16 16),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,Z7674,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,(R (R Z4823 u78 78) u124 124),Z1103,Z1103⟩,⟨Z1939,Z5662,Z1939,Z1939⟩,⟨(R u53 Z2762 53),(R Z6838 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4154,Z7782,(R Z302 u15 15)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5087,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2078,Z5838,Z2078,Z2078⟩,⟨(R u57 Z3001 57),Z7057,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4414,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,Z5234,Z1487,Z1487⟩,⟨(R u109 (R u106 Z2375 106) 109),(R Z6110 u16 16),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3352,(R Z7303 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z905,(R Z4695 u120 120),Z905,Z905⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨Z2635,Z6610,Z2635,Z2635⟩,⟨Z3595,(R (R Z7476 u16 16) u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R Z7696 u64 64),(R u4 Z152 4)⟩,⟨Z1123,(R (R Z4855 u78 78) u120 120),Z1123,Z1123⟩,⟨Z1970,(R Z5699 u124 124),Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R Z6886 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4209,Z7810,(R u4 Z347 4)⟩,⟨Z1312,(R Z5135 u124 124),Z1312,Z1312⟩,⟨(R u106 (R Z2185 u105 105) 106),Z5856,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z3075 u64 64),(R Z7127 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),Z4512,(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨Z1510,Z5284,Z1510,Z1510⟩,⟨(R (R Z2425 u15 15) u45 45),(R Z6306 u16 16),(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3413,(R Z7409 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R Z969 u91 91),(R Z4726 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1799,Z5526,Z1799,Z1799⟩,⟨Z2670,Z6674,Z2670,Z2670⟩,⟨Z3647,Z7510,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3984 u78 78),(R Z7726 u64 64),(R u68 Z173 68)⟩,⟨Z1155,(R Z4888 u78 78),Z1155,Z1155⟩,⟨Z2004,Z5733,Z2004,Z2004⟩,⟨(R Z2884 u64 64),Z6961,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4260,(R Z7837 u111 111),(R u65 Z415 65)⟩,⟨(R u27 Z1343 27),(R Z5175 u124 124),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R Z2236 u105 105) u111 111),Z5954,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3204,(R Z7196 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z734 79),Z4552,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5309 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2496,Z6379,Z2496,Z2496⟩,⟨Z3489,(R (R Z7433 u16 16) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4766 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5554,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2716 u124 124),Z6734,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3729,Z7576,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36180 ok36180)
