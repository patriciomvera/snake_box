import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37402 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 7010609509406131847194) (lf 90117)) (node (lf 125905692598437) (lf 1026937269984591879) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161633475) (lf 94565516967980) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1022398488803180558) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646737) (lf 3490133) (lf 1153029268558086192) (lf 1646737)) (node (lf 59927477723149) (lf 94566053412892) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 1026919679140855860) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 828759095103651888) (lf 1859787) (lf 1859787))) (node (node (lf 11879456911) (lf 3416479) (lf 140750776680518) (lf 11879456911)) (node (lf 97318457409704) (lf 116555749425180) (lf 97318457409704) (lf 97318457409704)) (node (lf 101553901283135817486237712) (lf 139653412798566) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 918828890909671468) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1035944473131794516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108003719927611542) (lf 117654187360342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 1153040261392826382) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3408175) (lf 6936768495413189017636) (lf 1138823)) (node (lf 1035923583082487942) (lf 138547391594586) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7822338331541218279556) (lf 11677925422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 1022408384810631188) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3162463) (lf 7674692312553558081592) (lf 11476787339)) (node (lf 130304812884109) (lf 98962489376796) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386436) (lf 13690945612) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 1022431476971077688) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 94566925828124) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 126450683084828) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 963872581281824826) (lf 6107586627) (lf 6107586627)) (node (lf 8389566549) (lf 7969687071156861091852) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378261) (lf 918833288956182580) (lf 1946378261) (lf 1946378261)) (node (lf 8389107765) (lf 1035953269224816740) (lf 8389107765) (lf 8389107765)) (node (lf 119311374647496) (lf 125351037239386) (lf 119311374647496) (lf 119311374647496)) (node (lf 17249059068) (lf 1153012774004375572) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1220741) (lf 3375425) (lf 6936768496512700645414) (lf 1220741)) (node (lf 15637749927) (lf 125352379449349) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1135002771931267118) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 1022425977131155478) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 8560262128882793775160) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 983068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 125358553464916) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735087) (lf 140754334236734) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136316053) (lf 8053293061) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 1144052852273938460) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530437) (lf 1026932872743518284) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 7674692288364302270476) (lf 8523800663) (lf 8523800663))) (node (node (lf 104464276209814) (lf 1089632) (lf 104464276209814) (lf 104464276209814)) (node (lf 4228341807) (lf 9371729710346070769708) (lf 4228341807) (lf 4228341807)) (node (lf 16913170636) (lf 1144040757645852768) (lf 16913170636) (lf 16913170636)) (node (lf 3178765) (lf 1153029266679037972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335889) (lf 3342663) (lf 7969822198936891752496) (lf 335889)) (node (lf 12550774955) (lf 117658348077084) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 927840485727911988) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 140752723329050) (lf 909411) (lf 909411))) (node (node (lf 7600770206283894702214) (lf 3359091) (lf 140750105591868) (lf 7600770206283894702214)) (node (lf 8781505959783715651750) (lf 1026932871938015260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 983130) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958563) (lf 140751447810128) (lf 958563) (lf 958563))) (node (node (lf 963853893275631750) (lf 10604290144) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 1294448) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 1144027563506270286) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007675) (lf 1153003977508569102) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 927853682350473292) (lf 11476983971) (lf 11476983971)) (node (lf 516153) (lf 837764095133827116) (lf 516153) (lf 516153)) (node (lf 6510288977) (lf 1022399588180606988) (lf 6510288977) (lf 6510288977)) (node (lf 3326229) (lf 7231916392896497319958) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 1153024869035114522) (lf 155655)) (node (lf 8412526037914533249156) (lf 117654187327493) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 1144008871808729132) (lf 46734412161093) (lf 46734412161093)) (node (lf 8707908163813707907236) (lf 1022413881966198798) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7379454317793767374980) (lf 3424599) (lf 7969930285327948841008) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 927837185984806940) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107521035) (lf 112162668904506) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 846773495223779376) (lf 1663147) (lf 1663147))) (node (node (lf 14027202705) (lf 3539325) (lf 1044949469739335760) (lf 14027202705)) (node (lf 97318323159184) (lf 117654187327516) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858316945) (lf 16912449656) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1026915281966759980) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 117658348159062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769431) (lf 1026938369496318038) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544365527102) (lf 1153003977911222292) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204363) (lf 3391797) (lf 8560118002699601379364) (lf 1204363)) (node (lf 3288670247) (lf 126450683084807) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172896167501956) (lf 918829987938271278) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394278) (lf 1022424877485293588) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 1153024871048380472) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 98964099989532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980293) (lf 13691191372) (lf 13758980293) (lf 13758980293)) (node (lf 16980484301) (lf 140754334187576) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 229383) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 139646433230876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 1144016568389992506) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 6789194529629104635916) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025429) (lf 1026919680013271092) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 139648580960368) (lf 68723570810925) (lf 68723570810925)) (node (lf 119311374549144) (lf 138546787385434) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195139) (lf 7231916391796985692180) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3424579) (lf 1153022670817132582) (lf 122887)) (node (lf 12416589993) (lf 126451891093509) (lf 12416589993) (lf 12416589993)) (node (lf 7896134315035445444742) (lf 1144009971320356910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642281) (lf 140752723296278) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961448974183116652550) (lf 3391851) (lf 1153049060304551992) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 927843783054671900) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 139652204838996) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 124807723860036) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 139646903238684) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 94568604172332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368533) (lf 9371981929517390020684) (lf 14564368533) (lf 14564368533)) (node (lf 16577781975) (lf 1153024868095590412) (lf 16577781975) (lf 16577781975))) (node (node (lf 237593) (lf 15436128358) (lf 237593) (lf 237593)) (node (lf 105015911243935) (lf 7600869300864496861228) (lf 105015911243935) (lf 105015911243935)) (node (lf 69825498701915) (lf 138546787582048) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 1153035863748902932) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598057) (lf 3457357) (lf 7010609521500759752752) (lf 598057)) (node (lf 11745452171) (lf 126454441230364) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 963869282344288308) (lf 13490512069) (lf 13490512069)) (node (lf 1007659) (lf 1022420480512458788) (lf 1007659) (lf 1007659))) (node (node (lf 1187857) (lf 3252619) (lf 1153040264614051902) (lf 1187857)) (node (lf 8781505959233624260750) (lf 1144026463994478620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 15435874400) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1044959922616074328) (lf 974931) (lf 974931))) (node (node (lf 204823) (lf 10604290160) (lf 204823) (lf 204823)) (node (lf 34638710399003) (lf 102265185566778) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441748167) (lf 1144027563506401358) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 7305658328797149446158) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 112159112429644) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 927836087681400876) (lf 499761) (lf 499761)) (node (lf 1876195) (lf 1022413881831981068) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 1153029266813255702) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 936833391197290522) (lf 548875)) (node (lf 10846892702916925472774) (lf 1026938369496236039) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926090784102505085681668) (lf 113261375242286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1022431474152505358) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5033271307) (lf 3277145) (lf 972874282844225584) (lf 5033271307)) (node (lf 103915728511141) (lf 1035923578652311580) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 12483035194) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 1044959919931719728) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812111379) (lf 3441023) (lf 140751984640088) (lf 1812111379)) (node (lf 12148170915) (lf 117655797940252) (lf 12148170915) (lf 12148170915)) (node (lf 114912791199888) (lf 918836585008037946) (lf 114912791199888) (lf 114912791199888)) (node (lf 1728691) (lf 8559955859918876213260) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 11678031918) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124061) (lf 10604118106) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769417) (lf 1144031961552781398) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358887615) (lf 7010456383720266088468) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3309881) (lf 1153030367264423972) (lf 1597587)) (node (lf 3825541157) (lf 7516979207) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 9298086850338686091310) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 1022435872601735188) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 8560145035292481929272) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 13825064988) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 13825212494) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 972880880249536572) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190542357) (lf 116553869918215) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 1144039658134208540) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 9371873843126332932172) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 8560081960708442816524) (lf 16443547861) (lf 16443547861))) (node (node (lf 4093878285) (lf 98964099989511) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021045) (lf 95669054717996) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696389844703002650) (lf 1144039658134208602) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 6936804515414115024916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3260741) (lf 972868785286086694) (lf 1171591)) (node (lf 1400875) (lf 138547391594616) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 12080332852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 1022413882771505178) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387275) (lf 3285391) (lf 1153029269363392572) (lf 96216999387275)) (node (lf 131403519221903) (lf 1026922976333217820) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 14362214486) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712428351662) (lf 1022431477910601798) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256777027746147745798) (lf 1294469) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825639465) (lf 95668115800110) (lf 3825639465) (lf 3825639465)) (node (lf 14295802005) (lf 963883575995449422) (lf 14295802005) (lf 14295802005)) (node (lf 13872496543863466164312) (lf 8560226075896518934540) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1297089471120080912) (lf 17046741118) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 105015844126878) (lf 112161729380396) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909938767) (lf 9371981942711529554020) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 140747421237268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3457359) (lf 7969840213335401267248) (lf 1384583)) (node (lf 1417261) (lf 139648580960284) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 98962489688116) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 3449251) (lf 1153030369411907652) (lf 5435957263)) (node (lf 7583703087) (lf 113256140750876) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 17046683744) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 17181728862) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 138549069406332) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 963883580558852174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804250415255) (lf 963886876006727764) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690684) (lf 1153018271159943182) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88253503491431971867082756) (lf 113258623877198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 954857687056285740) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1022424876948422668) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 1153040261929697302) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 140747823890458) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 8926265434) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747289283) (lf 11677728814) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 140754333843470) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403029131) (lf 3440987) (lf 140749300285488) (lf 10403029131)) (node (lf 130304812916909) (lf 918833285130780700) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921925) (lf 138550948364346) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 140754334122032) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570224147) (lf 125353386082309) (lf 5570224147) (lf 5570224147)) (node (lf 837768498751226002) (lf 7516930076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839167571) (lf 7896161328929044070458) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 6493947545257412608012) (lf 8121131109) (lf 8121131109))) (node (node (lf 102265185853586) (lf 95666572230702) (lf 102265185853586) (lf 102265185853586)) (node (lf 33539064438813) (lf 126454441230432) (lf 33539064438813) (lf 33539064438813)) (node (lf 103972048137830297584074776) (lf 9371972927815693402198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153061709118554302) (lf 6493992585651732906004) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 172037) (lf 3473723) (lf 1153040262869221412) (lf 172037)) (node (lf 7046897705) (lf 139646903238752) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 95663954804782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 140754333892628) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112711552835723) (lf 3506533) (lf 936849883871707192) (lf 112711552835723)) (node (lf 61026184060967) (lf 786460) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758931085) (lf 138552290541646) (lf 13758931085) (lf 13758931085)) (node (lf 8523735143) (lf 140754334220348) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840614172431630340) (lf 125351036682245) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 8053981212) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 112157703012428) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523817079) (lf 7305739392490930634764) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031887) (lf 14228168788) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551150198964) (lf 783720899202629676) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980287693) (lf 125351842578528) (lf 16980287693) (lf 16980287693)) (node (lf 3227913) (lf 7674692292762348781588) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3211591) (lf 6936804530807277813808) (lf 204807)) (node (lf 3959808043) (lf 102265185058844) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 9297996781644673400884) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1022425977399590938) (lf 909421) (lf 909421))) (node (node (lf 113810124955787) (lf 3457393) (lf 1153035866433257532) (lf 113810124955787)) (node (lf 131404458746023) (lf 927853678659469340) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 786522) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 1022435876628267088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118208171548823) (lf 113260301967438) (lf 118208171548823) (lf 118208171548823)) (node (lf 11511308765289616048152) (lf 14228373588) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587207) (lf 1144027563506221134) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496542763149099064) (lf 140746884366348) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2886000675) (lf 1026922978548154426) (lf 2886000675) (lf 2886000675)) (node (lf 4228358201) (lf 125355869110316) (lf 4228358201) (lf 4228358201)) (node (lf 12913288357932668993614) (lf 138546787582064) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3342673) (lf 8560145030894435418160) (lf 1384581)) (node (lf 26941055082509) (lf 837764092583575580) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 1135006070466150452) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 1022425978204897318) (lf 1958115) (lf 1958115))) (node (node (lf 401425) (lf 3187075) (lf 1153049061109858372) (lf 401425)) (node (lf 91882494582086001678942224) (lf 1144027563506122780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 138553766936676) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 6493893502061884063756) (lf 2007267) (lf 2007267))) (node (node (lf 5973155865) (lf 783720902088310828) (lf 5973155865) (lf 5973155865)) (node (lf 103916399648923) (lf 1135020366399242318) (lf 103916399648923) (lf 103916399648923)) (node (lf 972895731106496662) (lf 1035944469373648980) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249050813) (lf 1153025967741452302) (lf 17249050813) (lf 17249050813))) (node (node (lf 99517413499043) (lf 1026933973664432206) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 963864886311043116) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 124803965763596) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 6936768489915630878746) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7674692296060883664922) (lf 155653)) (node (lf 125906229502117) (lf 116557159006292) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1135001672419639340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705543946405) (lf 1022401787338113038) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1384601) (lf 3539285) (lf 7674737344151785357360) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1135001672419213340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996995) (lf 1035926877858742324) (lf 5167996995) (lf 5167996995)) (node (lf 1859755) (lf 1022418282294476848) (lf 1859755) (lf 1859755))) (node (node (lf 14026940559) (lf 3441021) (lf 1153049061244076102) (lf 14026940559)) (node (lf 797232803100295312) (lf 116556286296092) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901350691461298454544) (lf 983152) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 6493920523659648335884) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 94564442800133) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 116558836662356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1026938369496268886) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 140747018584078) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204359) (lf 3457327) (lf 8560081973902582349860) (lf 1204359)) (node (lf 1035923583015338118) (lf 125351037239301) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 138550143057966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 1022413882368851988) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 13624270987) (lf 3318163) (lf 7969840217733447778360) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1026919677798285340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386380) (lf 13690994764) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 1022435875017654328) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 98959536390151) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 7516979228) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 102261024571450) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 8559982881516640485388) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946378253) (lf 954862082686615559) (lf 1946378253) (lf 1946378253)) (node (lf 4094009373) (lf 125354929750116) (lf 4094009373) (lf 4094009373)) (node (lf 977398781112287384) (lf 126450683084890) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249059068) (lf 6789194534027151147028) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1351813) (lf 3408193) (lf 8560081975002093977638) (lf 1351813)) (node (lf 11879653541) (lf 125353252028516) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 1144009971320225838) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738633) (lf 1022431474689376278) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891447050372) (lf 3457383) (lf 1153040264211398712) (lf 918828891447050372)) (node (lf 105015240155307) (lf 16912449564) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 14227996756) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449731119) (lf 1022425980218163268) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 8926461980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 783720903766032428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 1026932873280389196) (lf 14295916693) (lf 14295916693)) (node (lf 7986798679) (lf 7969840193544191967244) (lf 7986798679) (lf 7986798679))) (node (node (lf 104464276209806) (lf 786439) (lf 104464276209806) (lf 104464276209806)) (node (lf 8523341883) (lf 98967589650476) (lf 8523341883) (lf 8523341883)) (node (lf 16913170636) (lf 8053981280) (lf 16913170636) (lf 16913170636)) (node (lf 3195149) (lf 1153030366190682132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3375437) (lf 828759094768107568) (lf 598033)) (node (lf 11611234443) (lf 10603937820) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 927840486801653812) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 1022408385884373028) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3391859) (lf 1153049060572987452) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 112157702848540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656526) (lf 16912449626) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958547) (lf 140752723771472) (lf 958547) (lf 958547))) (node (node (lf 963857191877664902) (lf 10603986951) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416516248) (lf 1294456) (lf 12416516248) (lf 12416516248)) (node (lf 52232641372183) (lf 1035941171509903438) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072827) (lf 8559982882616152113166) (lf 2072827) (lf 2072827))) (node (node (lf 12013854883) (lf 112156629106693) (lf 12013854883) (lf 12013854883)) (node (lf 516145) (lf 9297996777246626889772) (lf 516145) (lf 516145)) (node (lf 1585320401457315920) (lf 1022401787203895308) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162391) (lf 1153018271696814102) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 8560145018799807512602) (lf 548871)) (node (lf 8412526040113556504708) (lf 117656670437462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 810743596881182766) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 1022420479036063758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1138699) (lf 3178841) (lf 936845485825196080) (lf 1138699)) (node (lf 97318390292621) (lf 963865983540641820) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 116560715481146) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 1130506872374657072) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 936845489248256140) (lf 3359103) (lf 140751447769168) (lf 936845489248256140)) (node (lf 1466419) (lf 1026938369496236060) (lf 1466419) (lf 1466419)) (node (lf 114912791199944) (lf 17046683768) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 50031738724379) (lf 94566926385196) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 1035945572643422294) (lf 1548349) (lf 1548349)) (node (lf 66526963769429) (lf 1035945568885276758) (lf 66526963769429) (lf 66526963769429)) (node (lf 115457101795695841518534718) (lf 6493947549655459119124) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1153022670682914852) (lf 1335435)) (node (lf 3825541159) (lf 126452897726560) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 918829989012013102) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 1130511268542185492) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3473761) (lf 7674701319752812838968) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1135006070465789980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 138552156323916) (lf 13758980237) (lf 13758980237)) (node (lf 16980484269) (lf 1022424880169648188) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 1105948) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 1035953265466703900) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 1026922977675739194) (lf 14430134467) (lf 14430134467)) (node (lf 16980549861) (lf 6936768482219049484300) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 1026919677798285319) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 138549069316216) (lf 68723570810909) (lf 68723570810909)) (node (lf 119311240331416) (lf 139646433230938) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260675) (lf 7674638249566820237332) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3178821) (lf 1153024869840420902) (lf 188423)) (node (lf 15637815465) (lf 126452763656294) (lf 15637815465) (lf 15637815465)) (node (lf 8486430125394151096454) (lf 113261777895476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 140754333909014) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961593089371192508422) (lf 3457387) (lf 7674701321951836094524) (lf 9961593089371192508422)) (node (lf 131403519221927) (lf 954865381221548060) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465414) (lf 14362034262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 1044959921273897028) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087250813060) (lf 139646432673799) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 11678236718) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1144026463994773580) (lf 134704738771141) (lf 134704738771141)) (node (lf 139654554501334) (lf 1153029266142167052) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 794653) (lf 1089648) (lf 794653) (lf 794653)) (node (lf 140200551866543) (lf 810742497369554988) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690001999) (lf 1144052852273938528) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326221) (lf 972858889681436692) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 7231970450385677025328) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 10604118044) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 963869282746941492) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 1022424878559035428) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3375481) (lf 1153049060707205182) (lf 1140973581)) (node (lf 1450033) (lf 954876376337989660) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 917600) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 140751984681048) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 10604306544) (lf 3825410071) (lf 3825410071)) (node (lf 32439015923739) (lf 927853684028194892) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748119) (lf 963886874932985940) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 1153012773601722382) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 55528357437477) (lf 112159112495180) (lf 55528357437477) (lf 55528357437477)) (node (lf 466993) (lf 927836088755142700) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 1022418279878557708) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 1153030366324899862) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 8560226083593100328986) (lf 286739)) (node (lf 88859811084653856798556166) (lf 117656670568534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 116559910174766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1022435872199081998) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812062219) (lf 3342681) (lf 8560262124484747264048) (lf 1812062219)) (node (lf 97318390243469) (lf 95665028186140) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 126456320278586) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 140749300326448) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 3473791) (lf 1153049062452035672) (lf 3422724115)) (node (lf 12148170899) (lf 1144031961552699420) (lf 12148170899) (lf 12148170899)) (node (lf 114912791167120) (lf 918836586081779770) (lf 114912791167120) (lf 114912791167120)) (node (lf 9224480056518695862450) (lf 1153002877862707212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776331) (lf 1026916381478387758) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107771) (lf 10604183642) (lf 8389107771) (lf 8389107771)) (node (lf 66526963769369) (lf 8486529212276024311894) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061709118619886) (lf 7674539170375017906196) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1597603) (lf 3359035) (lf 8560226089090658467876) (lf 1597603)) (node (lf 7046766629) (lf 8053850119) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 9371873826633658515502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 124804502634516) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 1153025970560024632) (lf 81000833945388945089052676)) (node (lf 34637904994347) (lf 14227767324) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906513101) (lf 126457662455886) (lf 15906513101) (lf 15906513101)) (node (lf 8523751535) (lf 1022435875286089788) (lf 8523751535) (lf 8523751535))) (node (node (lf 46732801187861) (lf 117653515763717) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 126451354222620) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 954875277631717452) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547829) (lf 1153018271025725452) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537050976269) (lf 12483338298) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 7527055302971760164908) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696389844702937114) (lf 8053981274) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 8560117993903508357140) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3293509) (lf 1153040263003439142) (lf 1237127)) (node (lf 3154485291) (lf 94568603549724) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 12080382004) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1022418280818081818) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124972175) (lf 3375473) (lf 1153030368875036732) (lf 113810124972175)) (node (lf 96218744414351) (lf 102262098051100) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 14362280022) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 1022435875957178438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1252047977019793414) (lf 1294471) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 8120639541) (lf 12080889908) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 963883576398102606) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 1153035863212032012) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (node (lf 139650796044462) (lf 117659287601196) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451415) (lf 1135032458745413732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 1153049057888632852) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3211601) (lf 846773493277622320) (lf 1646727)) (node (lf 26941055131685) (lf 783720896249823260) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 1144013269855060020) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429))) (node (node (lf 139277) (lf 3473785) (lf 8560226106682844512324) (lf 139277)) (node (lf 7583703085) (lf 1026933971449659420) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192783) (lf 126459138850916) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 17181925470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 139648581017726) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 113260301598798) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 118211661586583) (lf 963886876543598676) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347516) (lf 6936804512115580141582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274378863047984037892) (lf 113256140750853) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033730115) (lf 963864884297777196) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1022425976460066828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244315) (lf 140747555454998) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1153049058291286042) (lf 1138821)) (node (lf 783718705347707014) (lf 125353251864666) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840311491) (lf 125356003328046) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1022399588717477908) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476770955) (lf 3473755) (lf 1153049059767681072) (lf 11476770955)) (node (lf 130304007577741) (lf 927840484519739420) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 113263388508236) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 1022420481854636088) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 126452897726469) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8053800988) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 954865382027067450) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 6789095450437302304780) (lf 8121131093) (lf 8121131093))) (node (node (lf 102265185853578) (lf 95666438078510) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570860061) (lf 10604118112) (lf 68723570860061) (lf 68723570860061)) (node (lf 103972048137830297449857048) (lf 1035945569556414550) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1148555360443678910) (lf 6936714443421567451156) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 303109) (lf 3506491) (lf 140748494979108) (lf 303109)) (node (lf 11342766245) (lf 1035953267547095140) (lf 11342766245) (lf 11342766245)) (node (lf 118211393167559) (lf 1035923578652721198) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243881) (lf 1022418280549646358) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112711552868493) (lf 3539301) (lf 8560226100085774745656) (lf 112711552868493)) (node (lf 34637904994319) (lf 15301640220) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906480269) (lf 139651802185806) (lf 15906480269) (lf 15906480269)) (node (lf 7449927759) (lf 1022424880303865918) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840616371656237060) (lf 125353251864604) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025317) (lf 139646433361948) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486623812) (lf 1135019264605683788) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 8560117989505461846028) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014031999119) (lf 14362386518) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198956) (lf 783720899605282860) (lf 138551150198956) (lf 138551150198956)) (node (lf 1736908) (lf 1144039658134208608) (lf 1736908) (lf 1736908)) (node (lf 3260681) (lf 846758100114833428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335879) (lf 3227975) (lf 7231952435987167510576) (lf 335879)) (node (lf 3154468875) (lf 112160789856284) (lf 3154468875) (lf 3154468875)) (node (lf 7047028807) (lf 7600977391653600460852) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 1022431474957811738) (lf 893027) (lf 893027))) (node (node (lf 113811198697611) (lf 3482023) (lf 972880879913992252) (lf 113811198697611)) (node (lf 131403384938639) (lf 963882476215304220) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 15301640282) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488242360368) (lf 114355853836368) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118208171532435) (lf 116558836834388) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 14362591318) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775721031) (lf 1026933971449806926) (lf 52232775721031) (lf 52232775721031)) (node (lf 1024123) (lf 1153049057351761932) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 102263507779642) (lf 11208532131) (lf 11208532131)) (node (lf 4228358193) (lf 126455380754476) (lf 4228358193) (lf 4228358193)) (node (lf 53332690018385) (lf 124807724097604) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227925) (lf 1153012774138593302) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646725) (lf 3375445) (lf 1153025970023153712) (lf 1646725)) (node (lf 33538393350157) (lf 963864884028997660) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 1144013269855109172) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 1022431475763118118) (lf 2056431) (lf 2056431))) (node (node (lf 663569) (lf 3219847) (lf 8560226107782356140102) (lf 663569)) (node (lf 97318524526761) (lf 963886874261880860) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192777) (lf 139653278580836) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 7674485122781442850828) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 783720902222528556) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 1144027565653999694) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108004270019068054) (lf 116555749523540) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549821) (lf 1153029266276384782) (lf 16980549821) (lf 16980549821))) (node (node (lf 125905692565667) (lf 113258758275150) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 9371909854331165917228) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132901) (lf 1044959917515800588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244321) (lf 1153018271965249562) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 7969840201240773361690) (lf 548869)) (node (lf 6641602578041397330052) (lf 116556286296071) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1144008871808598060) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1022407284896333838) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1646745) (lf 3359063) (lf 8560181059691454447664) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 11677319196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 1035926878395613236) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 846773493613166640) (lf 2056395) (lf 2056395))) (node (node (lf 11879456909) (lf 3473789) (lf 8560262142076933308496) (lf 11879456909)) (node (lf 97318457409680) (lf 1144030862041055260) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553901350691461164236816) (lf 16912449648) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023603) (lf 6789068428839538032652) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 94566926254124) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 116558836727892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348821) (lf 117655261102166) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 1153049057485979662) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3309873) (lf 1153018272636338212) (lf 1335431)) (node (lf 1384489) (lf 125353251864672) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 837765194645454894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 1022418280415428628) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3375457) (lf 846777891324133432) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1035926877187244060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027432139) (lf 126457528238156) (lf 14027432139) (lf 14027432139)) (node (lf 15906676941) (lf 1044959920468590648) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 229381) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 8053850140) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430150867) (lf 102262098362426) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 1153006176397639692) (lf 7852564565) (lf 7852564565))) (node (node (lf 4093878299) (lf 98962489376773) (lf 4093878299) (lf 4093878299)) (node (lf 8389107757) (lf 126454441377894) (lf 8389107757) (lf 8389107757)) (node (lf 119311374647448) (lf 7516979290) (lf 119311374647448) (lf 119311374647448)) (node (lf 2105598) (lf 6936768486617095995412) (lf 2105598) (lf 2105598)))) (node (node (node (lf 1613957) (lf 3522881) (lf 1153018272770555942) (lf 1613957)) (node (lf 12416524453) (lf 125352379449351) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 8486529190285791756334) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 1022435872735952918) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828891648401540) (lf 3260777) (lf 1044936275599802424) (lf 918828891648401540)) (node (lf 97318524510351) (lf 17046683676) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 14228062292) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 1022431477776384068) (lf 17114718439) (lf 17114718439))) (node (node (lf 954846693886673028) (lf 8053293063) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424759972) (lf 94568603975724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368581) (lf 1035940071998275660) (lf 14564368581) (lf 14564368581)) (node (lf 17114783975) (lf 846753702068322316) (lf 17114783975) (lf 17114783975))) (node (node (lf 104464276177038) (lf 1106016) (lf 104464276177038) (lf 104464276177038)) (node (lf 8523341871) (lf 6862999537914772619308) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034775) (lf 138546787516512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 936830092662407188) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335897) (lf 3391821) (lf 8560118009296671146032) (lf 335897)) (node (lf 11745452195) (lf 10603986972) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 954862083492184116) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1022413883442593828) (lf 909355) (lf 909355))) (node (node (lf 7600842271574581174406) (lf 3424627) (lf 936853182406590526) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 112158239719452) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416623758) (lf 17046683738) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958515) (lf 140754334384208) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 125354929856612) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 16912728188) (lf 101716906541208) (lf 101716906541208)) (node (lf 103367511432038939215151174) (lf 113257751642190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 1153006176531857422) (lf 2089211) (lf 2089211))) (node (node (lf 12013887651) (lf 112159112298572) (lf 12013887651) (lf 12013887651)) (node (lf 4094107697) (lf 918828888426643500) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 1022407284762116108) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 1153022669743390742) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 8560181047596826542106) (lf 155659)) (node (lf 8412526040113757855876) (lf 117656804655190) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 102266258800686) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1022424877082640398) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3211609) (lf 8560226095687728234544) (lf 1006739467)) (node (lf 95119232770189) (lf 95663551791132) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 117660227125306) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 1022424879364341808) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3383707) (lf 1153049061915164752) (lf 1204243)) (node (lf 3959857203) (lf 1035945568885194780) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 139654889193596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 7674512144379207122956) (lf 1859795) (lf 1859795))) (node (node (lf 10404224881745549475850) (lf 94566926450732) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4094124085) (lf 1144031963700510806) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865737) (lf 117655261151318) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358953199) (lf 6789095454835348815892) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1153024869706203172) (lf 1597579)) (node (lf 7046766631) (lf 7516979205) (lf 7046766631) (lf 7046766631)) (node (lf 56630687899719) (lf 927837187193028654) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 1022425976996937748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 24740957921293) (lf 3490145) (lf 7969849224932702535736) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 12482723868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432133) (lf 139651667968076) (lf 14027432133) (lf 14027432133)) (node (lf 15906480301) (lf 1022425979681292348) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 102263507337244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 125351842578460) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 8412643151291691417676) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 7674638245168773726220) (lf 16980549845) (lf 16980549845))) (node (node (lf 1946329101) (lf 98964972896308) (lf 1946329101) (lf 1946329101)) (node (lf 68723570745373) (lf 139648580960376) (lf 68723570745373) (lf 68723570745373)) (node (lf 52232909840411) (lf 1035953265466703962) (lf 52232909840411) (lf 52232909840411)) (node (lf 3416479) (lf 8560081965106489327636) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3195205) (lf 1153025969352065062) (lf 319495)) (node (lf 15637881001) (lf 126451891093511) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 116560312827956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 1022407285701640218) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723237347941498886) (lf 3506539) (lf 7969849227131725791292) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 963872580610506780) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 14362083414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 140752723673156) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 94568604295212) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 927837191353778222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 954876377143345230) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077785) (lf 1153030365653811212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 794649) (lf 1089656) (lf 794649) (lf 794649)) (node (lf 140200551866527) (lf 9297969755648862617644) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701911) (lf 1035953266674679908) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 8560262109091584475156) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3408207) (lf 7305757426680649449520) (lf 1187975)) (node (lf 12550758539) (lf 10604183580) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 963869284357554228) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 1022431475628900388) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 139279) (lf 3408249) (lf 7674737355146901635140) (lf 139279)) (node (lf 3288719405) (lf 963883575726948380) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 983136) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 140752723837016) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 10604290168) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 112160790020172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415303) (lf 8412679184486756958292) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 6936768483318561112078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528894308389) (lf 1135019265209892940) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441185969646010416) (lf 7896161321232462676012) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 1022420478901846028) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 1153035863883120662) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 1153035864151556122) (lf 548883)) (node (lf 10847144904496058220550) (lf 117656670634070) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926681115941660810297348) (lf 117659421818926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 1044959917650018318) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2885902347) (lf 3359067) (lf 1153040263674527792) (lf 2885902347)) (node (lf 130304007577765) (lf 12080021532) (lf 130304007577765) (lf 130304007577765)) (node (lf 927853687049044106) (lf 12483166266) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584194605) (lf 140752723509296) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 3506559) (lf 140753058463838) (lf 1812127763)) (node (lf 12550824099) (lf 6443188252) (lf 12550824099) (lf 12550824099)) (node (lf 114912656949392) (lf 927843784262795322) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007157) (lf 6493929530858903093260) (lf 2007157) (lf 2007157))) (node (node (lf 837756402512576650) (lf 1035923578652311559) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064504365) (lf 138549069316186) (lf 33539064504365) (lf 33539064504365)) (node (lf 103971162662587912732344344) (lf 1026938370301657174) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445881521099734106302) (lf 8559982885914686996500) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 1153035864822644772) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 138546787385349) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 963865984212058158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1044959918052671508) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 1153029269094957112) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 14362001436) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432077) (lf 13825343566) (lf 14027432077) (lf 14027432077)) (node (lf 7584211023) (lf 124807186989116) (lf 7584211023) (lf 7584211023))) (node (node (lf 83417800140907063963435012) (lf 117653515763719) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 126451891093532) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 963882476886474828) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443416757) (lf 6936804511016068513804) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 13691297868) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 7600842279266732589100) (lf 139100905971885) (lf 139100905971885)) (node (lf 12765696388194831515674) (lf 138546787516506) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 1153022669609173012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3342661) (lf 140748629196838) (lf 1368199)) (node (lf 3959791659) (lf 98966650126364) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 139650057355316) (lf 4899528773) (lf 4899528773)) (node (lf 128108541313192) (lf 1022420479841370138) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113811198713999) (lf 3408241) (lf 7969930291925018607676) (lf 113811198713999)) (node (lf 105015105904783) (lf 102262634922012) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 138552827412566) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 1044959921408114758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 87421443301523) (lf 102265185689658) (lf 87421443301523) (lf 87421443301523)) (node (lf 66524279119913) (lf 13691502668) (lf 66524279119913) (lf 66524279119913)) (node (lf 9002984002601856041108) (lf 9371909873022863589454) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466033208) (lf 8560262104693537964044) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2617548835) (lf 954865384510095418) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044446) (lf 11543461932) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364451407) (lf 1135033558256975974) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 1153006177068728342) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187973) (lf 3244369) (lf 8560136023695180660784) (lf 1187973)) (node (lf 24741897609229) (lf 810742494416699420) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012101) (lf 1035926877187604532) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1022420480646676518) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 3506553) (lf 1153035866970128452) (lf 3288473613)) (node (lf 7583703081) (lf 113257214492700) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434513) (lf 15301738596) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023669) (lf 140753059471464) (lf 2023669) (lf 2023669))) (node (node (lf 466969) (lf 139648580960263) (lf 466969) (lf 466969)) (node (lf 105016045559987) (lf 113260301647950) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804116066455) (lf 116555749474388) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050869) (lf 1153022669206519822) (lf 17249050869) (lf 17249050869))) (node (node (lf 88255274414891845003001860) (lf 113258623926350) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97322144410151951708749891) (lf 963864884700430380) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 1022431474018287628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277083) (lf 1153049058022850582) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 1153012775078117412) (lf 1204357)) (node (lf 8486285992611741450374) (lf 8926396506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377182403) (lf 126455514972206) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 1022401787740766228) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624254603) (lf 3490139) (lf 7010609525898806263864) (lf 13624254603)) (node (lf 103915460010125) (lf 954862082686615580) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 116561923440716) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 1022424879901212728) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 8926461959) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 139646433181724) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 954865383637680186) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 6936669403027247153164) (lf 8121131061) (lf 8121131061))) (node (node (lf 102264984453258) (lf 12080685108) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094074925) (lf 138549069316192) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 1035945570093285462) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249059068) (lf 7231862348601457147924) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 565253) (lf 3522875) (lf 1153049058962374692) (lf 565253)) (node (lf 11879653543) (lf 1035953267681312868) (lf 11879653543) (lf 11879653543)) (node (lf 127007486189767) (lf 95665028595758) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 1022420479572934678) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774698310208405636) (lf 3359079) (lf 1153035866164822072) (lf 774698310208405636)) (node (lf 34637770711055) (lf 15435874332) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 14227816532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 1022431477373730878) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 125351036682247) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 138546787581980) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 1144026463994642508) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147479) (lf 1153022669072302092) (lf 8121147479) (lf 8121147479))) (node (node (lf 855771350710796430) (lf 1089626) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 138551150149804) (lf 783720901215895596) (lf 138551150149804) (lf 138551150149804)) (node (lf 2064596) (lf 126451354222688) (lf 2064596) (lf 2064596)) (node (lf 3293449) (lf 8560136008302017871892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598023) (lf 3260743) (lf 7305739412282139934768) (lf 598023)) (node (lf 11745468587) (lf 113260301500444) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 918833286473154612) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022435873004388378) (lf 893003) (lf 893003))) (node (node (lf 113811198828687) (lf 3506545) (lf 8560262131081817030716) (lf 113811198828687)) (node (lf 131404458745999) (lf 112156226453532) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656582) (lf 15435874394) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312604388730732592) (lf 124808529166416) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 711652314142883974) (lf 10604290138) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416614568) (lf 1294432) (lf 12416614568) (lf 12416614568)) (node (lf 52232775720983) (lf 1035941170838765646) (lf 52232775720983) (lf 52232775720983)) (node (lf 1040507) (lf 1153002877996924942) (lf 1040507) (lf 1040507))) (node (node (lf 11476967587) (lf 102263507845178) (lf 11476967587) (lf 11476967587)) (node (lf 516157) (lf 11543642156) (lf 516157) (lf 516157)) (node (lf 6510338137) (lf 1022395190134030348) (lf 6510338137) (lf 6510338137)) (node (lf 3277077) (lf 6789194535126662774806) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253521) (lf 3391829) (lf 7969876242132420296752) (lf 1253521)) (node (lf 33538124849165) (lf 94564442800156) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 8486529193584326639668) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 1022435873809694758) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3375485) (lf 1153035867104346182) (lf 5436219409)) (node (lf 97318524526737) (lf 116554675683356) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192721) (lf 15435956326) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007219) (lf 1152999579327774732) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 810742499852582956) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 116558836531284) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076770979996205891734) (lf 116556286525524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980484285) (lf 1153030365788028942) (lf 16980484285) (lf 16980484285))) (node (node (lf 125906229436579) (lf 113258624122958) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 94564443177004) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 140752723214348) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277089) (lf 6936804518712649908250) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 8560136011600552755226) (lf 90119)) (node (lf 8412490009117514285188) (lf 117656670388310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042021443) (lf 1135001672419770412) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 1022408384407977998) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646761) (lf 3408215) (lf 1153030368069730352) (lf 1646761)) (node (lf 97318390292645) (lf 918829986595848220) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 98964100481076) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 1022420481317765168) (lf 2056363) (lf 2056363))) (node (node (lf 14026940557) (lf 3506557) (lf 1153040265822011472) (lf 14026940557)) (node (lf 97318457376912) (lf 117653784674332) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858317001) (lf 17046683760) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 6936642381429482881036) (lf 2056419) (lf 2056419))) (node (node (lf 972878684850667668) (lf 94567060471852) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224218816401005428890) (lf 117658348109910) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882133) (lf 1144031961552732246) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 6789077440436839301140) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597575) (lf 3375413) (lf 6936804524210208047140) (lf 1597575)) (node (lf 2751782949) (lf 125351037239303) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 7600977388355065577518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 1022420479438716948) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3408225) (lf 8560136028093227171896) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 98963563118620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 13691125836) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 140752723574840) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 1089564) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 138546787385372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 1135009369001033786) (lf 14295916739) (lf 14295916739)) (node (lf 7852564533) (lf 1153011673955860492) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 98965106982964) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107741) (lf 1144040759793533030) (lf 8389107741) (lf 8389107741)) (node (lf 977398781112287384) (lf 8053850202) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2105596) (lf 7010555462912068419604) (lf 2105596) (lf 2105596)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8560118003799113007142) (lf 1105927)) (node (lf 15637749925) (lf 126452763590758) (lf 15637749925) (lf 15637749925)) (node (lf 127008023109831) (lf 1135002771931398190) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 1044959918186889238) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3359083) (lf 140749837156408) (lf 1171471)) (node (lf 105015240155303) (lf 918836583665713180) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 138552693194836) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911055) (lf 1022435875822960708) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230218758660702340) (lf 139646432673797) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 94568604106796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449557) (lf 1035940072535146572) (lf 16443449557) (lf 16443449557)) (node (lf 17114783959) (lf 8560136003903971360780) (lf 17114783959) (lf 17114783959))) (node (node (lf 855771350710796430) (lf 15301910628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705583) (lf 7527082324569524437036) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 139646433362016) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 8560226080294565445652) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598041) (lf 3440973) (lf 1153022671488221232) (lf 598041)) (node (lf 12550791339) (lf 125354929586204) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 954862085102796852) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 1022418281489170468) (lf 811051) (lf 811051))) (node (node (lf 7600842271574514024582) (lf 3473779) (lf 1153035866567475262) (lf 7600842271574514024582)) (node (lf 8781505959783715618958) (lf 1135019264605519900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 15301640288) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974947) (lf 124809066037336) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 126454441500774) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 102265185370170) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 1135020364117442638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 1153011674090078222) (lf 2056379) (lf 2056379))) (node (node (lf 8338730055520019054755) (lf 1026932874152804428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 499769) (lf 918828889500385324) (lf 499769) (lf 499769)) (node (lf 843875) (lf 1022408384273760268) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 1153024868766679062) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 1153030366593335322) (lf 286731)) (node (lf 1368103) (lf 1026938371710943318) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 112161863598126) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1022425976594284558) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3227993) (lf 1153035865627951152) (lf 1812045835)) (node (lf 103915460059277) (lf 95663954444316) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 12482986042) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 1022431476434206768) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 3408255) (lf 1044953867785846872) (lf 1543675923)) (node (lf 12550840499) (lf 117655261069340) (lf 12550840499) (lf 12550840499)) (node (lf 941365585509941392) (lf 7600977394952135344186) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 666609716973174796) (lf 1859763) (lf 1859763))) (node (node (lf 10404368996933625331722) (lf 1135001673023848492) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4094124077) (lf 10603987034) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865689) (lf 1135024762163822678) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358953151) (lf 6936669407425293664276) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335443) (lf 3277113) (lf 1153029267752779812) (lf 1335443)) (node (lf 3288670245) (lf 8926396512) (lf 3288670245) (lf 3288670245)) (node (lf 56630151012419) (lf 927837188266770478) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076870067985174806694) (lf 1022431474555158548) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217805837) (lf 3514795) (lf 855785090578890808) (lf 42334217805837)) (node (lf 1433647) (lf 13690830876) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 13825163342) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1022431477239513148) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 113254932381701) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 125352379449372) (lf 101716973740181) (lf 101716973740181)) (node (lf 963886882651390098) (lf 927853681478058060) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16980549813) (lf 7969786150348663422988) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093878293) (lf 98964972961844) (lf 4093878293) (lf 4093878293)) (node (lf 103916399665325) (lf 1144052854421438588) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696389844703002698) (lf 125352379449434) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 1153018271562596372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3227973) (lf 1153035864956862502) (lf 581639)) (node (lf 8560118009301034123428) (lf 138547391594608) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486466157489772093574) (lf 117659824472116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541542568) (lf 1022408385213284378) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9961593105863934074886) (lf 3539307) (lf 1153025970828460092) (lf 9961593105863934074886)) (node (lf 131404458762415) (lf 102260621656092) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300615) (lf 126458199326806) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 140754334285892) (lf 16040714415) (lf 16040714415))) (node (node (lf 1252013892092182534) (lf 95668115922990) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515577) (lf 95668115734574) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 954876378217087054) (lf 134704738771093) (lf 134704738771093)) (node (lf 66527500640313) (lf 936825694615896076) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 794641) (lf 16912523388) (lf 794641) (lf 794641)) (node (lf 140200551768223) (lf 102266124582956) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825498701903) (lf 9298194966416557129828) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 1153040261795479572) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3440975) (lf 7674692308155511570480) (lf 1253511)) (node (lf 6862972516324592599178) (lf 138549069316124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 9371909858729212428340) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 1044959919126413348) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3424633) (lf 8560181070686570725444) (lf 3288473615)) (node (lf 62125695688749) (lf 113255738097692) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 16912449632) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 127558583386206) (lf 811059) (lf 811059))) (node (node (lf 204821) (lf 10604306552) (lf 204821) (lf 204821)) (node (lf 94905178124558541550665754) (lf 1035940075085283404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 8486466160781729382484) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 7674638246268285353998) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 55528894341157) (lf 963883578881130574) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 954857686519414828) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 1022421578413490188) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 972859989193064470) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 1153040262198132762) (lf 548899)) (node (lf 10847144907794660253702) (lf 117655797940231) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681115943860034904068) (lf 11677679662) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 140752723230734) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3391835) (lf 1044931877553291312) (lf 9597722763)) (node (lf 103915728511117) (lf 837768490630152220) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 12483231802) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 140749300523056) (lf 8389501029) (lf 8389501029))) (node (node (lf 3422740499) (lf 3539327) (lf 3422740499) (lf 3422740499)) (node (lf 12550824083) (lf 125351037190172) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 927843785336537146) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 1153003977374351372) (lf 8389599349) (lf 8389599349))) (node (node (lf 86871821664394) (lf 95666438012974) (lf 86871821664394) (lf 86871821664394)) (node (lf 33539064504349) (lf 139648580960346) (lf 33539064504349) (lf 33539064504349)) (node (lf 103972048106303450790821912) (lf 1026938370838528086) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153061709118619838) (lf 1153006176934510612) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 106501) (lf 3440955) (lf 8560262117887677497380) (lf 106501)) (node (lf 7046832169) (lf 138547391594592) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 963865985285799982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 140752723279892) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000834017453136398098436) (lf 3457381) (lf 7969930289725995352120) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 737308) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 13825409102) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 1044959920737026108) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980732527781374738436) (lf 6442680327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 1144040757645852700) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1026932871938179148) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 7010591487311040937996) (lf 2023543) (lf 2023543))) (node (node (lf 105014032031895) (lf 13825515598) (lf 105014032031895) (lf 105014032031895)) (node (lf 103916332548268) (lf 7895990184446622285868) (lf 103916332548268) (lf 103916332548268)) (node (lf 104576584825607806998102042) (lf 1035953265466703968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 7010609506107596963860) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3162439) (lf 1153049059096592422) (lf 1630343)) (node (lf 3154468899) (lf 1294364) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 837768493180338228) (lf 5436416071) (lf 5436416071)) (node (lf 128108407095464) (lf 1022424877887946778) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 96217938911371) (lf 3441009) (lf 936852082894962748) (lf 96217938911371)) (node (lf 105015105872015) (lf 1135009369000722460) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 139652339056726) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992432) (lf 140752723689542) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118207768879251) (lf 113260301951054) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639513) (lf 13825720398) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 113256140849230) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 1153040261258608652) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2885984291) (lf 102261024309253) (lf 2885984291) (lf 2885984291)) (node (lf 139650795946142) (lf 11543511084) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364418639) (lf 1135033558257041510) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 1153011674626949142) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253509) (lf 3260753) (lf 1153024870511509552) (lf 1253509)) (node (lf 33538393350181) (lf 11543085084) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 98963563479092) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 1022424878693253158) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3539321) (lf 140750642462788) (lf 5435957261)) (node (lf 7583703057) (lf 113257751363612) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 15301804132) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056437) (lf 140754334580840) (lf 2056437) (lf 2056437))) (node (node (lf 729113) (lf 139648581034110) (lf 729113) (lf 729113)) (node (lf 105016045559963) (lf 113260301844558) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108004270019068102) (lf 1026937269984690260) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249050861) (lf 1153024868229808142) (lf 17249050861) (lf 17249050861))) (node (node (lf 88255274414894044227608580) (lf 1026933971449659397) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 963864885774172204) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1022435872064864268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 6789194537325686030362) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 6789194542823244169252) (lf 1335429)) (node (lf 1035920284480454790) (lf 8926462042) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377247941) (lf 11677859886) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288167) (lf 1022407285298987028) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403045515) (lf 3539291) (lf 7231970454783723536440) (lf 10403045515)) (node (lf 130303739076749) (lf 98962086723612) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1022425979412856888) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013707411) (lf 10603429895) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 125351037239324) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151171) (lf 963872580879171642) (lf 5839151171) (lf 5839151171)) (node (lf 8389566565) (lf 7674539165976971395084) (lf 8389566565) (lf 8389566565))) (node (node (lf 837756402512576650) (lf 837768495663366196) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094074909) (lf 139648580960352) (lf 4094074909) (lf 4094074909)) (node (lf 119311441764505) (lf 117655798153302) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249059068) (lf 1153011674492731412) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1155205) (lf 3350935) (lf 6789194543922755797030) (lf 1155205)) (node (lf 12416524455) (lf 125353251962980) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 95665565466670) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 1022424877619511318) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918813498284261508) (lf 3408231) (lf 972878680890736696) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 917532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1695823) (lf 14227865684) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 1044959920871243838) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283283) (lf 8926396444) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996881045) (lf 139646433427484) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368595) (lf 8486529206778466173004) (lf 14564368595) (lf 14564368595)) (node (lf 8523800679) (lf 7010609501709550452748) (lf 8523800679) (lf 8523800679))) (node (node (lf 87421510402190) (lf 786437) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564735) (lf 9297942734051098345516) (lf 1564735) (lf 1564735)) (node (lf 2064588) (lf 126451891093600) (lf 2064588) (lf 2064588)) (node (lf 3326217) (lf 1153024868632461332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204817) (lf 3293511) (lf 7674674293757002055728) (lf 204817)) (node (lf 11611234467) (lf 116558836432924) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 918833287546896436) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1044959918455324698) (lf 892971) (lf 892971))) (node (node (lf 6420178585566483398790) (lf 3539313) (lf 1153040264479834172) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 112156629106716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936862535504150670) (lf 917594) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974965) (lf 1044959922079203408) (lf 974965) (lf 974965))) (node (node (lf 7895918115861830975622) (lf 10604306522) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416614552) (lf 15302115428) (lf 12416614552) (lf 12416614552)) (node (lf 65426915254343) (lf 113257214640206) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007707) (lf 6124994650483552600078) (lf 1007707) (lf 1007707))) (node (node (lf 12013838499) (lf 1135009369605242938) (lf 12013838499) (lf 12013838499)) (node (lf 4228325425) (lf 11543707692) (lf 4228325425) (lf 4228325425)) (node (lf 6510338129) (lf 1022398488668962828) (lf 6510338129) (lf 6510338129)) (node (lf 3293461) (lf 6936768487716607623190) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384593) (lf 3424597) (lf 8560172052492199690288) (lf 1384593)) (node (lf 59926403915789) (lf 94565516541980) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 1026919678603984948) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 1044959919260631078) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3391869) (lf 1153040265150922822) (lf 9731956877)) (node (lf 797232803100295312) (lf 1026937269984591900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 15436021862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 5682263784414951669772) (lf 2056439) (lf 2056439))) (node (node (lf 14563877015) (lf 11543814188) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 1026937273877037140) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004270018969750) (lf 1135023662652325972) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445872513900345131196) (lf 1153035863346249742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 1026937272199315540) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 1144008871808548908) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 140754333827084) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326241) (lf 1153022670011826202) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p37402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa3ffc87903a220fc3ff525d8a0648c6918806aa46f01ac91b81f0a4b722d447889029d830f84760525982fa022210ec2c70439495e2b781c4a4ab222c3f1c8f90fc5494e461889a91c7240447186f2a483074492087e6a4a322343ecc8fb0fb1493e91f87b69b0f043c0a84d559b0e17142e385c91aa9361e6c38d610ba236426c3c5d30baa354a2ebcd570bae36026accd870b9635626a8c5cd0b9e3542926c17f02b9492e6e5918d9b52174c6c747c3a31a1f0a5e6c39f07462f32472c8f111ca1bca414c901105149263e8888f91d2223a923c7f70f9b23e43e6524583a2490e447924191d21fea91fc8fb0f8548f63e188fb0fc9360e2e48d82a477101429d523980d607cc91bc8030f6d48d62cd87bb80d61eec4485231a4621ee2919c88f246323a443a522f80a20ba2402c8e9100948b60818088a237446c1f6489d830a02220cdc7410ba614742d8889d115e20ec48a83710cca1e2a0ccc19b0052066289ec6c10e8244f2915d11f0e4219743b5522986e220f42db5227845e07c2912c0850a25488e18b83152395476e3b286cd23b520f641e8847113d48863b287450d8a1e528a0d141112922264788888a43f43d42f99034a43b0424044514d8ec2062c8a6521b908e20f2461c8db1185467e336919f1071486617682c09217242c41987858eba1e14375836ca42f451447e52158a3a17142d7521382121454908c0870611483e3b3877f0dfa0e02906c901114d482e39f86b90f05482608080e0a40f10c430948ad8dc622b2902c64f240709241b2520188ea02223f7c8f90fdd47fe3dd806aa3fb091c32a4831914620c28fdc51d0acd47e63b383cb0f3147de31086528f671ecc40a4897912e1e0a8fac6b30f05232e465866ca3e71d1c3c947ad8f5a23fa8cec4ed0db1225e3af890b121e1ecc3d688fd112e467432e8770a3e3099c34551ef862a0c5c8e5868aa3db1d9c13383cb0d9a1e6c3828388a3d7037427151d18ebe1b8c8e888aca3d31d9c13383cb0d9a0e04382879aa3a322543c187b30dbe47428dec90d112922b63af85b30b62198c8de47898eba1e22371c75b1216243c3d987ad11fa225c37147af8f5e22b2371c5b30b621974371876a8b4b16142b345a18b4202142d245278a4e14a401a457f8ece0f343cd4305a32a207a180c30500fe0c022bcc57f0e0615e28f3c493092200d28f2d1a723c71d7439f86b90f09478612586528c2f179c30b51df8bd61b1c22387490c5d477624591b2a3b70f2c3ca51d9848208ec30351d78bd617bc10e48c78f66231c33651d58cda23f448688c6a3a71ebc44e51d191fa1daa8e7c5d50eba473c3b588fd0f6622544858844a39f175424386bf0eba1b7c37187830a2216ba8e6c901112d472e247848d006914462888896a39300c40cb44018e26029c200812b0069471e1d986ab054947161638306a3870bcc36b51c18c6618528dfc8c1122146f63748782a37717b42f7803490d3236c43451b98dae46de47f890111a946d688c88d2a3671ab48bd51b18d6646be3ae8784a35b0bcc36c51ab8bd21cac3518606a353037413383c905c9469e8ca890a918323c446051a584b20afa1afc35f0cd9468e0828306a34319b444d919f91b6232a89ec75f04b20f1c0c5913d0f1546763af85af0dc61dba3c1c75d0f05466e27486d4a333096417882bea32f22548cac90d11f9208e46d8822a327086c364821e8f7723443dd461b87ee112a165c0550c360b2c10e434d808608ec0ed820886870d0c37e834ca323015411e82c7043502f601f82970179463e3ec918d91f61fe28c5c121023e1c4a8c4c30f0701461e38287110aed4616310846f22d9460e0ed8206a3030d1c1a18733048e194a8bfc3470e6a17f4212517d847a08ec152517b8ece098434551798d8e122c345516b84ba45aa8bbc03f053e12dc060516d80aa45b28bac055047e02228b9c11d028545c61e886cd07a945be08e8181028545b610f8033089945ae36482e2a2d3015c2378088a2cf0a5c1845165807e45728b1c5eb0eca1d143895161853a455a8afc33506b5457608e83390285456e8ab80bf0d5a0a928acc3770329455e01f80bc900723ec401515180aa45428aac23b00aa076c10f5153858e453a8a8c21f003e02228a7c055047a0882000c011000e000403584330f6a215e47c88568ee71ecc47e8772a29b0dcc37885b4a2971d8c351872b0efd197e23c80888cb7196c3b988fd0f6620cc470836d0cce1bca32dc65b0cbe1bcc1b688e511e220da8a4c11b02912336435866d0f5e23328a3c6cf09cd45164868832a28744d42f15141921a2292288c7ad121d142e28580810a2144fe2208034a27b44b41b8513b861e0d2a89cc1c1059a06fa302c5e90c0944de3f388e90fa121163ae86bf090e1e0c37485ae8f631ec44225135a2322292899c41b006944c6101912f8bd2107c30643a98e461a7c1d4876ca25b243c41ac901106944ae186836ca25313ac2f1512788ea1952892c75d112a225c3d987ad11fa243c3b586590f0523263ae8787121e1eb444b84850d42232437685ae91931d7436082530f0a19b4487835f920223221aec35f01060d72891c5890e7a448638e83530ea9447e3af851b0b5d447617686c1078a0fb43c2911b90824466486890aa22f172c24084310995193e03e80830611193632680870c9d) (ReplayFast.packedGroup 6 0x1edc4088210a58f0b941738265043d4b162b2888911314b0e133838081cf027c07352c1a50e4262913c699244d4afe1018344a2bb457488a52bda32e1db2486d1cd0f5a243295dc1510fc61eaa95cc7310c094ade3958604a413027c90452b5813e0382959c48511b14ac636691f2a55f1b343cc52ad8a7622e644088b88d3b1a743b5441f8d4a1cc420f860491e313ac47852ab8e2e1a7494e92a9a32e1daa90bd21706e14a9e438889aa54b1aa43bf52a38d9647ca950c58b0bc54a7e3d785e2a53b147494dc4850b5d49962dc8424a4bf121c2d7522b82460572914c71b0b161d42913c40f0be948562c48750a40f092c32a51958d961e4a437c86f111215928bfc10101c9459e12988a289bf19f426f515fa0a6184487f515da18e1d3c888515b87ee11328acc5870ea14536242911ea25700dc932511d8ec248a288bc04522fd196e3ad865a988f01446234d87890a45320cdc761033524363ad922a920300fc8ad48fb8eba447247cc743240d21162ea884491e31aec88b48ef835e3c72474c7612255239e0258d8691c3179c92f421d80aa087246dc75d232923663af921491a300ec91348cf82fa0d6a465c18122b92316122915e917b02648ac48b5820a459a1b8c76106e117d62f285f4826b00e409a46138bce184a0f9c03b03e507d601d81f483e300ec0f84413807a104a208c03d0821105601e8414816b00dc05a40b1806e02c2059c037016502de01b80b682a3012c0a841538096054a0a7c04b029d04e601c81388193012406440cd80920332067c049019d084e0268212842b013410a4211809a084209dc0390275105e01e841683ef00ec0fb4217809a085a09bc039026d10d60278434886f013c21b4433809e10ca21cc04f08711e1e3ae87868c2b179c30a48179202205a432c90110c921f6480887c9167240445947bd921a1ef2457c90d1179221648688848033234400c485191a22142407c8d1101d201e46888068f8f23443e3487791a223123e9c8d10fa52176468887690b7234442e484f91d2213a406c8e910191f9e47487e68fb723a43ed484791d2216a416c84710592076423881c910322bc440486b915e21aa451c8db1195228646d88d887eb23c41fa489391e223ba415c8f1105521fe478887e90ab23c445a483f907e215243cc83f1125218641f8878909b20fc430482591462092408c8a31021202645188088f5323ec3d4484991f621323f8c8fb0fe1202e47c88a08f7f23e440546f391ce1bca3dec8e10de519b6467866c87eb21241fa406b8f7e01aa3dbc7bd00d51ed63db806a8f571ed403540198f5600623d4c7a90031470635885e723810db63b0836c86df1d841b743738ec20dca3b5c75b0ed51dc63ad87708f171d743c545b38ebe16ca2dbc75f0b6d16be3af85ae8b631d7c2d845b58ebe16d22fbc5e50bed17e62f285f8a51b0144946524d80a64932904c051241147e636691f8a3e71d948f942cb847a0b2a8c9c055232502f608280bca3b317a48ec461b80ae186a8e3c261238d46a636791a8a3131d9c8c451838476460a8b7c04122dd46161209184a2e701048b95177820e45da8b2c18122c94a3e04c91608437015410d421f80aa087a111c0550445113602b844c88a3015c228444b80ae112a224c0570891113e02b844e8f2f1d943cb47958eca1e523ccc7650f311e4e3b287928f371d943cd422180aa0882103c043040d0e263b38388818700fc06140bf807e02fa0f3c5ef03cd100e2f68402829301040a44145808205120a1c0410285038e02880e281cf0144073462f8bd618ba8a4c0412291057e029815e82c3014c0b0416380a6058a072c05101c9037e02880de81c3014407040c1807e0302062c03f0189051e020814682bb014c0ae414b8082052a303c5e90c0d182e2f4860a8c5b17ac316462b8bd618aa314c5eb0c51189e2f58626840b010c102420d80860832104c0430411082e021820a884701142114421808a1082213c045084d109602284248853011421443818ece0e021c1c76707050e163b38384870f1d9c1c343a98eb60ea2304c5e90c1118362f4860c8eff1d8c3bf527980a24a3a8ebc04324f1415e02a91d684f709ec13b8f26988f037c05080a30d15301e82b86d3209d2efe60382f105e62efa603cc4705da301a94cc44d0bda0ffc38952978e2604b494952958d0609b413587130a5b14ac2968034a5271a0c34080a923754a4685483eb20ed4a3e08184d1251b028c070528b8d3607bc1414b95973a17245ca528980ae15e2943c3eb218d41367bc82b720994a1694083eb25073fec0d18f32a5033ed40d08ffea4ff14942aa527d830a0d6a93dc48b09c549e60388025041148360108023032d242e5ce81cb14dd1dce3ad877291ff483447f48338eb6242a3d9c7b3106549de38f86970edb1d6c3b6481b91b6206a93ad02d1f7e0c8c8545273890e447a3b7c75b0edd44ae12c912aa4e30a2434551958a3a174c2d8490b8eda4654485487191b621c2937c5d30f053c760d081ad1e391dce3b98832a4db24243d883eca3cb1d6c8f2876c8ad315a4389526b861a0c9a934c8b511e2206240fc90d103d499e1138e7ea49f493c035526580d6493c05b5263a28a2102930c041008a15542c185e2912b225448688a50bc522de46d88b681970124065525f8d72184a3dcc8e90f72)) (q (ReplayFast.packedGroup 6 0x144c23584770af24ebc94389958bba430a462d30900fa041c4ca9445011a3cf47a48a73118a0a9a4cac1070206020424b8efd016e1f14256884f1ef619547c284612256002c4ca94478c66104aa22c1070102125c02480c90fa21f3c91f80b7095a3d2c01e87b908c219547ad5403a5624a8c2ab94030a1650dc24b90990bba425423b851301d2040c0838f711e6607340e5808d01661f143e087e70f9a032c26490870ade054c7f15403a5624a8c9849402a887048c926544183e618cc10a543f8a9216aa8dcc6912371500ea019439a132177c8475403839e072c0e6830104e2500c183808701060894124824b048608f4a1d85df217a443481a904f07ce00ec02690d9052e50e47a980e3005a022c22580b121fa1f14a1ec45b0f7150ee13881cf0396073488590c720aa13e427d83e7009a44ac87082971eb1500e040807d020a0404a1c910b1eb23e0c27984f9011a500c06554398aae177c2ee8f531efe441c04680b10f8a1f043f387cd0196132487e844b0ade00c47f688e727e23f22a1bc1090a2650d60438306a8671a4439183a10ed950c633a8689054950be25384b70d1550b6118803b009605ac8ff542b849a4daaa14c173021e509e2b081508a97017c030874f06b115062a0854b0e2550760b3810f026e50740655425825202641bc819ca847230c379542186260d82a0fc7bf042550763ed87d0a8371804212541982521c4aa0bc10f026d50560ef8208a827091c017918b068250462ff8208a81f08ec10d47c980ce018c03481f110121f7c3e4940d826a0034058540b8ade0582a04c61d0ca5501e2ab85a2a80b04740a25403a7ee02d2a00c099017d4ffe2fe8656a7fb1efc40053fb90121f7a9fcc08d019602cc9fbd23f0f9d4fd609a938d02a14fce2238654819b023406653f18a9205129f7c07d0b514fb608a818f02a21f9c3f953eb8bfa152c21253e9812e03fc0704785a23245143c253e78dce1bbc9f2d1af225b44b41b653e381364f8608380bea27f14b49d6857702b644fa9efc243041146e68dc876aa7bb091410346e38b921b8a9edc169278604543e887e702a148060229200a4bb118c2f080fb24b938ae01c803d1c554f661e980dd07a94f5e4498752a60f174c9834be197c20e9469353d58e7a16242e28564a1ab436c2ef90d4a7a71cd42938554a7a317342e98da0a79f171484853cd8f7a23aa9e5d25b0be94f26375836ca78f04540a753c583020cdc1b253c38126032a83ec46308ba41f254ec53715394f0601c803d00763e729dfc229042d4ef62318edea77706041a553b9859a0f5a9dbc8090f6d4ed6042808706c54ece31a85871aed4eae03f93aaa76301fc03e8364a75f05f41b153ad8a5a15ea9d5c07d06c54ea612c82c0a74f02141b1515b88d2456a9d2c89312214e8e0ea81f0a7430a4c103539f9c6a0c947374d99871a0e741cf8a789b0736646c18d88a62f0c3c1c3931707054e7634f8770a72f09849cb9372a737060c0a5539984c20e129cbc6fd070d4e568d38770a7270c5c1c35391a34e1dba9c7c135271b1f643f2538b81fe03129c4c72f07620c3c3bf8677070d4e1e0998328a70b08cc8ff53838796099c8ed870507114e0638b876ea6ff1f1c3ee537d80fa0c1a1ffc3ff0a5d4dde8ff9376a6f71b0461e53798e721e1a9bbc8910b2d367e9bb8d710b16367a9bbc5890b0a35f29bad29507014dce35583b30efd345e091815e8cc71ba433185ae9a27345c2758d12a6e31aac3bf536f8e6a1c4a9b6c6c70e92111c313536b88f6195a9b4c1ef0e4e17da9b3c72f0efd4d9639d88e4a6c7097417253618e661c4a9afc25d0d154d7628d85b0a6b71b341e5879a98c7080c1a54c5f98be13ac6315359861e4a548c4535784860c1a9aac5f108254d4e1bc8712a57f1ccc95f5351855612e4306534fa52a0e1a998c7970f321c14998534d89164c2e363930aa6971ccc302419b8316066a9a4c17b02b94d1e1018606a68b0c3c1c146e38dc61e1a8b3c6c322cd4d0e1368384a68318c431451318e6244c299fc7bd11f94cf63dc87d0a677021c04185aa8b4b14642d253398e2e1a7299bc68905514cd628e851b1ae14cce0bf8162a66319fc1c0532f8102108a200c7910f1e10048bd532d8e6a0d1a995c3a70ee14ca61878346a64f0ddc0cc53258fb21ed2991c2030d4e1832990c07d0b554c7e1c7825506e14c76367868aa63709841c05319861e1c4a98bc26707ad48c63b487a68a03119411c92310a014c568e989150f0d4c1e39c9306a6271a5c38f876aa62309848c4530f84d609b4293530d8136455a97ec51b25f94c2e22384dc87f70fec21053098e8a1b143c953078e2e4c0a982c69f074a1db2981d1250b5e1974331876b234e1e0a97ec721121a44942d7890f25f94c064238874a5ff44642d792fd8cc61e0a97dc02b06314be6318842b0c4d4bce313862d0cde1b248ec92f304354bde8d3876ca5eb077c10252f383b6181a978c3f708914a7e34e84eb253e241a977c6c50e8a11b423d862681a309a406882e4a5db090410d52eb83020d6a974c32f02854b9e8e685aea5cb1044971c83f00d54b8645788eaa5bf099c17452b78d464ada96ec09f01bd4b6e3d688eca5b3048c96bc17d02b94b560c285a8a5a706142d552d1849a1942967c7190c6a1d4a966c24d0ca94b2e4498898a593) (q (ReplayFast.packedGroup 6 0xfb2a4dc86b11b95266359869309f21b52a4bc25506d9525631882eb0dad44c63569130a9271c141a25491a902244aa47c30f22760d140c08144a6571a44995548d8c021552459c8b311a94f5e9eb8910a91718fc2fb94870ea5522631f85f4a90f22cc47654858aa20d0aa41c81d11bd520645086d6a8ff44643c1547da36a1e0aa3dc3930ee14d1e3539346a6b31d9c9ac5479a36a1b52a3bc7210ed551d628585150206139a9d6c02f0052055c9d65473857a0842a38c32303e151be0b0946d824e0494389546b812e03fc8ab80bf27d2037ca34c48b0d9e5122a33c84d0fa9519610c86c905c1518e91c87aaa8c305fc2b7815ea8bf14dca2dc10f02715166337867d0979513625d84ab0d151ffe07d87ff09fd511618a826b070d50ee16d9448a83f1844109537d8d4e181a96ac7fb03a14a1e079803702de04ec3ee87c723fe001c059527b82fa08fc1b048138c22084c21c884d102548e63f1814ea2bf00dc07b87aaa2a718742b6844ca22700bc015819ca0ab06b405b5053835a04da81cc111034204da5c5c8490fb201a40328137027600540f68414932b1ccc3064825909a1fb2272c53707e2104226fc07d017d129626f84e485f31b143cd42c78f6e209417c41cf894a073c0428087058e42641b1928685ef178488842c7839e021c0428081094a0bdc18383090d9a2fc41b18799218e0b1c82a822b16b62d8ca1d858908ee44420e7c4a505ee4c240e7910b0bc2444446285a9222a5164041807d030a42641838309218e1b3411c8799058e50ea0e7c4a5039e072c0e68ef105ee4c243b2899521322dbc0849207092e144c88a86cb09161e648a990551716020c12185a92076444423384b320721a2c13882c3060140e6116804d1de22dc4157912b24f63d625c5c30728920c225b8c04d0076075491c82130f7e20043d5864103e5265625281cf039a0bdc98482f105ea0bcc94383e9259a438488a835d06360cd481d803b132a415411f916d043e44040e9804f08b64edc4684995809a07544689239283e2002462d37d0ca9129617b84a5118a177c2ee8b8b07d6072c17982f10eca2654289851516e21b2c8ca848b17e21c04a248a529717511496a910696e330542e28a8c932b01fc03e85a906c62652462c4a5010a021ca268087010a129423b836307d62652252c2f7094a172c27988c517162fc45ad48c5894a12fc17b9309089e231428981090206421c2648f70918b129427984bf05ee423c87e81cb039e17742648f7f0202414c07183070602516c04582250496090c11e82711ea602c48869035209e40e43e244a585ee129424b84f916e22e2c462908f0bba441c8a785a8918b2dbc4624b8b8102021c183908f0bba11dc84a4b71894a13e417b8bf128be02140b18b7108ee11e42358b8b1fe3177484a4b8b8d9a1e645f89309058e17748898ff121fe457c5c54b718bba2dc4883545f855e129427c849705ee23148298b6f1efe07340e581cf0bba033c88387d10b4216a42a487db0a6205fc7e48137021e3fb25b7c1090a29231684785dd0a2a4fbc84a44a585ee1d9425285df0bba516c36687930f321c045b794610b5201f40c2945f00fa0b0c3278297118a42f41f390d8a8c342548838105058623125b7c6cd0f261c043cc8bf126121d945b89095220e0b1c161942f08f211ac5b7915f22252dc65f8808502c61b3423b846d211e43f47f690530ac613945b8545ba8b65184040808708ee0c1c84754618b52020c03e830728bf423ca2ec4b50a29516e84a91071dda49eaa2ac1070a255106043937d810616a25c5c563171549ee082876506020c1ca1b828b010e1b2c462d42f0a2912960e784a51189453e041937c980f053c0098210894b301c17b81cb0bbe177425283e7229e51049fc8f5324f63d5aa20cf7f1f0249ee23b92d4a29f3dd49fc8f3c894b1d948a793f91c2e3dfc7c084a51eed453e3b28dfd1ea63d5c7a484a5821211dc28a8513094a12cc365868b0b520a243274c078eca04048298301060e09246038f3d1bfa0f9c2ef8f491ea60a64144943709a21b2c3454c078396301a81cc805101a0754a204c078202414c183808705ee4c240e685df0bba301c81c50538d9a0b343cc5039a40e144c2279107221a43f42d4804f08b6061432790bd04e208e48954c07806e040498486cb0f320b348a78301060e09c40438083044a092c12180b70b5240e43e2905322260754402804d03e619043dc48c585ee4c2479981cd0396177c2ee908f212a11dc9fc8f710206144c28a84d5095a16842d49087210214c42a4817f07e211547d78fe3118a043c603813697f31b2c93d4bf18d9a0f3c3cc4bed97e2162c2c48bec97e32fc42c28bf8a8931ab49af5403982a171460b4c07907e1f82462c411082614c42f885a10c9a425484d85850b1618cc6ce42f7a8060bcc17b82f505e24ac498488c5289207340e59445047e09341228c0728aa516688594578da64452a2ac04d0bbe443481a81d5152248e601d86390c6648e2a29c7bf0421514623d8654a8932314a0182f125624a8c0e5944528a2512488554518bbe1774883944f830a0d8aa26c3632889512e3f188e6a89313cc544544587d642f42ef9286918b4a8c4628a73810e01fc28948c5a8060fac1f481cb039a4a8c28582f305ee0bd417882eb23e619fc33792b1118a) (ReplayFast.packedGroup 6 0x822a84c247054d541e2e2851d0b6154162f485ed0a8a1092a81c5e90bd64b448f09148aa030adc16354ff8aaa16eaa79c77929e253caa7ec4ad08e2108aa79c5e90bd61934a2e8ef4a9e3072c6764f6780823d9aa2ec5e90bd62ce65978b390c662cd2a05c18102952a9e2f485eb154e2a943198aa2a68f11c408384b10a2949ee1e18c9094633a941f58e909453399c2f98e9c944f17a42f58a27145218cc51851f7820e51728c2c1850112092412282a6a2db091410445d78f0235542eb51499d4e0fac74a4f818372139a7bcc24d06b53d9e08e80992375385e2a4939a9a3f227c90d836e936311e448ec1090a251eee3598739235d154e39993468a53174c2e48d20887f347c2e68d22868311bc8fb4059809601647b0405d8f76165202dc45907e214dc21b859710b6224202cce171c3201347b5804f1efa10fc312834128da01644d18f8080b3154c2f88059009a3dac93d8f751c2e38640278f7d087e18941a0946d0c423e14307805d00b61d3c3258877112214a448e81608aa701640268f6b24f63dd470b8e19009e3df421f8625068251b43108f85069a3d9c2a98f810e9e26c4a78832302863d7250bc1e30631154e0268f6b1c2e38640278f7d087e18941a0946d13450d060278f7d009a3dac21f86211f0a189402c83411c32385c37e873124f60d347ba8f670aa63e042a0854f1ef653fc7ae4a11869a53bc500c6a70c0910fe0268f6b009e3df470c8e17087e087c01781e3140215cc8b681609403013c7be804d1ed610fc10f802f13463e048aa8f6700b20d04398927b1eea154c7c2846f0ca5154e39891850e9e3dec4d8855306463d724d1c17f281510fe0268f6b22aa3d9c0278f7d010e020c21f8f810ade11340188160887f01347b5823f1eea09047c2808300b21d3c4d883231eba050608d814280b3385c70c804f1efa0d0439a80591ef215ca02cc04d1ed6013c7be8059087e05f40bf916d1eea3e04310874f1f0901661a0831b0a62002402c843f028224747ae888d0fb204e221fc43f06821cd40268f6b009e3df470c8e1729f924761a0853100b201740bf8f8129e6166a294c3410a62013c7be805900ba155c2b785971f0110fe21f804f1efa11b4234808506821cd42aa85250a52058221fc08506821cd40278f7d1c32385c08d843f1eea0cbc508443f8682013c7be846d010e0214040873512390ffe0bf856f2a010d061ff804f1efa28042b78f81087e0d047ae89a31ef60fdc51987330bfa54147c249a386823d740278f7d140215bc7c08f830aae0ffc0268f6b0a6e45244d185dd142e17c41a68f67064649ec7ba51498a6e002c004805900ba0c6c39781390fba214420884970b850d0621f804f1efa28042b78f8107fe01347b5914906820cf43998f671eea28cc7bd91851f0a47de12091f6a30b1d3c2f98a4494670fdc212443f809e3df4500856f1f023e0c2ab83ff009a3dac21f846f08d611a48aa8f851efe3dec7b385db0be6285c29b8f5d22921ccc5134a178016016402e8595082a28164288890940301347b5804f1efa46147c295031f022804042808708d205847bd811b1eba14dc502874f06c63dd2500d5031f02013c7be804d1ed646147c28a0102c205f47ba874f140a285c2c28a3294030ffc018811b1eba541439984251ef614dc5028a010e9e17cc7ba833b1ecd54161ff804d1ed649ec7ba874f140a26c429b83231ef63d9c301c6030849540e0278f7d02fe540623685a6a9ff0c8c2f989aa87ff01347b5804f1efa386470b83ff02fe15bc23694fd82c200c4a36862508994646312821e923b01347b5804f1efa386470b891d043e00bc0f18a118ae6058248ecf81009a3dac0278f7d00a6386470b86210c4a3e14a36874f02c2247421f808887ff01347b5804f1efa386470b8f790ae62844312946d07fe1c4a2b9c5730aea1c4a7bcc04d1ed653f40f18f79275e3dd27bcc3eb07c23dc48c88f78a9fb08f411f94fb9ee20fac7ba54f98ff21f6409a4a119f0201347b5804f1efa456c7bd9155230a3d9c3058f850be628045088587148945b6042808322d953de11f821ea9eb046c0bd8160a9e717747c154f182f605f47ae83231ee953be0ed8204a9db04148ab54eb847a092c31653d58a3a4f52979c7050dfa18141fb92f2a9d30c541358380a9cf18bc9768626a9cb18341238604984f13e42798c26a9c71ab415554e1830645caa44c7192911071e0298051038d537e28e85b6a8ff51fc47554dd82fe16aaa6dc5eb0e924dbaa6cc4b90aa9535e1d89366a6df14949b754d591d61d52a69c3e70ea9534697b8782a99f0f843aa54cd8a3a4c0e3a0930291f3179c47c51978ed6465c92f52a18d9615fa8a0d1412541532e39e858929931daca63d2db0ea15316223936d297a1604317924d048200bc10d4b7184662dc2a61c42b09d21372a60c8af11f952fe48288a10da952f622387490aed49be3a0926ea97718fc3a854b981320e128bcc5eb22f144be398912ea90f521c2fb54b7a90e1d42a5ac75125c2184aa59c6cb09b952c6189918b069552be8d7866506d952b6415889311ca0ca429a8754a9571d4ca54c89311ad529e1798282a4d70d4c93554a58e92189a8e1c6952385238e333836b11c51bce45186f2a9474e948d754a186a60c3447188ed0ea5527e123820ca93b465c2d85263a4c6)))) (q (q (ReplayFast.packedGroup 6 0x16e425a8123030e16842ab89ab2ada387c75683e71d4926aea0084b505263ad47b389ab1c7a3a6a4d5d401096a3d9c0d789ab1c6a11947174e3d9d6e389c7558e3d1d5e08e4230804b01f655bea2587aaa81b05943558c75144e17b42f486f903ee4994a8786832aae1c3c2f782ab04120c6c1a3811d030646ec04f955f2ac60f9c75b8eab1bda3acc7058467047200f4079874f00925032ab1ce9b036237aaaabc043007e0aaa0fbd50f144e1aac63a807300f60204042808708a6555c0fb955faabe558aab6c70f0df20a4c7b383451c3e26ac1f38ea51cce0c945534e1f8e1e1be41a28eb71d3653fc55341f7aaa609c470f8eb71d3608e40ba956b05260264a008f671cd246ec25c84b52a8e53fc0918eab1d5e38f42f980fb009607daab5c17504722c846f6811d006e03cc0a291bb0a62152404f8eb31c161d3c024806b10f2072c2cd4e1faaa606c40d789ab07ce37aa4d5c70f0bd21be4138829328023d9c1a28e1f097212d4aa38e351c4a38bc7148231063e17cc0ba80fb135607daaa9c6830e1e17a42f786f905520a947b39552aaaf289c63a95652ace555c63a95651b2e0214040950f144e1be438795691caa068c6f68293068a050c0a580290b7202faab4d5671b2e1c3c2f485ed0df206c40d28de31cbe0a4c6b783451c9a395c70b831f0be639743a78c80aacf3a6c0d28e52aacb543c51395612ac75174752556198ea543caafd45d07ce3adaaaec0f32ab7023c0585559aaae3a6c1f48e82aaaf0f9c1f58e86a7bf17a42f793dea87f060ca1f5265a4ca108aaa9c347041154de0bd811b028954d63198d02990f0f3c3cd4c85990e3212a7fd4ff1c4e0c7c70f54ff86420c8c734540da3fe20bc1ac53a79d5e17847594a27944e17ac2f4824d274e194a9ddc103012e4ede25a80bea46f0d749dd83629cc708cc1168e6283ef4edc0fb4eb5807a00ec7354ead88ca11847624e1b83aa48da6cbcd97035e069470e4d979c4e068472a4d95823a50042dc81449b2703cc07d8df4964b54d45924a9d8fb25032513c6ab18ea1a0c5138eb5054a0aac1248a9d03020d8a6b7c5510972109a54ec70f0bd217b437c834b1b360d940c2817d0afa12e4211457d8e021c342be85e9153a38b471a8e1b1c5238c470f85610be6364c6cb86371b292a7638686f90aaa1c042be870f06962a7475b8ead1c7a3aac75985610a6e35bc6b94a9d8e1a1be42aa81af28ba3b2c774939f15393ad651386ab0df231d438682451b720ce475a9537096a4d1c8fb847729fd551e01c803d1c5154de33c86810d060aa40848b21060e517475b83dd1d7e0b341b184e724493ad66dc83390636091463a82711d6a0a4caa180fb1642517471a8eb71bf605bc1ee8ebf275e391c08781350fba1f1c058808d1c2a461608082cd060d2c865908ded035a389a590c1af16413ad66dc8339048a289c63a85eb0bde087c6b1c6790d0213748c295431cea358c0d7945d2a8d358e2f58eb71d0e3ad475686d31ac5461633c868109ba54dc7194a278d5631d43419185144e554c1529555867236e2aa9c6ab18ea46145139551830255061248362aa3b3b7c2f08ee8a30b015c34185eb0bda11ac22691f705560aa4021824502124614a8e80889ceb39d473f95411c41553e04b80e2944f17ac2f68a27276a112a513c6ab18ea1a0c2f585ef144e54f68be821e944f12fc63a953d2aa2289a590c1b11bbd289e175834f0bd217ac51395432a9e38d475b81af164a2c8458f8b230e761ac4967868f29521b5aaa7c2490e1e17a42f786f928ba554c71381b12a9e377aaa9c46501f600e40b781ad035e06846f68e751caa041411694010f72125c43a84feaaa3550c2ef8eef1c66550475a554fa74255361a5835caa7b1aac63a868305520a94122953caa9754fcaa185e11d6655047745549aa8611942318ee8aa031b4ca804e719ce23a441148e7e9ce308dc1168e70aa8f3a44aa2c3e91d6d289e0268a271cfd388e71383e91c45550e7578edf1c5e55060d7945caa7b00fc02b86790d02138c07f8097237602fc2dc953b274e54f2773cee71db2177476e4ee78bc2177c773553f9c621784717553d80ae1c042f585ed089a4eb4044553b830a11b42d555398fd20542a9bc5eb1c6a38bc7118e210da638b46b1c4c30c22358aa99c1a11cad54b60d08e5a9b3b517477a4d9b810a54b26c9c5e90bd6364c6ce863f1b3551762f485eb28b954b60438364aa2f054492a8594aa2b04740a4545da8ba5454a89c6370c7e2caa643c633190d53ce0d194f2828305ec0a054f381e6023c05887c38f8607428b6c353158131d61da835d18e936e62f485ef22d931d6a7995132a6654d4a9683b50bd61de4a8b8e171b7231d41a98deb035a38926dcc5e91b7154d62f485eb164218d458f5533aa1e547aa96c3b5052e0d74a9655319b7236dc31f8dbc9b7318d431b8db8aa5f4514413552d8ef24522a95c029017d54a626a844aaa4f05a40a8552590a21fa2720c04f00963902a91c3eb1d19548605f80290285547e3bc8ef4aa3b05f4a8d4d6f8bd217ac6b786351ad9546e380870d0af5546677a95179dda1d3c7535513a9e61de42f585e90c9a3bd4a8981cb2a2b17a42f58b2d966618d459655138bd217ac31b863f03962caaa88c0d309c5543e2f485eb0c9954361b9866b0b69542e2f485ef048e) (ReplayFast.packedGroup 6 0x8cc116902120820ce410f8fa50c1e1d24ada82072bea41c4b0286ad1ae2580ab02c36120da0d7418d802f20ea08cc8108225045a410410d919306723e94ada82072bea41c412e82a90bfe3f7c032810d00623a1c74594270fca1f64a26945f2c07109c83555b5805e0d84afe822520ea08b4820821f0e92183c1ae85ff0466408419c8fa520da3f7cada906b1ae25806a2790709ae301942b0805b0a6e19246b855b5a0ea08cc810835d040608941b1802f06c2089483a822d2082087c307835d0bfe08cc81083391f4a0c6c8368fdf00d20194030810d0062021403e8185084241c424b85612bfe3cac0d681350fae1f7442b87c72b6a10daaffc02922ad28165028594abfb089483a822d2082087c8c98626abf712e479555f78c42087a1b0c06500c20894086802f1d0e3a2cafa90712bee0d847d2835d06360c4c1a595fb20ea08b4820821f0c4a1c4c09595f91ff20684a7cd4f903a157ee2ff8fdf00ca0434018941b20d6517c3eb87e32a4e17fc7ef91918aba41ca1b0c225005e3a1c745818123160d84ad99191208157e62ee9072abef0d7437d86f51d0e3a2c19687332042089c1199041068241d2afac225289d57ce034822507e210cc21b84110c1e13ac329847920dd57c625c8f2b2bdf069cae955ed88ea1092af5c46f089957a60c295e788f616a2af1c20514020822ab6c4b9017d17feaf1823920ea0894017822b2082087c310906d006208c48108e871d16187ca36956d0e6a506c83583f10636183c08d8fa500d2019408685ff20e214dc09c87d710ae10dcaf2c55b20e517fe1189021047241d47438e8b044a00bc1159041043e187ca3685ff26d5578e82c817d044a0d8aaf0c497093e577e05f8f2aabbb049c017946d065a5042aedc21f208157662988537084241aaaebc3f708d21082aeac4730b45574e04780b2aba31d1cabf487390ea21cc423923f2b6a573e22b8432a48305a49208150aabf127c2a2906a9a57059caaf8d2aab9b41bc26a8f6cab970234ae4c0eb0195571e2368448ab8b51ac7b655c382460582ae0c0972b812b6e22e849f035a2b743ff85d115b5570607f80beab7f12fc26a906d07e256f62b18432ab77046c0dd815eab734fa41e4954e92ef046c4d1497392ee25cc04455b78d961e62adac011016556ce115822720b20ce481055b1823a4fc2a1ec04f287956be00e802301110c660ef8318ab5b006c01080888677462c0a2432d86760cb438955ab88ae130c27f4a9da47e2a72ad4c3f90845569e25c95a58a8a1082ad1c04f07e24b92ad0c4790a29567e327825d229d56761968208828f051c197833d0e25566e3638628a07305bc81c5599866e45baacbc09b013a1a2aacac6010845564e26380caa83711d4a0d5591857a0322a77c23b29dd563e26280ca8afb00e42be558d807205cc231857cab170fc43088434ab1306e496e4d1782fe345aac3c0ff22ad5616292858089a3134426b868aab0711dc28a558188aa0fc4219841110922162abfc6cb0f3555f61c683c111d155ee38b876c8f0b0f0c12a87849f031b2c7c08798aaf3136426d868aaaef0b14168868aaaeb114c040884b09ca125c05f557382220c8c09a557184f202d2912c07d2449490e0e892430b2955b62ff834caad7075402687b50f6e200c40881f105da0842ab4c03b02da012c2339384aacf05a408a9241029d559601680e2a7e3060c9f85563844e07540fa5561849a0914303555fa71a04daaa9c07d0102169aaa5c85b23fe0014219554981420b14071554783a2463c09b465f8212197a9aac4790a1e194424b9354aa8700f422f91fea9ff11c4256940d8aa2108277fc093019123be4778eff034a3c1a79bcf3707ce0f8479f4f379e6a0f7479b5267854a0aac08280be9c8f1584723505581e641528bec09f23753ab69cf8eb69ceb03b49ed4e639cba178472d4e3d9d6e069472f4e23a9fe399c74d83251c49387e0768e109b5f1524a9b4d95864205c409a4d6382ce34ae087814e98ff228444d4c7d8c66351a63ac5e90bd631f4640863718fd2a9e7568ecb08ba3b7a514ce6324ce39ba513c325274526ae0bb816f1c6115f68ff87dd026d061e63a8a27030e55620fbc0ff012e037a0c3c57d0e1e1a0c63a8187070e17b42f486f903ee4994a878a2705260d144d58d972ace55a470b8eb71caa39a47558eb30be61d3c695818b1b5d26ae3878c75144e15f41498683030e0e1c2f685e903ee4994a8795610e1e1be41a285e91d363a945148aa7071a2b422bec1872a1e289c3558c750d060aa4ab295691caa068c6f6418798ea1a0c35581870afa0aac12182a88afb1aac3418c75030e45f4112808300fe01c42f685e903ee4994a8795570bd60264a008f672376125c2dc84b52a8e048c2d5857d0486550c73a95492a9603ec0268e2302de1ee443a84ff097e112c6b1457d8e021c342f585ed0afa15ec22641878bda17a437c8c7503ee4994a878a270e1e17bc0c3805300ae01b403789ab280236542dc83470b5608242be49ab80da008c01086ab18ea1a0c38782a9241a06741c083c9060d061e2f486ab0df231d4a878a270d06555c38785ef2aa6061c03e8105055608241a3811d028a1524aaf956307ce3adc75984672ad5061e3558c75144e554c2f685e903ee4994a8786832aae02240b2940d05260264a008f672376)) (q (ReplayFast.packedGroup 6 0xcb62568420855b0d547d282ad026304c4298803900b604340148031034206b47fc8f2b024650847ef804b065a4f4c83895a720d64f84837845d23fe1fa4a6cd52727c7155c2d053e1820e12d49f18900a7a714dcaec84b920d50ab61aa90211f4a00a49e992871fbe06840d68ff91e5604ac09482ad20e25084a6c846308be41bc83584ad27c153660b3804b0072016c08691ff0fba04e418d832306ba4162a10c0e901f6500425a906e855b059c025803900b6043401480312b4e41ac156906d08aa508405f807d01d247fc3f485a90aae549aa10c455092e12d4ad1941181f641ba156ce871d16059c086803122a61c4c2a385ab285206143f290590fb20c8c09c42a3854619dc15653d3865a3f7c943c1230c4b06847fc432d88f641c40b9846f20da114c0868625065917fe23d85aa89bf15c4af443ff805e50421aac4df06aa3f7c0918ff9024e3e9402d802f006206841ff906b08ea506c30095950bfe14c4104849706361cd494394d91e550ffe7d283551fbe048c7fc81a102de137c02d810d004600740178e871d164f4c1ff906f08f202240bf815520e214dca08857d01e603b4ae28f2aa823013c026906d2bee41021ffc3551fbe048c7fc8fa501f64604838817f08f60ffa8c0c0fb034205bc0869180a7a73e941aa8fdf02463fe40d0816f09be0434040807d01d24f4c83783ff20e2460629b85e12a8d0ffe7d283551fbe048c7fc81a102de137c02d810d07fe14c42be85a9009e15bc83643ff86aa3f7c7438e8b09be04947d2803900b600bc1ff85a720da155c2b8804f28da577483987ab2822460426188570c1e10e29e9c0e900fa02040918ff9034205bc02d810d02063db4024857d0a6244de29b85ab20e1137e1aa8fdf1d0e3a2c22984df20da44dc835845f20e24d860bf86218ade16a21aacfa500b6043401480311d0e3a2c0b3835520da11bc89b906b27a611748379073284250a43f5881126c23db426a844b01c6183c31082af042e41029b0c16708be41c4086803108ba41bc839846f284250a43f487d30fca454c0318029005e3a1c74584091e5645dca9284bf099e134c9e1868b1ff20a340958129040a4d84103552588de144a204c08d0811508622e906f00c6059c08181071eda3cac0d6808d08121fe43e787e503a2032c2e59526881306b4031923f0fb202cc2049052a7a70d548368fa502ce012c01c805b27a65082a46c7ab28bf1f8ca14542182ce012c01c805b28521fa4a1091fea85304340a7542188de03ec076906f1eda504e26a8512a813155c0a853d3821a03a4a315355a85e143a996d2390fad4bae0148023003a00bc9e9513788de00a4011801d005e00c4a0d86010a4e0824189873528121c4a88bc0f720dd35c608687d70c4b1f8ca13435586aa137e22c845520e217fc83543559f4a059c01c835520e217fc83584df0ac641ca26fc3f10096016c086815109be1f943f4860f1092216c8ff843301d212fc07d935520dd187e41284368bff11ec01780312836180410483132842445a1aac167021a00bc01894290fca1f641aa906b283618042988209063604e21aad4290fca1f640b3835528be17c418d8208865b059c025805b005211e423a906f20d6457caba8f2a80b70cb482c823920ea08c4810822b208208940178e871d16016caf9941280b70cb482c822b20820894017805b043d0d8689b814e86ab14dc1f894292a4a105202dc031065a41641189021047241d41b0941b20d63e9411590410bfe3f7c032860f0c4241b430f90712b6a15841aa805a8c3f00c419690590462408411c907506c2506c835822b2082188483683f10c1e16842ff8fdf00d20194086855709bf10dc42687ed02a10d86196836106264cb21b0c02f1f4a0cb482c823920ea08c4810822b208208941049411043e0cb482c8231204208e483a860120d617c4011801d005e00a42938531045641040348e871d16188430f906d0e260fc409484151ff220fc3f0903886b70a34a2680be865b35c483a8233204200bc112832d040a0824353822d2082086c12e82a906c2107c01484df06b50cb6112802f1ae241d41169041043e08cc8108023003a00a41b085270a6201a4032810d1d0e3a2c18d8313027e0cb4a6d8fa50c4a04e483687d70fba21449759071030a16a4040847308ee41ac83783f10822125caaf95dea5d71f8c2ff8fdf00ca0434a134d7180460074017802906c2149c11280311d0e3a2c9758fa51ae241b423795f72082089c81095f50e6a0cb430e9153291a194aafad27d04125044a4652eb827e4baa6b8cd712b670c6c1ae4d71825e0d8429885ff1fbe0194112810d02721f5c3f18d7120d65084a139070a84311d40188e8b030a57a49f5927d28420d2ca6d86010ca535c6086806506c214c409c87dd10a217fc7ef8069044a3a2c1f895b5082a41c42f881852bd211ec93e86532842536a1b0c5ff1fbe0894018836120da0d7418d83131ae256cc7d295f50696506c83596012b6b0fc403480652b6a517c29b85f10fba214420a55f5ab663e946b8835d06360d8483685ff1fbe089401887332bda41acada9600ab6735c41ae8313044a00bc7438e8b02420cf4ad98713208257ce30f821eab6b1584034806528be14dc3eb87dd0fc2215c42888792be616526b8c35d06c241b42ff8fdf044a00bc01890752bfa) (q (ReplayFast.packedGroup 6 0x41b42b0847c9ae312b428a491f896202fa428d56d1e5511f683a907108ce00a40d6861d10a23cac23e80812ad90b6e7ef809120ea034c838846706823e9416d846b08d241bc8358537232241cc2ed85952896222a16dcfdf0096024483a80d320e2119c1a08fa505b6155c428c03900b600a401881a1035a18747fc8f2b20de50849e985e100b90b6e7ef82db00621124025809120ea034c838846706823e9401c805b00521fa48ff80e901f641bc26a8f6d01d614e69db8f2a86ab03c47b642db9fbe034c8388341021a46440a840d38682024483a8fa50072016c086835520de03ec23280d3250e180c7ef40d3812241d41aa906f08ca03ec16d906d08da0d047d2803900b600c429c8449097e21447ef812302fe3fe4ad780d310cf3db4024933d2785214607d80390de7016c08686038096518a29cc0fb0ade3f7c83985df0a71034e07d8fa50072016c06990730bbe247c2724539809613968ff87fd03a10d5616d906d08da02440148023003a00c41aa810309aa0224224844b01c606142b686c920b218a416b83e120d10d567d282db20da11b41a0809120ea008c00e8f6d06aa02240c2905902fe3db40768049006200a47d2861d08da016c08684e5037e29b429c846120d615141964539807247fc1a987dd026913960c2905902fe3f7c014861d021a13942988d2a89cb04a4095803100521874236803900b604347438e8b0b42155c2b695270e261f943f487d923fe04d4230832320d6180c810435586aa3f7c0838f2b011a01f4076803100521874236810d0a7212fc224855709ca549a29cc0cb283a1f4429887e72aa6155c473435580fa0ab216dc341012241d47d2803900b60d54837847705b63f7c091817f1ff256bc0748103287a3db43e893c30907132483942db80523e941aa906f0c3a11dc1a0809120ea016c0868023003a00bc7438e8b090603a407980ed01123cac0a78f6d030a1fac3f2905910221f6409a831b064640848bb8205051a1344aa782af0de60b6c29c46f388ee4d52241cfa5012241d422d804f0682120a30ec1ad1e56147e08393b686ab147c1aa4539a082184410b451f809e016c048907508b60d047d2803901f647fc3ee851f1fbe048c0ad8ff9207214c42d04355809e016c048907508b60d047d2803901f647fc3ee943d0f8a04340188539010a01f40c290590c3a41ac379857d10a214c41aa46f3835a1bca428c0fb06823e94086802f006204d418d83232042081413880b70de7569c795461d9f4a00e4027809120ea116c02d834101f61ed442480290c3914e67d28039009e024483a845b00b60d0407d87b5109200a429c95af08e641ac30ec3f12bc2104c027805b012241d422d83411f4a00e407d91ff0fba1eac42b810d005200bc7438e8b0be217cc8108209040e0c6c09a81ad1e5651ac1ad8f6d098a464cac590408a73020429c45fd8342074229cc04f00b6024483a845b06823e9407d810d0a3e3f7c94384df0af914d629894068a3f3e941a0809120ea116c07d804f090700e402d948c87ff1f440654355892e10821a0c16f1f490ab6236862081233e940b7809107fe0ab41aa90211f4a00e402d810d004600741a0907108f6120c04485a901d203fc08385571eda41bc27288e71fbe048c2b78ff920da024c22b933d2b1d13963f287d9026e137e29885aa890705fc0c28fdf20b20c8c08683f5a65a04d21a0c091055a3e9402d810d006209fc09b87d70fba1efc42883f5092e12e4835845f09ca105c208906d0be2005c23783410ca64104307821487eb3e9415683ff012200c413f952b00b6043407481072b1a41ba13fc5310a6e41ac23a84b9084102467d282ad07fe3cac048827f07ea41c40b984df021a04dc3ee805b01e6120a26fc05b021a114c23c91170af9120eaa193ff20d50fd6086803108f64fac83583f51fbe059c09b87d70fc6059ca1443f588f60ffc02d810d004600740bf808901d205bc2be84550c4241b213fcfa51d0e3a2c13f816702e605c47ef907120b2137ca36427f9e5603cc13f431da75a112213fcf2b01220ab40868fa5026e1f743e387d70fc60ffc1aa90210072016c0148023003a00bc0188e851d0e3a2c2be8453063a125c29a958d08be1164837906b20da1084293853928da1c4c7ef81291ff257dc04790410162075413f80190906128443383f50a3e054229cce871d161c1430e844d089615cc25f84d51fbe3db4046941c8a6b3e941aa9021055a3cac048831d092e0ffc086805b0afa114c09b87d70fc600c483885352b4a41aa29ac45300623a1c745845520da454ca3694291fbd102e24b84530be2102c211906a863b0ffc086805b0afa114c09b87dd100e1f1c011801d00623a1c74580b3001e023c0468ff91eda048c09581291fbe1c4c18e907122a641b422b906f020602240c29059064607d42f88656863b043402d857d08a604dc018958d1ae241bc83684d50c3a112a048c3ff055a0d548108fa50072016c08680311d123a147438e8b0a624f8483881730a6e14e429a906b08ea109421085fd092e12b483780f708c647fc3da87b922561f7491f887504fe09d409a80b3063a023c0488ff9025604a438987370bc21bcc28286b509fd4f8629882ad06aa40847d2847b27c253747ef53e182ce04349f0813506360c8c82c945f830a3de29f0d45f0fad) (ReplayFast.packedGroup 6 0x19c02f817302e241c482c823f055a0914126904120da408483a861103aa16a42ab815b20e646047b680930992032ca338438a303038406f84bf055e204a069c0d30122021c2ab808323024b562d49070a5771124acd844ca32304aca0c5181a322034a89bc6f52a9924c60468930a25f1934744c6a5225d3a160488087006214dcaec84ad20d524c607580b28de70a34345461d802e07ca1adc3f12b9d0cb6048807f00523a1c745835b22ad048619193a304e2455a069c04b00b600c40b480d31ff204ac094811d1f4a00e4090906f01f60b6cab7412181a63fe408e8fa502d20434014861d2a4e1f943ec81370a620cb4090906a865b14c40488083010e44da0abc46123fd0486048808700620cb2069c10d0312549c3f287e90fb2216c0ab8f6d01a641bc37980631d0a24c4090906a9d0b03cc795814d012201fc7438e8b0052038c07081c105ba0b54a1780be926356fc83946f381a641bc0258169021a549c3f481571eda1f943ec809100b60484835803d23fe115483684d514e504860488087006212b4a7f84211f4a14c481c40d3809605a408695270fd204843f2923f0122021c02d803101f649042f0907106aa41acad385451e56034c2104355807a11748ff4121812201fc02d8029006206840d18fa51e56047c090956d017e41ac25a803d20de03ec1aa4157821a549c3f481690096024403f805b005200c407681570342068c7d28f2b023e0484ab680bf20d612d401e906f06ab0b6c8ff4157821a1bcc8394091812204747fc835520de055c8388e85020e3cac0d181831d1224c47b6811b1fbe043483986f30aae16a2379c09301da05a49ed93ed0b8e49020abce8912623db4076835520de024408d8fdf02d204747fc804b00b6043401886f320da53fc835803d08be550c3d587e90f9a055a8a9c4bf08911bce4988f6d01da024408d8fdf02d2012c02d810d284e1fa4aa186f320d53a264988f6d01da0d54837809102363f7c0b4804b00b60434235847708e241b4838906b284e550c3f4493186aa41bc081893127763caa498c09106aa41bc742907102363f7c0b4811d1ff203cc0d189312bf20742742c023003a060c23b808892631bcc835803d0122046c7ef81690096016c3fd87fd0f72550c2299071030656ba379c35520de024401894fe86ab024408d8fdf0242047c02d810d005200c416d83411e561bcc01e906b06aa03fcab643558de600141aa90750062024408f812105b603ec08e8ff9005e3db4498906d0c0613143e888471d0a10d2498c6f3007a41ac048803108d25034379803d20d6043402d809102363f7c018811f02420b6c1a095fa8de700c4048811f02420b6c07d811b1fbe05a437947c388da0222301c0932b1d0d560188091023e048416d80fb02363f7c0b4804b00b6180c1aa87aa8c0702440178031007a00ec83590212836180409f820886ab0434048811b1fbe05a491c42db88a6119422b907505b641b21a0c03701f605a430142db9d0e3a2c22e846320d641c49f591530e25055e9e18151097e155c22440d3892e574a048c35505b6048c7fc809120ea034c83883411f4a055c83787c3230241aa3e1c5e102463fe40d0810d2a8e17840918ff9034200e402d87c308d241b4a1e92d48f8717840918ff9034200c4aec93d3092e3cac047847d8f8602ca18ec7f903a1055e7d282db02463fe40d08355012241d4069907108ce0d0401c805b021a00c47448f2b011e0c7423881570f6a15f491f847d2bb1055e011801d0062013c024906d1eda1354081844902ae022218ec35505b6049c048907501a641c423383411f4a016c0868023003a00c483585370afa013c024893120da3db42aa846b09aa040c37a831d01113a267d282db02463fe40d08355012241d4069907108ce0d0402d810d0052008c00e81071d1241ac29b857d009e01248368f6d08d61354044815501c13a260838e8886ab034c8388fa500620d5429b906b01f603cc8378f2b08e24f4a1aac35520da03a416d809120ea034c838846706823e940868023003a4aec044928702fa41643a795e524a14aeea08835520da024483a80d320e2119c7d28029005e11c483583f101e63cacaba885725763a1421b52bb81a641c41aa915fabca41b21aac0e905b6034c8388fa5005200c488b915f02ae056cad7846b087641bc0708354a22f14c429b906b08d2575c9e984ad222e3caa8afc2db02463fe47d2903901d20b6c048907501a641c42338341004600743f0887922be41ac234808902fa41643a795f90b35457e16d81231ff2034c8388fa500624604076906f1eda11ac26a844885b7034c83883411f4a04347ef82db22be41ac29b91912575457e16d8fdf012241d4069907106823e94086919122be4aee09b944b0fad457e23392bb2322012c8af932ca5774644025803900b60434238906f01f64aea8afc4670072016c01895d927a6125c2568f2b20de03cc2f0915f287a47fc42b87c510ea224405985050b32004431b8436a65b119c8c8804b0072016c086803120da11a49e98f2b01e64cb48ff90590fba4d56ad98134a65b41b4234846700b60434018874f24a2576499684ad20dd4cb6025915f0fc60542928c13724a2165a834c439109a01aa744c029123d3a1630786112bb511f624b80b285b73f7c025809101a641c41a08fa505b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7e18880348f97092c32b47c78066081a3d4c1db281d1e561fb94fe8c97281420846218ece4c622cbc6cd079e1e522a5c3110626479a2a0d5770202311a29cc4810941133e1799305096346dc36c448385e21b5a212c5ed0bd61c343808577081711ac22543ff81da1f441e280ce86c34f0c08a836085cf02049f742df85ce19fc16f432d8d6e0b0216dc905116e17e2156c5ed0bd21092146c09922ad09fe38b94d0826307bc8104125821e34aa090c45d07e2130cade40d382ce505a048d5ab098621ca02dd1ff1122166200bc091010e020c00b855725aa005c2ab82ad01a63f7c08d8fa50072048c7fc8091010e016c018812502423a14aec858520de125c9e98f2b01ee57bc3e287cb0f72218402784ff22a641b2092c459026241b2090c01722be005c2ab82ad01a63f7c08d8fa50072048c7fc8091010e016c0188449097e0484092886682c71ee41ff4125824200c40488087002e155c22482ad01a63f7c08d8fa500b6043426a906f20e6176c09281370afa1f8402688792082166c11f824120b21d3c83a412581a63f7c08d92871f490486a0880310122021c00b85570892048479580d31fbe113430786c7055a046c7d2812500b60434014802f1d0e3a2c267816320ea09fc122823b065a45dc82c92bb026e1a2c3a786f50fba0a341a38877041617c4325427f81a63f7c0b1907501220ab408d8fa5021a408413f823f20b20c8c09c87df1062152a13fc091010e00c400b855701a63f7c08d8125049e44dc95d41638062034c7ef8091010e005c2ab844d0c1e0ab408d8fa500b604341208247049a4104810905903aa0c8c09c87d70f7e0852090c0f701d6573200bc2ad01a63f7c08d8fa500720244043805b021a005c836813102c641d41208247049a0484820902120b241c4026832304fe04e43ee87e123fe21e42ca90730bb641bc8fb8a731e5613540758f6c84ff02440b1907504824104026801720da04848388131055a034c7ef811b1f4a00e40918ff9010e016c018911704fe57643da8f2b092e48fcaf74163802e41b409882ad01a63f7c08d8fa50072048c7fc8091010e016c086803102c641c416d906b0816120c122823b20b241043a7804d24a2445caec87b5092e48fcaf8448385b641ac205816320e2005c8368131055a034c7ef811b1f4a00e40918ff90122021c02d80312042120c88b95d9092e12e479595ef0f8a1f6c3dc9573009a416411f904089070b6c835840b02c641c400b906d02620ab40698fdf02363e94048807f010e043409b87e110f2165483985db1ae241ba205c0d31fbe046c7d281231ff2024403f8029034e214216dc2db01a63f7c0b1907102363e9429b801720da04c415681231ff20244086824520b21d3c24142db81a63f7c745801720da049474382db0ae6058c838811b1f4a14dc04890210be6102c11f905906861d3c1918c810e62319a205c0d31fbe058c838811b1f4a14dc00b906d02620ab40918ff9021a102c241c1a124a1102e3188091049e40842f9801720da034c7ef82db0aea3a2c0928e8702b6058c838811b1f4a14dc202840b26de0d72205c63116fe18243378629170618dc5c042db82c641c40698fdf02363e9429b84050c62005c83681270122021c01882db25761bd42aa8d730e9e416412290210c1617cc6b642db82c641c40698fdf02363e94048823f0476416481083430e9e0c8c6364163802e0484836413181a63f7c0488083010e04c483a84670c4241c2098c03101a63f7c093812505b641bc03182ad02363e940918ff9012201fc02d810d00520904123824d2082408482c8323024241c474281390fba1f1c40393a32ac609c420595ef08be3cac83584b1018104860698fdf0122020c0438620802f034c7ef80910106021c0188e871d16005c22c845508b641c4835907527d616a42b8946c802f034c7ef811b1f4a048c7fc81a101a63f7c08d8fa501220484820823f20b208ec8108323048241d402782ad02463fe40928083010e016c0188e871d1655cc3eb87dd0fc2215c403887920e604c421c8433002e0fc40fa906b0be218d421285310906165c0b190710ae21502098c04f012201fc01484bf09923db424180e0824314e482c82ad01a63f7c08d8fa502463fe4048810d0f52091c8108323024255cc0988138824302443d48247204207540908f6d00fe00a4027848301be0abc02d94530fad1ea60908f6d012201fc014804f0906038406f82af097e016c83a86110872217c4088216865b034c7ef811b1f4a048c7fc81a7065a3caa29cc1211eda00a4048807f009e120c06f82af01c212fc02d8245049a408483a81d51025120e15680d31fbe046c7d2803902463fe40488083010e016c086815b20e6068424191ff0afa1ff429881d10bba168c8384483812201fc01480fb01e614e483741218906034c7ef804f055a046c7d2803900b6048400b843310ae03b43d54121809e0ab40698fdf02363e9401c81231ff2024403f805b00521ea421c84330c220fc483a906b048e09348109059123e47fc3db87dd101255cc09081a71e55247e048807f005203c4075891e8f53034c7ef81231ff2024c02782ad02363e9401c809100fe016c086802910b2215c3d487ab07e203c4075906b123f41bc48f8f2a855b034c7ef811b1f4a048c7fc8091010601fc043805b0052) (ReplayFast.packedGroup 6 0x1ac4ae6435786ae11f25a3cb4705da2d3ab1dc7330c4158e635886370e761852b1bc3a714ed58d62a98abaac671a44a3b5631a48e074223ec08f01e6068c23e562f8d4a1812b16c111026953e6088816f29f1463e8c781d0ac570e9c54a561b8c6e1cec3a94bc9879a0be2421c4ed179112260c583910782096435b83712c3620ec410884311aa474c15f93a907da16d42d8822b01da072432e84890db21b5ca07962988ca4cf2b13c6b70782095434a8839228a206c41188a110820a0caa793a90db21b5c1f6823101d624c42328175249d462e8c58148ac4b13b429c562383160dc2b10c12f0a790dc61e0825906e1587e39d8612a70f0d4c9c3561d8d76231a8acc71b22b1551eaa391c2ac37473441a96198b6a19ac1b84c098e363022a86d50d104d4e1e1869386ac2f103c9d056158132067245dc63f1175584e34785f7291622c4375950da37a4514a86561180520512b07c8752b55456639e9158ac1b1bac194560ba3220672b04c0830cad22ee34a85f71176215440e88d70506199436b56078d1e18fc36a560589da1b52b01d3a1116722cc36a5263871e498c1ca56018c9e5502a55c629295618ba9a0c82311420afc36b820f268151161889444abfb1b143a28628abf3161c29e54ad8e3652b2afbc51b090e16d2a22c25f288957d6021803f054557ce1c8838f150557c601695f083fb18c40fe55f18062067aaf4d191033d318e3998c62abcb103cad34285815e1a8414240c1820a0302af0c6a11145577e0c09404abbb098418783af070d576e1d79310abb3121c2db519d8d6a4672ae6c6370dad57161ce835320b1375e31f8dd6ab7f13a445086d8ab7b0c5c0a4835d1f61522e347948aab7706bc0d88f10ab7312142da55b5ab2e02fa84fcfb1214614dc84f55a78d1e18fc9d088b30dad170629885c0ab4b041406246078d6e1b5a0fec6a50c0a07f430351c9805a4722ad1c3f9084156761e49496ab373cac0d18ff8989301ac43084fe98131cf42c38754978331245e08c0898ab3154685559580ae111401a4131873a04c2ac9d14f240553fe34a82530c6e53faac7c107051922be45788d298930bcc1768c48ab1b46440cb558b8a3616d2ac3c2a92b824d8aabac05300a20712ab9c46f29c931561a98c54aae301f4071555f82120c225e0c2f1178149368c3924d0b01557602a922ea9cb539432a8604aa9f1a54142554d8c0e449c306554b8d4e0a44303860d08ea481aaa4c6372841551ea548750aa5f0d8c1a4513382020c220fec1fd226554ae30694e5040947ae36791eaaa4b099c1e483888cdb121433688a32436226c6c352e7a4de14742e992e7121d541604c80c2a9ff470ca68c8c711a552e618794b9023a44ec9ee8346a9730c3ca478207010609140a28346a95711bc32b54938dea524a0afc17d02bd525636482e1292a18a2a4bc267231152461789428a91b046c0af54898c7e120aa38c7391989518e34b871f0bed514e34d82ed03460a12241c6b7090551460218079008201dc1b18342a89748dc1a2544583f2079aa17d42728894f5e9eb87baa8531acc34787bb0c7e52428bbc38d03de0e54a979176a84f00ac0178196a84352ac36b541f8186026ca5c520f8d56098490752f7a5ee46ba1cac30d072a525a9a7c767269d4dd63b39374a6a31a949a84873849621ca325c45f0c9510260b78408a83b05bcaa3409181ee02429f9c4552b45051e0c08146a767013caa553ad88de4fca94cc589276549760bb925ca52b1d9c94a524180ae4a628c0c7332301133e34884ce89071a442414785871e1e122fec115248109fe39c827e868304541a0452982d217f221fc529087d4d2603b93ac91c7046c9a446698cd2238a9f3c24d28a1231623d88c48cc319849f3526b8d8a49aa745c17f1d1510462338410a83305c4ab9460381e2180aa0bc0f52ae15046078958ea81f03c4ac9540d88c2562a513c227144d414e0b79052a7f303ac9fc53ff845a507a9f7c23128e14b3e39d92cea08304148204f6d82fe3db25c0c24717014bae09f92eaa7d703fcadc53e1848a56729edc17b2b754f4e23a9594a76f11ccad353a3844e4e8a9d0c68f29114e5e0d1955c91f31aec47c536787664e5a066c0eb01994d2e12193a091cf059c47348e18e7e238210ec23d0439232e02088ca916b092445a532d812e561a991c1012a9101660248058946711a4519531981fe553a978c4732a090be63a282f8a5ab1ccc991528788d24bc230dc4690c35460e0219182a4db1b3c06e82e8a4d71d14a73515f871a0bc48af525187420bc493694328fbf0c4c3ef51d9835a3ec28c0c203264612e4a7151778e3a49aa8afc3c124c655f28a9d21b12121dba89bc18b0b65445e1da9366a0db17542d9478b8a221e2a44ec249113918ae364862aa083090c14983089edb15c40b04e8b8ad6058219ec18102960cf419d4e8588c603f43d54d73820e0312305c7310c1535c60da92b48c5b1d243164d6d840a4d2c1034d2b845a17cc0ea81f29903131c0674c6d8cea138a633c249229e0d8a5c0c60104112dfe0bc87b8882305e43a7859a801700f442787b900161042502c1050519247e08092dc90ef19fc34484e690e72dbc744865690cf041c25a940090bf0794137465f8496197a052c0a7014a1a2a428c4ad10631514aeb4813814e12523f0d1d9043d)) (q (ReplayFast.packedGroup 6 0x16b45568a9b8ef247a24e2c7a706022a14178835306ba1de482c839d14ed261e55b8abf0f4e061c3b29141130e1b34a34935f153611fc1a98a5d2cda2bb446c92cb1811261e8a087a7152a271455683b3130d27161a9915f1509261e55687a7030e1aa41308987070a0e043828317138a4a8455849c58eca065c05286cb14b9261e35481870f220f348bd848b14b909a600b87a70a6209a458a8c7111ee0d4c099839f1a46261c1e582670ef227124c3cda50a621e9c6388353162a04cc1cf88f71a46237c5fe82f306021de44c3426984d233aa4e2d5bd0701237e1d982612b7a0d7446f4269802e09a455c8c53137f0e440c5851b0e360c34a869386904f1c6c28d839118a612249c39469104e32c48de964284d3005c134967a934f0bcc1788bba930f4164a0595931f4909a629887a704d22ae42c186a90eca261c4e289a70602193c366814b0ef2598c1ae8e9b1922427c13384a90d15269e4e289be930f1e9c55c89871922598c1ae853104c2314c099839f2b7a237e7d89515070d09a655c88df0f4e1aa413487790d9a598c1ae89c50eca14c44d390a31d36193c64885ab2cee099c039807b23dd27161d1839f179509a63d3830104d226fe3bc89a7acc60d7482c82f317ad237e3d386a90eca14c41ae9663130e237c366825d26be555c4d38133073e3ec49cd90a2934f269c62b92232ced261e1d98c9091bf1e9c134966306ba1c6c29890a30eea4e6c6488fb104c204cc0d6967518163cd49a882f120824162134d663073e5a0c62b4017acf6005c13488bb83962ada134c2691173072c55f4269917209a21fac10f02ce0fd245cc7a71172072c2d6c58b0e3616b452b8a77079e551c17c8abc8b5b162c8a087a7092e1c6c2988301156224944948a77150a122c34a82f3071e551cb138abd06e21de483990710b4216b498584e929a522e639786a9030e0ed40e591410eca22e4a348ab09173450428d875f0b161d9438d88df069e2ac4493892b150a1b2c245868b04c622e418587110fbe261c45d8aba930f1adc178863f0d1e569c303840511ae100c9b28443157922e645c92bf1575237e28d858b0e362a1417886b72ce218c431f963484d3072c13448bb88364b5240ec3cf2afd20661d8966484d31e9c35482692282162c38d8a772a8e2ab45588abd0e8a4a8452b4269876a4c445564017acf6005c66c8ceb10322ae40c583910a360d9c3d3872f0d521d944e089c509121b3440e8bd705e61de445d87050e1e0c4c18891cb0d1609a40ce8ff905861e6a45dc2550d2a0e441a7834503d2529c40a83e12c7d20763548187076a51a412e8cb12302513435a964319ce0aa444d863f0d1e0baca4048198a361e9c3b2871b15720e440c5877909121b3440e8bd710320bcc1c8853116ba59b42d090a32c0241c240ec18704ba4604a268ce729c618fc0f49612891326fc4e18c1905e2122240cc587199a59b45ae41fd814a582a00bc7a70e5e59ec354871b0a6207f458a8da51a460ec418796772622207461c8bfd06020bc434a83a304a6005ca4781e911760a0c6d08819130e48ea0fecceb0f4e59ec3548ab903fa324440ec34f0f4e1de4397830f2cee4c449948345060207a45eb8c190d2a0bcc1d182530d6e005ca5393f1103a41c446f874f238507f63d3967b15721de40fe8c910f4e1de439786a9061e59dc9888301130f0c3c2c3853128a2261c17983a320b2005ca4783391f4a14dc0d695fb20d5261e4c38bf5168a1d1c1e69374ad0b5654a7353118e5e1d940c393112bba1e3c3c883cd014a56320fec72f0d52324428d830f28a259dc45c89c518322d7467386b7079a48ecaed91890706235c5eb826d032207f48e156838a361c6c0d781a50a7a21ec44091bd11ea57dc3aa8cb116ba1cdc9505681879a4c42b06d60d0ea959feb368a8491ef1c6c58a8da518e20e441a9915f270e30e441688f718123604b368b8eacfb0ecc98d567b8a6216ea8a0c4f30b8e4504b305679a952181ab04c5ff08f65822b3bc3cb258559d6b3196750eb223cc4508ce718321a3c30356758c7e339ab39c6c50c4d4d7e355818726bd181e1788606ace31d6447988ed1142473436b86db0cba177c2d748b98e3618fc34796710eb20d3c1a288b9068d59c647988ed116e21f42fb853d03d204bc1a5442988e610a2466c8cd0a7159be27484a4acdb1d1c64354d3ac2e52a4a6955478d6218dc39d9546acd31cacb2dc6a30c19585e1789668a55b162c38d96170c7e4ab445b86e911e61d42a69c7610782096417886b70db2235441a835f0dce534cb2d566b86a6457ab34c6b70db1599e02280430c1922e609781e90a7a22e42fb56658796525a956c71b081e4ab4b0b566386a6314ab30c5c724e5321e3668c86a4771c6c43f88930eb21d5431886e924761812969cd9b25a557e628c95f8a9f30684a7c53658bce4d92b27c58722b2593c29d565f87d63ff22c6c58d0b1e1392b2ed1452cb7199c377836ca92b0864a4a565987120e1418783bcacaf1a9425e56558be6104ab29c4650f71594636784e2ac9f18c42028604ac9b099c1e48384ac970624afb564982e214f2b23c5d124e5591636188a2ac534f0c0ba9628ac87062cafb45338ea214cc9d0564184aa0bcc98f81a32a9d58fe8a291bd0a3658f60c59618ab9b015402b862e901f084440787e8969f) (q (ReplayFast.packedGroup 6 0x5be63d69312adef1ce43c156f58b924bf2b79c47709495bc63d68770addf1514a2c4e1b844e386a603c7e7101a301ab76c08d01915bae14b8a04add301348ff56e7a12a3ebc29b9080adcb0f8c85956e3820a0c22b70c77920554d762e288ed239a21f49ae81a12bf15b7e061950504da0e1ab6ec02900fa050a00cc0190fea063298ec26726395b6e28e85d124bd5b6645585e2a49f493c9cb5287aa2e000c02e462ba50e18aab2ac10f0af94a2e2f4928a968b1d7c5a2563b88c25952af9c3932be552461e29490990303c464054cd8b9253329a4c06f26914da62f4963a8c2f1cfc30b47978e8e1e5a9afc7210d39489e3b1935ea41f1c94913469b8d364da2745c3b3241d049e0938e8aa7c3077c9f044018ece100256dc5df15b555ae01d956aadaf01fc28a56d582de15f2b69d2510202071229cc6990a715b4623b850cace71e5c3cc86f50cde1dfa472c7452ce5199e44c889f11ca486c3338372ad9f1e4c8b88796ad9b06b49fc564f90fe224cb2752dba5b64c4ab33c6a32ccd1ece31f96c68a73103c29c436d8f660db2b65c07d0a194b6e31a92daa643020499056c981ba451a466c481119914e62758538a95318fca5d94a92d8f1ad427986d4ad8b1ac436a52dba5b648a28c3c7650e8e1c4c2c091872d8705fcb60d46d02b95afe2028631256d4f362f293cd29754fd608793f4ad7b09641b6519d8d264672b03c6b509e6581ab51c7492d455aee3d2914a864f0e3419356b987ee108ab5bc73114015ad6376929aad6713cc36c56b189f21a4c36c551782da545a5c0c1db17015216101948525a952ee38c94baad5f224c9a84d2d89e613e46964c5b89f2316ab4fc7632d3d561e12e9586a22f1aac88b4d7b802e35ea9b1c6cf26c55ab62c485e2ad57172494d48f98c6e23e2b54c18b2b715a9e2c58016a253173c89456a586ce0edab51c4470b015a863a486c90c510a1e14382950d15587629691cb2c3a00d2b27c71b2c9d5a7e367935ead3b080c96a84b9054523a68a288e8a94b1b24a52569ba34e4c4ab4cc77306d9580e31f9602abf31c6cafc56978d221daa99fc5e5267e4c4ab4ac44108055a4e35986bf1abd14ce29987baa5f3120436a92f9099552561329494ad2305642ff568f82fa0582b32c2592cc952de31f94b72741535e1d891890cee535aaf0c4812bc15a3631b8612ad171ce48fa568991b6144493753598e5e0ec49ac56878d6649bab41c0a503394a2e2f5864d1de949a634782ef26d249a4945564f8a32593a9f2c3c70d8209649f256778d2a1a4c5f245338c7e179439c875d0e36244c48888b7112614cc472567581ba1b3c8f5868905c959c68a288b0accb1b0c24088c6ac8b121cb22563d81ba0712b1ac67f0551589e98c81c2ac3b565420d8402a95f44648a294ae8c2f1ae430b52a98ba62e22939d60d1131485e95492728edf485c3b74db78c7e36dab09c7a72441583639e85870a322224449856525f24562afdc68f1145569e04c819e98bb569c62e55e983be1c4aaded0df21c61d3c85455a798ee13b463055938e8e1c4aaa3c7791ead19a61a987390cd154361988712a9a71e9c3cb54ada28a0e52a46c17b29194e4622387490d8e539a91dc3c525ed300ea698c03074e29f28a6c0dd05bd31e68e9914c802f005cb3d4c57934e30041768c3c97c348ec62b83a11a4d2bb61d383911a4d237e5768be0802f52b400b8c5311070e7c55c43579106315a00bd3910e720d5c46f94ad2cc60d7400b853118a631e41d98ab917ae04cc47d8c1916ba099c1e487a51f6a0524a8a811f071131e6a56966306ba005c3d290a89103220463c839f164d534e1d283a3164d52b61ab801711be523e35494358f4a535a1abcc912722237c1ab8ceaa723005c67853878ba64bf297bc6c1235d47c647e91190f752d9e359869125ed2a868f88b66922f1de47cf4669873a23ea1abc739078619843dd8913121e245c40d91cd106a1ec41ab8c710a362a84441963c86af20d48e680170f4a1aa424b871b0e5e1dfc1c583b5270e146cb0c818b0cd229f4179954f06ae0fb29c3cb152c822ff2330c3c30e721d741a9830d071a1984a569351906e2444a5746618cce1982612c3c518494c46359827ea4a307140e0809f01c548ee1c9838d18f12f2e5e58c79073a300a5e5c3a1074a2f2a8f8c3c3173d47be39c86c1078a0e9c9c891aea13f2e7c5c785d516e941ae34f83a525ed3a9e23985aa9b4315ec2bc852b0895302e98c81be97770f046214b458bce121cb0e4aed87260e3c60149bf8eca1b348f848f7814a57a2416c637104f0bc48dc4489810250d200bc01715da1224413882d11be2ae41ae9663192247e447b83b321520e7c62948f78602269c83348df8a6216f2416c0170a6231dc6e28da51a4a2c8c1a98133073e146c46f8c01164631dc09983530a6220b42c38d8d0e8e476c61e830105da419ca058fae904f122400b876506ce220c4df88f706ba598c75390a91572209c1db49bf98ee36944df8b2289132bb400b848919de1aa4a6b8c9095db14c43b485bc8913005c5ae8ceb1572336428d8bf1091127161e68796930f0d4c9284883871a0e445504881874e0e8455045ad8e8e15fa134c48b0979005eb3d80170b5a09a2416c71b06a604cc1cf853d1106220441688f52c1916b60e58ab7157e261c3d38a95138a) (ReplayFast.packedGroup 6 0x1cd68db96c68c2b1e9c0e744838c2a1cd46458dd9039a0c1441687350dea120c6438b5889071a5c1c9957b0906330a27ec5e503ae234c27e48098e7a10c435d92fe890718fc48288a10906304a30ac615104e20240e6882d0e6a1bd434b875b0bca2c046ba83a724ee24145c192a1079a353caed848722ce2fba413c7350e5e35fc404c72f0e6a331c30a83050d6e20b4399c63f0e2a209a30ac7351826073437a935a839b073439a8d7d1991163e39e921489fb1ad46e1427388de112a0ebc7612cc9073664e8d7d0e5e2ebc416931316aa0c145d486e90c2a07344168697181e1c5448288b70bea1034a31803b1206224c8ac887f193a35f4399872f0dea075c35786b50b1e1e7400b96a70eb2343488f8809174e09cc223936d0c5e090432b850708f6441c87f84fd20d1202635a8d7d197509ce6be8cd683af0c1448288a1181e20b434b89d30dae1b5407e88b728c608bc5d486e90e2a17d4206803b1206224c47e887f0eb632746be85e50636163c4ba87b71012075c46384871a91075e117827303ae07c24e9c30517521ba46078903112621fc48288a1116e35f441687150b1e274c34b86d70daa03f4a31822f0bea103401d8cab0f7221d427f858b1a0e1d622c7c58f2c921d626a4cd7d19c934366be89d29a0f1a5c1f586d69753303c38a83051206224cb5387508c2b32746be86150d622ea230ac715105a0c144818893181e241445b86970e7617d43a8858f1a1610344508cab193a35f430a86d517511856182873b181e241446186151206224c38a882d116e4b3c88f94631afa0c6c68680fd2372341a686c04d00761ee4ab58875237214120e6c82d0d2e303c38a8905116e17d420694631206224c45088c3195635f4182831b1a9607346a4873b0d6247043a886d70daa089c2c780fd2ad5342e39d92da9a0307741374cad8d2e4f2c9894caba34a483a64ecd7d1a0e32744168cab0d2e303c6be83050e6a1c5437d80172d4e51dc48294c911425b1c6808dd1197532766be8c9d19ad0b0635b8d0b00920b02655c72f1afa343264ecd7d0e5e34344168305181e4564b7c88ec981f0c14416863f16ab35f46834b37a10217cc812440f83962cda0e6cd7d195a1cd464e8b550dea321c4168ca119564c4c47e91bd081e0c1439a831b0e2a1bec00b9661193632246078dd1039a327a655c72f1955103e6be8cad05f20f345aa43df881e1ce4359863f2742579445888b7223223cc8d783df0ea5238631a88e0a337466c8f552ff8c6a52d26becd7d25fe36ce3978ce29afb36cc6be930106094c2e3978cd4a5ff0c146d98d7d25fe4c062e48016a5ff1c54416830519be4bf634b863f2626485e3598739120a240c47e88a11126446436b875307be1eea8d2d25b26bd370e31f96049b6735f439a8dc30b9232fa6bec3051b6620b46be969b2d1535f66be87351985447e322823128c535f61828db3105a1a5c39c8715223e1e1c00b94771206224c6be511f905a5a6c6d9cdd9060a20b439796a71b6634126ecc72f0e6a331a6e4d1bd25fd1446b30851111b5370e39a8cbc9b7f110426e4db38e725a2c9d294ba9afb1ce42c594ce987f1cbc5b24bad8d2e51da5d5c105280119963c487870cca4f22486c68909b20ba2375c2eb05c9169612c9644839b16142e282590a361a5c1e0839326262434b4c8903110e07340e586eb10fe169429e8ba59ac6043c9c74b938df61bd42c04305860a33825c2c35b260256aa5b4c63317490c16681830516d217246764b69970a20b45c9931316d224125c9c305170a20b439a931311fa4464a3891f496d30c145c2882d11422eac5b484e9170a0c14416931311fa46f488f847f25fa1cfc5c98cff2616334a5d5c305170a1acc97e873f105a1a5c38a921717261b543188cb719a64db467f4b938e824e1a5c2c72f1a112da634b91cf196d2d463598788860b2eb41828c3f16ee1cbc37a8b498f4e4652182cc3f172630fc5d58bad060a2d443c9c6cd0e5e1bd43d38792860b1cd45c2882d0d2e336c989825304b223f45a48b69237a592caee42c184b20e4c1789277060a0b025d5cc3f0e5e2eaa5d6cc3f175935962c290949a170bc435b875b0d1e17941c983c104b249dc48288fd1212208c45088a3228a1ec48d293a92c2e181c1b883ed045a03c42608641278605d499e4c3f987e342a66dc75b0bca59144829312987f20b439787350e2a1bd43d38cdb232a30fc6b28d7d1bb2370c2e3851b1b4f1a5c8cb4c3f8dea165c416872f0e2a073c6e48c3f0d6e0bc48dc8633261236fa66dc7a71b66073c6d34cc18886539a416c73319ee1cd43998cc1105a005c39c8cdaa957240c3b54dd1a6da52f4b4896a298371cbc3d3482d983620b43978dad8f4e4c2267dc6c72989306e3998cfa96bf1ea40ff94aa905b2d7c399970919e61af438a882d19e92d7e00b8b5f18361cec3998cfb19b75c24b7a873319b5306eb8487331ba21ce4b7a8dac96bf1ccc39786f51836534c1e78b5ea9931cec348863729915306348963929821daab85c42b041e185a46dc6bf0baa1e0a3c5c5d30f16236ab84c72f0e6633e2619c6b50d6e30ca6e9c6370c66374ab83c4dd2e0b11b4226519d85e24672b81d37f01a55c0624292e6adff0d4c38e8752acdf178c215966eadfb1d048fa48ff89e61a442f188ff0ed55bee28e85d1232d)))) (q (q (ReplayFast.packedGroup 6 0x116c0848ec30a2612fc26a8e0d019e301c3e853938c6a3b2a9c7c5e90bd6114c9c391e11d954e1e229924d08b64d468ac8ec2a67f1c3c37c9069068e4f7a99ec45323822a9a949c0f925263a3298ac29706014c1e04b94eca5270f9c07680f31d5638346f888cb812e02f2402d5551b7238a418d81ad085b05bc09a42bda0d23cfc7558271036202c2055ce0d01d602ac0248013057a4a4c0db8e3f1d92043c0b48e29100a1f44406842d260e39da402c08d0bd617b4a0795c91d8a12fc264840b1d8510b601b8805085a232c74e442d8fce1c0438787070bd61be411582150f72054c2298557085a49069208ec2a527043472b8111022a38a471f804100a64a4a465d5991d56232c8b78e6b063609f49d1530b84560842983d22d245e4c0ea918e9c857b19e434182bd05d248bc17242bd9c1a3aec15e808d01d64c1c3e8880d002617ac2f782231cee4c0c71f8115021e395c71482110456089c74e88cb1cd54c0e7068ebb057a043405580532606395c9498111008238a2981c0531d761c0433c879b25fe264490783c318190af62f585ef055e0af498153078bd617bc0649591055e4c0e1118e769c1303b407c8e08a60318d4a9a52ff958a072c678522f8bd617bc11e821ea433486402a86790d060f2491792198e1e486297bc0410bde17b404f811d00694b6e1bb83b8a59f06ec0965273a4e6119c2328ed8a4e74ef477452698bd217b4a7e524f9dbe184473d42db8d2e1c7c16d9312a49b11842338ec6a45b17ac2f794f6a433483ca9252178492557a90ac3372815483e0c8819323751a6e34d9671072947ee23d91c0a3ab06b40d18e1c9b5b09346d651c184962d2279fc5e90bde3cfa8dbc5e90bd609348db51bf9bda3aac24f8eaea36f11d432951a5840e0cd4154517d80f201d417f4dc1880a1552207c40f1b8145662f585ed0ade1132896c0d909c538f61c581af1c7a56c471a511f9da23b0c24f8df284e717ac2f68272a1ff08f41844db18b8a36c2836c6d31d2941a62f485ef05223cfe12182069c3737c472b80f302de493a6ecc00d20a53756091917c9ba317a42f5807f0ca1370e9908db588ee144a6d9c25324d136b623c8b489b0b11dc9164617a41646fc30b4d7f802e33b26bec69f2af535d6847903504f23d4a636c66f18d9359e6fe81ad1c6d265e17682f3132d356639c85c90e365a9c6e494d49a9f5a9c3aa4d498a3a4c1a686cf7f099243f2685c7172991341e8859101098a3e0a671c6cb19b7122c2734cd79ea640540d38fc8999716e42d54cc98d7e5bda663c06f00e616a21edc6c50e8a57321ecc7170d221acc39c8cc719920f641ed94209993331c38b86910d661ce43dd93d712260f94a404cc78d221c5c90b957a87570eac5a24cbb88da268c2b78031089132e665c85cd0ba6369265ccd8d0b92361265ac253243132ae1d2869f078a4e5497b4c9d80a6015c2c04c998e0a4932645c7790f4d30fe1f483e3219d1f0e02b87c2986346f445648338d8220ca611c35d2165306e1d8949698231a7c1d6876c981f06b479f4bef8a3a57625d6c48b2ca120ae4159350975311ac2264ba585d60b7a50bc5eb0e92111c36396a30e2618bca368a169723124c06c84e697071794afd436d8d2a0db4a5345a58ec21db448288fd2cba16925acc5e50d2e475493b4b5591fa1dc23b9c77306e5196e37686e10dce1bbc32d4b498bd617a4329483390662d24372912c969346bc36f8832968b1a443b64665a3a6245444f921b078619925a1c247040d274e18a826b0711271636587a70f3121fe28e85d3260520b6243906c904f0524a8a93928f270f343d2472f8f4a1dfc39685ba8b2f026401a4565a62a16ca29ec1c1013e0712241c5092a2110366aa8d58880f044c03c8043008201dca97436b82260d1419e834a860b0bcc5a141cd89f21a4cb0b41138e2a20b4182836b09061cf428c85870b2e1d7c0e6869726264cfc482890311fa22dc43f8889112646f4206853b0a7a1d543a89647080e044c0b886350aca171400b45658aca47ec21a8825029d07360e68c3e8b2f20b4182848306d636cc38a8697039a52ac2c3873d112652ec5c841cd839a1cbc37a8b490b2e0dac2418305105a0c6c00b8bad120621fcafc8893181205c444485190e7a161c399856703962e92399c5c50b9632ba2cbc3050906005c182836b0e7a120c2c381cd105a1cbc38a86f50f4e46542cb88271ace1ccc6da87930b8e1b1493948278d1e18fca5494bb2cf230c23c9cd672cc236d2399cdd51012359a1b5c1cd0e5e20b4182848306d61ccc00b8bad120a22846858dad291233f2399c8270e6607343c9836b09060c14416872f1a0a1a3c31f86b70dae1e9c46a92a3193232e48e68ce32c862b0a413c36b0e5e209c1788d04904f1e4c39981cd06d620b439786970f4e0bc49518c95196a209c66f47938f2620b49898905114207341b583050e5e1bd43d39489138a2d823c9c1cd0dea306c4e28c3e8e673344416830526160dac35b873286d7306c1b58cd1039a4ac460f436b86d6073439787a719aa4ac4611436b839a0dac39787a719964ac460b436b8e5e1e9c4168483262623f48de89030a361d6c182868f039a1c5437a91950f26321c4e293091822307460695f7168a0dac9b24793839a1e4c5a54975809a386a413c25919b5103620686430be9) (q (ReplayFast.packedGroup 6 0x38fc087804b00ce3b1402d8e9d02e204bc01c8ddb0bd217bc07b815d026a0c6c19183211cd64cfc1a6950b04163a3473b8ecb154e09c40c386d3225633d41638d0509360ae41588b5882bb043c0258ec500b63a740b880390bd617b43eb87dd0fc647fc22984571d86502422640e780ce3b1402d8e9d02e204bc01c870f0bd61be407384df105e1f7407d815d1c1a01243da880303e239ac1a48323026a004c0fa8aa506b2543c9c942178bde17b401f859683e3019c76280fb0072039c02d8e9d02e2057470680490f6a48fc26f87dd00a604bc33c86830bd217bc2f68043267e3a340f8831b026a04340068111006a395c04c8df1016209c45a191831d9639dc17186d3056e2a4a0f8c05b025e4cfc74680491d3a05c401c85e90bde0d34a85820b1cee3b2c138950082bb019c76280fb09be1f74073805300b63a740b880390bd217bc0ae8e8d03e239ac0218dd51cae044409a831b06420d34a85820b1d5639dc7658271053a085c6f8923f044d07c626f87dd02ba3a340338ec501f6039c029805b1d3a05c401c8323283204d472b8009002637543da803f100637c413c81f082bb014c02d8e9d02e204bc99f8e6b0646506409a8e57021a05746ea44df80ce3b1440384df01fb03f407893071d1a383473b85c1847a0b2482b44df8072019c76280e700b63a740b891ff009a39dc02d8e9d0bd2137c1a68e6b0646248a26fc12f0e1e17ac37c91550691039e229846308ae4d44763406780b604bc38786f900ce0d2499f930280cf016c74e952300ce395c088805b1d3a05c407381350fba201c097933f1cd61704706809309bd17062f585ef07c23aec10e82cd060239dc13893a289bf019c72b811100b63a740b880e7026a1f5c3e680ed1dfe0abc06584bf286d10b625a8d72844f023c07a80b081cf019c72b805b1d3a039c0b8812f00721c04386870f0e0e17a42f585ef0bda1be419183211cd63aac021933f0412542c8eb820b069a0a7474680871d9609c473b8df101ea0134aad87c50f7250f49c38ec32a524a5a033c05b1d3a05c4097806701f203cc0768e8d1be2383499f803f2dd601446ea8e231d9238fc67c93f480cf016c74e8171007217ac2f783e707c20fac7558ebb1d1a41a4b75821d1cd637c473b832303aa019c157830104e21f244ba40e78bd217ac11282391d9611e4328405ba3c248fc073805b1d1a137c07c85c102de10b440187d907c60fa475d8eab06ee089c146928f04e2061c73583b9063623440098134844f10b402d8e8d07d23aac1f18ebb06ee03e426f816f23c21f6491f86830ce237c411380b1153a003418d8805054e0eda2e0c107020637c470682270b1b0234058405b80b6137e21680e7035a219c6f8405b885a47843ec85e90bde016c6f8803f01324d2cb758e6b1d560c940b78135021a043c8dd80531c7d016e07391e1247e03cc02d8e0d011a137c058405b80b610b48f087d900a2027c0b78135021a043c8dd8e3f02bb01dc0da815c80b703cc18d8db91cd6039c6d68ecb0466478491f85c101620034764805b24050af6166958880b70af48f087d9007205940c2817d026e3b1c9268e3f0bba33e42c6805a8b83039c26fc271242d0af602682bc885b395c08891e10fb254cc0b79354857b48b473b41b388ee16aa073d1e1100604bc01c870d0e1e17bc2f6922d1cee013498381b31d1a08a40b783e31d760af415782b71c1a0144073842d007e03fc04b8035259e037a216c0e7245a39dc0d98e8d0452013496480391be2089c70d40e783663a349168e77007201348f08803260e08a40b78ec507c63aec15e82b71c1a014415792930fb217bc2f681b92b12027c073808100ea01f407f8035097e37c4086925d20a6137c76342bd9d8a4a4c96487b90fa20b1c1f48271044e3b347558df1265a383477f8e5706ee1de41dd42278bd217bc138827927ba39aa0d9c1b31c1a10b46f8808d23c2200c9168e77260e01349648ec5247e00e40b782bd035a39ac49882270f721fec3e880cb09d60742216c8b50bde17a49a58e6b049248b473b91e110061f64097870f0df23aac1a58325144e09c4a7680991cae04440d4813502ce233c71f42ff822210b20d9d1e1100648b473b93070fb201440d98e6b02de0bfc01f8097237604344658eab064a06bc09a42ffa45a39dc8f08803260e06cc964816f0fb248fc34086711be212f40d682ff04e2061c058800d0b8204da17fce6b044e040412482ff055e3ad20d9c0510492478491f85e90bde010c6dc820726960cd418d82711be23aac0d98a9d2ab6059c72b8dd51c7d4c1e76285e90bde03f407880f71d1a38346f888cb26964c1c7558e6b04e2289a964c4532591478691691e11c7e1f944738cf91d914b462ab88e6a483114c380870f0e0e17ac37c8ec708b2546c92052c98bd217ac96451e1a5a2478474652d181f239dc1148e77009a00e42f485eb02de1ed4229938725a23b2a964d2d1154d4a4e2f485eb0da6193476551e182fa550267cc5570bd617b42ae85631d8e5c147614217809a08b43da406782ea543c765929300ce08ac02685e90bde3ad48348f3f26964f7c7558271030e37c418d80370f6a1eac8ff923f0f7e20bc108821706b2003c31a80b1074e33e275ac04d1cd63ad40ea92c880cf08ac2f485eb08a647849c78e3f00ce018c2298ecb154e) (ReplayFast.packedGroup 6 0x50f400284350c6a288a522c05b24d23b442ad8edc947b06845224a3180b649a4504c0e91752364c04b956c923305dc2ca888b10ae246407d80f917523b4474784390b82493a48cc595112232149d98ed08877016c93485e90bd617b430d846922b628cc25f84230aae14c42a88497097229046c981770b2a321443c8df51c5e00dc0d6893700d510460bb805b24d217a42f585ed1dbe547407d84110c3611a48ad8a33097e108c2ab8531092e3212208c05b24d23b7c07d951d02ee49cc76a804f082237ec01b843b09c9104676a804f00b649a476f80fb2a3a05dc93985e90bda35bc25c8e35084e00e42988a08843b016c93492730bd217b46328919043a10447748edf1bf6547407d8d6f097238d42138423007214c42348ed5009e282602e87b5154e1f6410b90391cbd104602d8919043a319493492730bd217b451885310aa210447518ea11bd638942f080fb097200e421184691d3e013c02e87b50ac21f6471d9039042e394a208c05b24d228c42a88a3d1232087463292731412016c2a8853124d2292476c8e311bee03ec24d84110f6a398c3ec90389493016c2a8853124d21d3c67685e12a7e37d425c849b2b8254b47318ba9148b04442be4a3d8bd217ac01c8e310e9e28f2504c05b123208742f485eb009228243a78a4526022932504cdf71412384a208c05b0f6a01ac3ec8879082238c46fb903909363972518c05b1232087493485e90bda109c25c8df71bea37ac3a785e119d9246634185e90ce217ac2f78225123208dc11c8233045a3a0c7338e73040e41a4a9e4919844a17ac2f78ea50456087c73f421d948203cc01b8c6500b649a493985eb0bde24647748ea508762c942988551149238d41f08a3106a63afc09d821d0fba5ba473f4b2581e6016c2f485ed055a109c5198081010e125c76a804f225628c413883088877016c0d681a31c6a10ec72f491980b6246459281ad0346389421d8e52964b29045924919948203cc01b8c6500b617a42f68c9d19ea38c42a882ad084e28cc04284971da65014a1e8e5d0f8a068c48c4cf58e9e33b2656ce2f280a396a64ec1ad28b9292629889452469290602d92691dcd28f652493011481246e1269200923302cc498808f1c2602b472e46459bca55546f54047808e17a432286350c7a24640354645808e17a42f58a3d1236191403541f180a607c2642c46309fe48cc2ca4c8381f203cc6f44c75809e013473c4c6582ee05d47514c11ac623bfa5d4c0fb1c3d2dfe6bc86351aed2d6600b8c64968719e434084dd26312a9e7748e471da92a4e2f485eb1a8a351c31f8d3e91a317ac63a88d1260218fc6414a0d822a545a504c4b92b8123462f58c8518e907d60fa8cec919f1a3cb0148b782ce4fd245ac4bf0b9e427a417c6790d02138a402c1672ca91f2622c8b7e8e0f3bd48368ee28baf0f1c97f45979aa2175a26fc71f1959126e2f485ed013212e4997956c842f014c091821688a31de42df443b823a15441568085028910969fb80b086b311b48ac42b9854e0ef2113c4b50b8507d62f485eb2a6107c608d91ba83d758448ab41c986d22ab2055c5490b79019e2a4921480b7019c02d8e29015603f623b943e815702ac76485dd1d8d02b602892f6815702ac76380671d92016c71480410e021c342f485ef015a14c407e85570af63274212857702f6046c26a843b2376383402481c9030e16e46b98df1006e03ac0f582072b5a39ac0848dd102ee3a34765822f270e01720f5c1871ae637c40758037009201fc112817700ba4e1cad08eca83931e9c76640fd9d8e17a40ae8ec30ab62c246c480fd1b1e16fc25a81eb17ea07240f482da839317a46c486970e3e17ac6c586830ce20aac1c581c90ed907ae2f48d890d2e1c7c2f58d8b1822072648288b70bea18d467640fd9612061c2dc8d7301fa37c20aec5eb0bda2ea207ecbf5015e34d2056c0ab1d8e019c764805b1c521c0438685e90bde54dc2de80fd1c7e49042bd81871be2012c67c816d01ce28245848d8917ea224405691ff044a07ac1038e6a8157019c02d8e290a9203f46f8818308ee168c2ab95b11cae02ac07985fd1b5e38fa07ec4b50b7502ae0d185bb096a37c2033cec900b638a476281f501f6019c72b80ab1c7e05a467c815d0bfa1fb40d181a510f237c475580fd1d8e15249f885bd242a00a40c3877929da4522055c0671cae07d402d8e290082014c08d91bb0156025c6f881a303924fc476341c99d8a03ec0bb924501f902ae02d8e290236010402991bb011607d47628ec90cf21a0470684e3098e503c57887d11b5e072444780fd1d8d019e0fa8ec51d92016c7148041023a56c4763817700ce03f444587cd0fc602ac0298dd503e246ea055c05b1c520474380870d1c7e15ec055952683eb3b142ef8ec8815728345c4821725ee02ac6f841f18116503c706415d822a33e40a840fd9d8a3b2402d8e2908c6039c67c8067023638fa073c5952d4e1662033cec900b638a402086790d0217ac2f6855719f2156c71f8ec300a65234228912d2375016e02d8e9d2a46039c03380fd035a37c207ec0e700ce54cc0d796eb1d55039e02d8e9d025e08d41188e8d267e39aa033c0671d8a016c74e817101ce38fc08781f11be207d409a87dd02ba201c07e41f580b63a742f485ef06360c8c1908e6b1d560a7410541f181ce))) (q (ReplayFast.packedGroup 6 0x12d42df405f80c6001407980ed0876017c6c98ddd09c217046fd8de70b2a37cc1f8861100c237840568de3022a035c21b88252a4d035e2ca8df30ac637e2056c0050b2a37cc1f880ad1bbe37e42b1861f11cd0186079805f0876364c2708dfb01da37742e08de70b2a37cc30880d700a2375403040d7800a17a42f58043039228ea030c05f01e610ec0768ddd0b82379c6c984e11bf616546f9861100a20014380870d0d061c3c2f485eb1bc60184020817b01ae37b41c38c9306d237bc0dd93db0aee36141218ba1039317cc6f240d780c201040f8805f01e610ec0768ddd0b82379c6c984e11bf616546f98611000a17a42f590691bca17cc06b81bb1741035e38086790d061c3c2f485eb1bde0e246498ba101ae1e6c2eb8c4480c303cc02f843b01da37742e08de71b2613846fd85951be6184407480050bd217ac03090691bca17cc67940619bc6377c0d085c11bce13846fd86830e1e1be46f6838700c200a40e48def03764b5c99f83451c4629520e4c5eb06d2324c52c861101b2102c6f940618b82379c2708dfb00a217ac2af8def06d224b46498a59237618440ad815d1be5017e21d80fb01d2166c5d488cb00a2025c2e08eaf1cf6017c0e480610abe0f7475e41c98bde17a49a58e6d1ece38bc51382711409018607d859b087600142f785e9269639b403085f31dbe2ea4028803f012e46ec4658eaf01d21c34341870f1cb60e1c09681a503e6072475e41f3849600fc380870d0bd617b41668b432bd645a40c1857a80bf03ec2cd85ef087617a49a58e6d1752014401f809723760434465805f1002201c3ee81f32472390a0f9ceaf007e085a030c0fb0bde10ec2f4934b0b3639b45d485c11cf6014401f8097237604344658eaf00be018440088070fba07cc7218217842e07c46cb8e2f064a04d20f9c05f247101860ea806103e609c4a76459b81da4eec2cd8e0f000a10ec2708e150bde17a49a58e050be617ac9178e070c2233ca2cdc46b23ed165626a840b8bd617b4205455f83760b3406f44e188f2470226fc3f10865126e407814e887703e407d8e0919064eec7474427844a08dc11c823308763a0a211d23f0fb23764059441181e640e49bf891885730444a0e42ad821e507210ec45723fd019622d91fe80b73a841f38eae800b016c978805b000a11d48e0805b000a46dc02d800508ea17a42f68423097257b42a892650d061c3c33886f900ca2c845a4824706920ae2032c0050c62019426f805b24d217a47738b1e80cb016c93485e90bda001423a92651dce2c9a002c21d000a0194774822d245a39f2032c005043a109c00282ad045a104410e805b24d2126c73d85e100c9126e916821c88771a0c2f486710bde39948d28db880cb019403082250bd217bc7108de7145236e4103831b04e206b424d42ad882200140328061044a087402d92690bd217bca8e8e35055a36e4103831b066a09c475b81af087637ec24dca9d06390af608082bc887708740028427855a17a42f7934b245a39c2208c005043a5554156d22d1451011e0d185fc800b087402d926924e617a42f680051db2011c2a88d6f030237dca028e5d068254dc7224047800a0ab4769821d008e016c9348ed901f63ba493985e90bda26ac7188039287a1ed43e287d9082214c42138497097228c46fb4411800a38c44d5821d055a011c02d92691db203ec9398a3d1cba104424d8df68823001402d9269135638c476c80fb055a00e47748ed3287a1fec52081ad03a10ab6520805b24d2001476c80fb043a0d3c93985e90bd617b430d8469146612fc2118551092e12e44d58e3109fe37dc32281ad10ea24dc3dc400594820012045c7b5247e2462002c21d00b649a4939843b008e10440bb834f0bd217b40028497084e14c42a882ad0116191402e84e11c5a156c71944e1808e05dc298834f0c8a0174a2e81ad1be6156c6fc408b80b649a4939821d087617b42f48005092e109c2988551055a28242118081008e10440bb834f0cf21a0424d95c1017e1384045855f007228f43dc8e591c061f44a08455f82ee17a47168e1d1c02131430187d10faa223c3dc88610b2a166c01d89f70a06157c3a6948a9413011c0bb805b24d22914717803900b90ab602d9269175257046c9400580b649a4504805b24d249cc10e8411087600140238177069e2934549864514921ed4035923f10c224641568e2d1cb21544aef42ada4d22a9c2a8955503020ab465694050102021c28284c51c9a380c3698e510612170418382711c9e0abc5b84aa79c5e130c7194a49808e05dc1a7864500d621845244a9380b649a42f485ed1ade12e47178e2d098a57047004a4d80b649a4939821d082210ec02381770bd217b401c87b500d648fc3ec88611462292425c84270a62017491a8a450a0a18dc5494a4980b649a46fa8df32b5637e2518c21d00b606b4059800d20a604d4298831b1b360ab2002c04702ee0d3c02d9269008a17a42f680050a620ab42138073010a12e46c986450f6a01ac91f886109fe3b446fa8919195a396c0d680b31262000470885611baa390a48cc1a32ba5191601c803b006e19146ef4047a45a31d2002c17700b649a402285e9123228c452284ff10ea21843ed888f0b36011c0028a490aa238b401c903900d639640248e411baa383a524c5e90bd64a646bc4005908e) (q (ReplayFast.packedGroup 6 0x12c40241ef8e3e1a72031c9cb00f201dc1b182e100c627340f78717260a23f413887690f0201d435982f30f3e0c243c2906713661ba44d541ef92fe272c12e82e100c6273438b803f00860114359869103de0a9caab82eb07162d1448288a10dae18c431f8609138d07be1708063139a1c5c35392fd138d018e03182e1007e010c1ef81ef139e1d8c3308a0313d6263412e94e3030e1f5450f838b076a51a44a189dd0a3626bc4fe818b07860c342ea895a8cc307bc4e786610faa25fa330c063139e187c1ef81ef0d1a2184330835300f201dc1b2804100f627644ea89db0cae24b431f81331f65198617086611371218630f82e1007e010c4d4897d1342097435682a70faa26b41758533133d1a364e781ef28a20ed44bf4533878650a20f7c9cf10c21a3403c80770a660c6c1b281ef0086232c1a9839d204d232e02183532dc11a3629981ef00c601040218a03073a1a344a18133122d14ce4e6853328a22672299c533133a0ec44d94725a2321eca299c27100c65a944dc82e1080e0c2c1e1853313951a36501804100861a347cd43df939e187c4e389cd11960b8439283df1395232e03189b88d1b04cc4a1458f85ca464c16f4275935218fc4d6406384ea018c4da42758b1e09d42f8868d119609d42f8806305c21e0403a807900f6195c28a87a5007e01147ad90f9093e4432374c30f080d1a3634689c08d3344a489a8cc88d1b0b8413a858f0b921a3434c86b30c7e13e4a3c968a8d1b072c49f458f84ea018c170878119da163c4f585f100ea010c022807900f6340c32b85150f3a13e490f910c8b1f018c4f582e119da1cb450f85c9090a340c35984f925ce28542929261114e22948e691192d561ba48fa427592a2018c17087810eba01d401f8043008a01ec2c78ced148627ac30f87310c1a1e7434686a71a06145413a898c8b1f254403182e10f0201d401f8043008a01ec2c78a2513ca187c398860d0f3a28dc33a86a7145e145438b89850d6646e41758d7509da27d48f589608b1f0b8439c895100c61e0403a803f0086011403d89690c3e1cc4306879d0d1a1a9c28a858f13da26044f48717260a1acc8dc890311fa0bac44991191aea1d442ed968a8b1f1d7401f8043008a25b42c78a4f04eb1acc27c8f53206a43d477086d5093a09d4a68458f8e72010402287172672240c47e8893237a1d442c785830aaa145c29296ab140d25b64c7898b26721acc27c94be92d3254403182e113ce28fc359869309f21b544699119143625962e4968a92a3010c02286310c16271a3d9c5cf1991018e17087810b721e842dc89cf05c2018c3d980431d1225444b280431d12232a4b2c2e112ca1a5c8e789b692cb0b844fc91cf0d2228fa4a8c7b30c62010c74488cb1a9225445078a3f26da255e31b8a3a92a318c431f863514264db467e48cb943a18fc50d47b38c6216e40218e8919da290c528871f0f664c04525936d142a533450f47b38b7229440218e89148627f434b91cf143d018e03c807b00863a2432b82e1008200fc7ad8fd300c633b45218d030d1e1acc2dc8a51143e250c2e481a723a1018e021807900f63a2432b80411fa600fc7ad85b905c2018c5178a4f147e1c5c34b876b143a24fc47e85c9034e30c2031c5b905c21ecc51b806314411ece1ec82e08e6b0d4ca1042e185c2274439a87b3103a25423d9c0770082011403d86f513bd1cd60218a09139e255c2928735142a27f450f96db23a6241c9898a431d1216fa39aca09139e255c292870300861cd44fa89ef13e2171495589e11d121eca39ac9570e061cd464388cb12c11cd650489cf0e2e255c29280430e6a282c50c896525563a244f247359412273c51389570a2e011438b870300861ecc305860d0c621a343b591970e6a28724abca271412273c03b8041008a01ec2aa85830b5259b44b6895712c21c5c46588ff12d1289e50489cf0dea1cc43d94965941628644fa8a250a3a369a3d9cc8712da255c4b089650d2e4c4c48288a10f6625a2504c9510e5a01dc020804500f659b42d485550e06321a4fbc6910ee1277e38187470b5215524ddc9cd13570d4c4ce495d8e2215524adcd1f0b61232e2e3895c90ef13e484742e185c22742407cf0703463e3a30ec0dd10ee49b2170c2e10c3a007400d819c8c3b18744078bf112b5203e4078bf112d9203e03b807b2562169c020803f1376161c80b8fcf1eae069c493461d8c3a2732403d0f3220a14dc7e3461d939626e400b89b900f201ec40389032c66187440786568c3b26e440389032c6601dc03d85ab0b16218431f803f1eaa010c81b80411f9a01dc03c87a706c61de486094510c3a4374191827d12f9201e4dc8893100e18fc918886090eb276430f89de90c3271c407c61f139d201e38d858f137659b44a848018e7618dc91442e193a21b341e5826700ee01d403c807b255e47a417c915105c21e9c03a807907660c223eac3b30c391d3638b94ca8c8b023407584252dd9187e39596668c3b097435595568baf015402886890cfa0ba22e0c3f100d64fcc4268531280e10ca2cdc5f30c3a58ea205c1030815165623496b88abf064418b9524887711aca09440b88d613542874369820611ac26a95650895085e9f793fb283107ce078835483e31d8c3b383b8839335fc57e40d785164c32056c3231f79018e2e4911480c3) (ReplayFast.packedGroup 6 0x4a524e6c01b2445272e00d91e69393006c8e545278036149a4e3c01b2375270600d9174806b006c01a4089803602224dec76703311e2e360878a93773d2413c902c93731d94ac949b782b207124dac2e72b0526ce00d847724390b061e082c0843b013c10e413188c604c2211c0f30845166e119859a8f93013c3e449af8e2232624bac03b12e9202638c8808935b005c65f478b8e821e2a4a4c1a1129126ae3b3931c83e701240f948b58f0222d21d5c7230755120e2458482921b1b3c48649a98e2e5302005c167001525a608889689233040c48c44df88aa137a17fc1a105fd26861d28d7c80f311b403c499f81da3bfa295c52b2d2926763598c32933703acb7646f782264ca2310c1130c410d1608983448697044c1a5434782260d1a0a3c6f70df21bec37a854f028d265e0b78ada9327044ca5c49918e9233ea193c30d064d263e38c94b6931b1d7cb22498b8e32522a4c4c73927ad21ce23c8872930b00f49f94135822652c2031c6932c490046a0785df2c61002e0878134800f127c00587c50166001c008806293030a4c502421d81f608724bfc49f0fa924b60b3810f0ac624b4a9c41318bb604c24bec3e1215124ee1d3893a8edf0e6c3b749798e9257324b6c17702ea1d52478d2b3254e23c24b4c1a91b2925961dd83bd06f20d26089834892c3024c07687d70fb21f343f787f92786063c2e381d092b7491407349578206144a4a8c4bf116a427c2e38b96811700dc045494981da0ae24a1c0ed182124fe79e8f5b0e9e3d5a49dc3a1074a29d2496c7d310b6032c0088432924f0fc422a8414830306049744921806e03ac3d5491989aa038248bc54d03063a9a45ec123036e22f2465c767061e536a43ac08100fe1952419c01b0c9e197a317c0dd0d9e0f2496f421980361b3c3a484470c5e5b245c8821923ce14b40ad85808fab03cc48c476988ba1194877475d8d1e1cf42c494a88dd31cf42c494ba8d1b1ad4450887109da4be2336c4f9256617148de88a52d59194e7df81ad1e9118a601680310339187e1f596e48c1706dc96c44fd80764e12203c11306260d2a1b2c16d02a109d627c84ed1a29082635582a305520774104413182e61574073925511cd01ee00d805324b101e62b789a30062113203ac721257a562a031c03d093e1174972403f8cde19fc155401b80c6264400d80751365006e00d803f07260f044e68717080e0c2c8a996bc80ef5bc446a40758dd200fa021c2f1211d006e00d89ce80831a2425e403f939600fc03182f1132100fe03c807706ca018c03a8307003626ec3d39066803f14742da401da0ee3ccc13e90248037006c30f876900c601dc03a803f008601e403d94510cae0c1c1b282a3003a26343ea897912fa262c1a982f10c7e419200ec61f00365144021806300ea01e41838997003a290c09889ae803b006c03c807b0c3e195c0318075060e51444cb801d00ee0d94ae28274803b00fc02190231e6209f483a401b8ef2007c1d8801d0036067402041ef835a068478c4041803e018c1da917d00ee010401f807906c64a1449340458d1e13f200fc1ef0c3e018c00f807900f6086c314804500f201dc1b28779139626ec03d861f00f2194c336860b219119b6031899b13ba457c4d7460b8c16255a022c77900f201dc1b28063076645f403d861f0cda194c4dd90c9007e010c022868d1e7a09e48154045808200fc02180451f463ca482d901f035a17cc49d466d80f2018c00f821b03de187c03d86298d8a1d1432b8628815b02b485383251f6507be0f78949039628e2305c63f0c6a291a1cbc75f0cd90a9e34785f30c0d07be3ae861f0c16273439c88cb1226243c40d8835078a07bc51f8833072e276c153945104b2262c1c5931f28a624fa419c1ef139a018c03a8079060e1d743058043238e262c3348833135907be4e6806300ea01e4183875d0c3e182c0f780432922245c43a91c7131219a441989a8922f182c4e69491078a1ce4465890f106a244c40d875d0c3e59ac4d482a728a226241c596411275232e91d860a90670ec4a2843978e72182c4ed89ad0d3a0e5c49f475d83de273a38ac11322751a7618693e48d1b24840e58984854f018c03a8079076a0c1cafa40ad863e02b20f7c063132207bc4e5869113660acc1cd892683df07bc34e868d054e1d744bf468d8e2a1c8438f868d13fd1d764e5860b05de094c34e86910d6600fc02283c5260a0e94267906b23ca24142748737139251649a042a780c601d401f804300f21ab41308307054d1a7630583c513961a744da89cd23e24d7a34ec1ef1371182e031899085670f1c41941ef938207bc47e9119139626f44b289cc83df07bc4e5969726261c5c02189eb1d12290a0f7c9cb0d221da43c08075007e010c022807b092e14544e084f90f3a40d47a982b3120a4ce434e81ef0ee2232c521827d25aa2632159c07500f6272c24b8515007e270427c87690f021e747a9804521ea127402190351dc21acc48b86910eba018c45088a30daa1b6431885f30c16290c4c982b30f75245e27c869100c6010c0228913121e22843d686d50db207bc3b8863105d60e2c30595f513260bbc4c4483384b220ca465c7170e4626ba430cfc50bc23f2a402c56f0b451f564c7861f13111a3602180450d4a1832332c6b30dad19862e486652d550f7e35991c285c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e8c6ea8fa89bb31ec427984f927f137560ba823908c2001a6e8cf3b00ca3ce26dbcdb7221a116c87e4db788ca115c8814dad81e603ec7964b6b89f213cc5b54da781e603ec0768efa9b2b1e3c0e04d93a0ca0f8483c4d8982ea05a47c34d8580a203fc0444d7d81da03ec7b74d778c6e36da6baca970c7e34b236ec0f301da3be236dcfa307c23e9a32cc6dd0cb21b6a5dcc2f305e22ee26b7c2f117792ed617982f11769356608989f922c619526aac2f11765354617583e9252130a61f590bc946f309c51b8c289a9f19541ed80889a8f1d940b0878f28d909e613c80b6944b09e45124425884a572a6a2c16f231e04ea69acc8701c534be7e98d0f1fe925ee17982f112f501960278064980f040c6034d1f820e1452656c17f02c128ee8fb934708ee15522e6c5cd0b8a2c723d0c7a1195928e651d8a389a27012c01c82e10f5614c43f192d10b45343e2d485ab0aae33f62988cfb91ce4e340694cf988da4d8267ac17f0b511e863b187650f4133262e485cf195d32b677285df1de53276338868109793266262860328ce137a641c0f70f561ee43e687c52b9613ac0594c7b82260ccc38941458aa20512060c293018108a663d8c83046e08a48234c8398f640fc116906498f708ac11c8235208531e6824822920cd31d611c965298e74d0c01a4c6f8e561a8cab992b698d3418c85c86d3218923be28d8d58856f0adc0d888ee952f340c27c84f31a5d107620e80348d3718fc34d480f9b322a5c1c78a74856f3c74407400f856e003a622c1a303423c4a496c4c912592bf657e901894d729940e78a6a9867115c261892c98635c0c0584c2b9ee213148434c259a0e131c2618f7c937708c411a902484f71174003401d803a09ec4dd4c11a11e42f41f290d8981f0d241db48958d9636fa42ac5c70b122254b6d46078b922c1a1b6c1e912562afc1b6820315762b0455c87190c7e1a3c2fb885511ae581c3038ab1150a152cb4f436d957e07a45478a89061629dc12a838f06d92ffe3b082590d6e5344b0b4a919d025342547c30f1559106620c803487a30abc1e84a89861e2ab43828a5715122ffa546c64d08de186ca724a8b939212f2544c3c1190e2a12478ca8d151e2a1c5448a8b11e22a42603c4710a292ffe1e18ac497f70cbc8b74bf38a3a4b14b6d4bbb93d226aa5d4c693114221a425096bf0da92e5e4e491b2971f17a4353868a971b044ca864b878d92489a5b8c75f09f2121436c88d5239a5ad41af401b80a2006a21ac3f1108e213ca23843493b314944ec81e50e252d260ee8204941b04542318a0d06cb5a9c1b24b4385120a64abc47c78c021f1c9e94b2589725002287c177248511e624b84108597042423c850e83b7076c165805508ea18048c18287139256a20afc12302bd2c7e0f1821e95fb177c80a4a418f022a9c5208bfc95bf2c242e98b1495b730d42e98c38954f2a9c2e485cd17e52a9e5ff85c517f52a760178142945f13e45174a438202022250ed1911485282e50e8a0b173d2a4e300949e94a3477c0f09390949f01541208088949b06847e84a4b8bbe3f22524d14316a1291e0ef820a948b46443898a43a5f60672520c5d317e928fe33a866f00a2015c2734a3b947617242e68c68947731c42e98c6a947331ec63985c518dd282e9548b8e93fb282c0d789fc85ef0bdc8854a37987a13b46164a3389f213ac57a4a3196462b7c2768af0945f13b45f44a299e8a06b47dd4a2784fa28962f98bd8944309d46898d2484eb09d468884f31a1d287e7fd90150da6406a2d8c3990b61287650e8b970b8a2e3250ec5cd0b922e1a50dc5df0bba441a50cc6770cde55721e3c3c7177634a21e3cc25078e3062416c18b1059285611c8340881b355420644298a8a10a245ac8b50b922dca509d5ad2b5e0672507c0870b2f020c2d1440d8b2e10346d545b184aa1a841cb42d585aa49e43454373906a47340c591370b6219ac1b94a0b981e3eda504c311040d281e2dc85a08ab31cf4460889326ca184c2ac8750862f0c5c0c88382940704740cb49ff8e36353a4fec1b11e1127e6123824d069127d634984f92d8927c635091ac92db0cdc0a04915811e06ac0c6436582da166492a83648f0f03dcaf746998e7217243c146638b9e1a62280c0fb0eaa1d444b685008cb70bcc1768c2a8937196c2e48c788193172432d87870f12474c331400f8452301c3e880c9001a003c24d454d83061534aea4909879a4cc23d8c0eb2c62266a3b8c2430689196e2e4891516a24de4681436f8de20dba260c3c1098116960c5876e89830e4c2d240f187820e4c07842bf8e5a1552078c65b04b21d6c34886b705e21dc448288fd1212208c45088a3228a1ec419682bf2c2e181c1b883ed01e21304116962893df00c401984030a4e05124f6c037007600f401c8f0109723e722d7c65d0b5d27ae81e90310c224072437c4710a1d1c7e319861286e71bc41b945f98d2e49dc92d803b007a1c7c2fc4163a43624243b84003801a000c07881628d771d0c21886bb0ba2121c28e886f0995006e00d8d8493d3006c90c49e78036483a3e1c01b0f85279600d961c93c3006cb4249df80364d624eec01b2b29152e00d854a8fbf006c3ef489d8036227232fc01b0cbd276e00d930e93b3006c89f49d580364d3a4e8c01b26e914b600d852c8803006c20049cf8036) (ReplayFast.packedGroup 6 0xc3cb6f405b80b6077c1738e310189110e65681be80b738c42a48c8b14121b143a292ef0bd626d402d811303be1d9429f85a90f4e2e8c3108185088638ca504d441289e322c2a2944100b6044c0ef8a091c261e9a5f1c391074e0e8c5f14a878a7a00d224ac24d289d1146a278a0880b7152402d41ef9c8e07bc0d18f02884706b4791405b9c62016a18eca5d09da296a056c4230639016e6cd80ad0f1e1e442289441136a077c3b28ba31c662a1c47f87a70e5a125429f942f06fa081402d8712950f1e9c3c787910eca0f3447f84958e5a2c8422140ada88249f40ef89b508a20be446287a7015a393ca2081df17460b9c4da8e33256a381454340ad815a05fc72795c3056d02b63968ba305f20b9c2c19251190e1cdc2a28e131bea316c6ba80ad09292a1e5b58305150d38fe71f8f0d03463e4a71fc1a1035a3c7a719c2b711fd282650483468c8319046fb478d92762a0c1ce8aaa8c833844320878d000d38b672689fc8833272420c8e2098e753a418b8c72941328241a14e0186ee0eea6fbc3011be92ef63b291911c6607f24e3c70f0e1a271a5c7c73d0e76333a5b6cbbd171d0c9637983250642407a5b5cb6b16da13b45ba4c699c0e37dc2724bbd88e6568a5c6c3110691165e23d85970ca9169e244914f0b4d077e0ef85a0950f3cb40d68faa8ffb115c23290848f1b47fc3fe83eb03a2177c63442e1853249c2119cbbd05c2407c11990648eb32e34700420989e213ec5ba41df83be0b9c1048e31280108267188dcd03be0b9c05f809d04c6570464585450a7e151c3b285bf0eee1a2c3c686cd0f221b143898d930386384c15293e126661d620efc53f0a8e1d9410485eb0e8a1b148b182f903be0df43d384438eee07f20efce311916152410492ef056e16a40bf81850a7e151c8b189b50f4e1ddc0ef914f227238fa0efc6c507b617ac2988e2d05462ecc1548df5244e45ec0ef836d04c628c4a598443006a04346c4941d09f22a645728ac72cd62a1a727ca311bad393679b83dd07c24762723c1ef1f15391678d81ad1f19390eadd8f47035a3ef26f7c1af03623c3224acd75152e2f1c69642099916151c2a487650f4e51040c387770412513c37b8343068e1c141b68def1b261b3424a4def8412322c2a494410f4e061ca278343068e0db438286f70eee151c3b28e29092b07f415b42098f4e16e44da8c8b0eee51042a288c52d6e14fc2a385490eca366c1048d930d9a09748f49227055645546f795e30f1e00cc015802f05d212540ce80dd056e356c6eb4de38342068c78849cd8fbe27341dc4ddfa3aa377c0d08de28d4f1a9ca724d899b120fac1f48fb09c83092c521444d8bda17ac340844d1c8138fe71f8b629c831b2ca3a94b29b3706146cd85a89c7f296c5318a650cda29826adca5b09f2299247fca311be91c8e39188fe963f08f458f4d37a3220ddcb414d2d9a5a356c69684ed1a6d248649090a707d2419271dc6710d060aa2719c3cd032d38c62dc87a69c5f3ee40d090029c5b19d499b4e298cde58d26f4c3cd038934fe31f86371a7d37360c387a6946328c451984f315b12ce6a898b38889f11b42274d93a29e12242d44975864625d23acc64d1bd21d5e6e68d9280ef01dc36c46df8eae1b7c3ac4d6f849644ca5e3c68f0e32521ca5d48e985e635ba421c843178d22c6398937c8de7408482c83231f49107620e92b8853f0a7c379472785e228da2fac7270bea23a44584a97952e33b2710c0350a4e100a6fbc46108b643b26ebcdf721560f748504dd382fe570a2bed0bb20660c8c7e3417182e215f26e7cdd31bae373a51ec16f1479016e7118c5b00b5387e3918b449c3b013c02680491ed1386e14883009c2b11ec8fe4e13a56e11ec7064e11807200f401b8f0a9c03578ca0a8e008c7318e43208e09a1f611548794df787c20f9c8654b6d96d62db26f4c1bf0c8d316e62e84f318b537361f183eb216136b6539955e9747193c5d140e58202290c17d80df01ca00b4051844d29652ef61708df6976703e46d64ba385ce48442d44ba186fa1c4a5b4c4a508da3822513c005054637a47438e91144e39924d3c9a717720bc41798bb3176e19b45de4769acc633b2323cb69174618dc5d0464188ae1da231cc6410c8e18e46e64b698c7e2da2707c4fb09ee2db24e3c12d138d34d607f80971a6a4fa26f8c04b1be137d66fa90a107d2417a182c2f10609383632a864d048e596a704c6cb09c61294248844c9c0f03ec0e887fb0ffa1ee410e87689be7012c6f94d7d81f235f2702c2f90d9a4b1a6fccd8901a6043c3eb941d0fc603ec47390830ac6422a6c4cfa307ce3e92427c16f1b1109e623085f3109e09e26eac2f322550b8611b822f046a284481440cd811a00dc3dc80cd0f8a0bbc058400789d237e46ea82e1000e3c52701c0e90a2a36b26fbca111bed001e17080071fc1291e523820b1c0317bc3894a11844a28441144df988ba119483f4df7846208e48114df587ce0fac837492187d60f9c83a40cd92421f340664df3809e01347ec4df1809a01247af4defa7be090caf495e29bd7015411e80889bcf108c3da484f909e1f1250dc5df0bc2424217bca1b05ed213e42784169bcb19dc132825d1ad935d66ba8de19aee33b26eece991d2a1c4a6edc0fb211d290e0288a4292ff3fec799897f210137567d58fad1e06)) (q (ReplayFast.packedGroup 6 0x3960038bf11b260394003930900862b5c2d08531083e2ce47fa81251fa503960728051000e2fc4984804315ae1d94704847706d2040c2d085130b724654adb86cb091603643828703079a06e40968ddf056e106412f83ba81cb37a40df86dd000e2fc4984804315ae125c2d082e7288214c4a2782210c52213c1148df12e0a338c6da89a70d7638246db80371bcd010e00393090086067c16b95b7136a2da416683010912453c07242d78eca0b5c00393090b2e067c50795530612169c36692af058647e402196cf0dea0c7c2c1819906390c7e5b68a00863b108c18e42d78a8a26d40039309033e010c4628ba32d6e384a0cfc9b500864ccc18f80431766001c98485a105ce510446285310a8a1aec70488ff256a4b7404f95b70d9647e416b944f0452067caf89704833f14c426e8df30cea4ae40cf86392da923fe7048bb4863f001c98488c5000e38249848b690086160c18e419f821a043c088819f1fa903d607a80f7211d010e2d08043000e2fc49848c11136a0c7cb3981b9288223146c98b691c12513c47f431f936a001c60880430a8e15144848bf12612351423d92071c2a19349f3834305465394314866f0cea5c143cc8f8103720c7a6a2c9b5008615140038bf12612351418096b71cc6390c6e783a70ca535164da8007008614c45d986bb1c12073c52c95b31a8930460218531000e2fc498482b705ce23146c99583176b073c421cbb30d760ae450f431f803a30444218bb5063d010e003930900864654adb86f50e0a1c0c1e68d591cca06e4733c9b516d135662a2847b1c1a35641dc4e65800e2fc4732831b05ce364cac18bb30d76396450f4e658086001cadb83cd17e20b9c6c983b72b06269c35d8a1f04e205bc0e794f29cc7193459c90f9221a3d6c7e98997222935466228d511f2d010e285800717e24c244628d930085397687c849f1eb5396e78b81ad1f112b9e348869315cd2ed66128bb49cb3073ca7c44b18d2212c45a246dd81f21b7272bc1b1035e3c4a729c16f02d23e22728c46108b643c2727c16f02ea3ed2722ce45034606847824e4da8de06fa054ce4d0e2219f433f866f0a8a12f42018db5003601b405487de9c8f0df47234e4d94e65bba723c7651439381e33c8e069c6728c434d4e31aa120222379c24924f90c7e18f86f29c5b1f7c1a54e138c8e2dac886405b80b623c63238f5b035a3f4a021ce0911e228c40214e09934e06b435d4e078a7e1c4a36dc6db1c0b06b47994df983260c5401a419581320de40ca4df7830e46426f1cf53035a3f22634ce0709ca31a470444c5a0263d8c262900c95af11ec2cb8655048e44ba53cc6d321e9299eaf98a79074a2b5a0f0c1e104351d360d081af20111a5e356828f0d151846308909a88a3287c22881a10e990c961f09066863f0c947d1831f1f31016e02d8a670d2e29ba6efcddf09661a2a6ccc6ad0a8a12f20d4c1a703523d226bac3e1219135460d68f249a8f3d6c7e9841120352f167fa8fe30da63fb2308d0450c22421a5c1c071083129a66cc83a31789003e847904f217a3fb47bf80ef001d2986166917e94b3354494883e720cd23fe28588fe94a706940d08fbc934f3ccc7ad86d31ea5108e3238de308463e5a35dcfaf1fa61b4c7e4431d94ba0c745318a610d7629a2490c2972b4921de59b909a90bf1b34913432d85e20cb23abc111082221dca0e4499877a0eec9b48621061e17ac24c474d9f5e1b4c7e9469b9852423a320c3eb1f6917d67e481a12029126638389f90ca1114650f81a11f910fce51b827504b20fca226ca3d1f5d110eb2c83ba87e728dc13a8c5b1a5a5af43b0868f107217d45c1845d09320fcc97243319f5e06847fd42d38a8e14fc2a28c9d0e25016e533805b0c7e29b20efc33125e905ae1698c4680b729b45328a610e9a29ba003c5a10a9216840b585a1000e110c02d81df0f4e1cb40cc91c9284e0b9ca20944f0a8a1de43bb91e90dee4b7410d952b094a2da49b5846d0e8a4aea221c5a10f4e1d5c0ef87a728821cb402d885f089a11ec46286570d4614fc2a2877922c6183415b8442889b19041df81df00b6217c3d39441000e1a6c2a28779256e0adc228844c8d37077c02d885f0f4e510400391ed289e1de42dc82b71ab637da320c1df00b6217c3d38ba328821cb417c88c5289e15143bc8e13056e2ce4490444d94b229b45298a550d36299a221c36d25e9001e2d0800702d71d5c3d341079aea3c0c0d88fa4800f1524718805b02d6077c08385311ba6151c2a287a70ef21ddc5d194411766513c427844308da113432081b901ba0be411088c5045238b46fb89a7000d19063658765014a374c5b481c50e8a2ef2221c05b02d6374c3d39441289e213c0ef810717462ecc3bc85450a6212940dc80dd05f208844628df3045238b4320416b8886016c0ef8107a65a217c083816a90bf4cb436584e317f2124c06144438b4215243d384430eaf16e44da444380b65104a2787a70e5a077c5d185310a7e15142dc8c8b0eee0adcaac844302fe351caf382f90eae4adc59c44439bea55643658765037e070402880dd0f1e0f344d38713088613642a5880f1fbe41cc2ef8df8888706fc02880d9138e1c4c42f868a82d70a348ab80290885003e0b5800e9aeb06b40d78f2a995b06dc68b405b80b61682020c677008102a624780a89413) (q (ReplayFast.packedGroup 6 0x13c6ea40b5937a12cc5db84d7013e134448c837b0b021bec47b401382d2012c7d78f332136420447380f3035a11843f48bd909fa344c18d9025045a0d34822400d81f2125c8fb800d1eb63f4c47381ad0fca48fc05b400d81f205a402591f7095a384424b82371cfa055c7898fc108c21edc3da87ab102248fc42487e302a200340098015016a505c209827105de3e7c319918304263e820abc1690096239c0d687e902ae3d2a73ec23701f205a402591f7092e12b473e8f131f8211846ea4e7d846e03e40b488e71a261f94230923f1e9602de17980b69ca7423c84d80fb08ca1eac27e822d047240948229067066a0a74a774ddf9bbe394c7318e7d1ff539e6ac18103037d376e22886bb1cf203e46ed4e79978a155c47387e90fa605a40258a1f1a0e17f44d38e792b82361425c822514f2344c740c35508c2443273cce79211e3dc427993c29cf305a417a82f11a26267c27d8f7e9cc739ec7314e539faa394c73c4ddf9e2e3ccc7928169022a549c3f487d305ea0bc47898f5b1a26267c22d8efd1bbe3d32731c1152a4e1f9491f87d5092e560c2858103097e398a73ec16905ea0bc4179901b1f2e344c322845b1eca377c8074e7b822a549c3f2923f05e64e5a73cc7d50f821f343e280371fea3f8c11b943d05e23fac4cd8f611bbf13545db4d078aae287c6838bc502d204540a887e5247e377c9cb4d07978a05a402381151a0e054273bc04711ce341e27c8d069ceb0454a934e71891652ca736d25709492e565ca8bae83c7078c8c94a8994622a248734e6b88f6167c3988e429ccf3f446878ff29b2712fc24b85310aae107c9b686471b2539961a98c5a9cc739d47b84df9a6d637e43264e4380b6293c8ef4e319cea3e1270ec64d26d629cc6fcc24123bd37de3a387652d852546676801716f922d64a8909f116a2dea6f3c0ed03a109ee38b91b881ef03dc13d401181f600426b0c1911bf1060611e91c4808f03cc02340a7814e067208fc11f030134f634896c6912b059ca2d4491892222523e3c2470f8d14ae248852a88031adc9a0437d86fa10025afc20316bd05b60b6928694e31c649e6408b81e6022a4f0c74913c11c8e5388a5d14ca173c3914a6f9ac213b469e4a6380fe087a52aca6314e21724532472394ba29bc532872314a9377e179908e96d72dac34d41958e2646440ca4dd9970606622a5c4a50ad2138c02b854a93f302243ef89f88d2f565c34b4adf897e4db459c8adf1eb537460e29575024600d26e7c571037d36ee30f86410376343c6d8c3eb1fc9369e2dc95c09b27440cac090f89b072da4885424f812e03fc6c29319265a4584a1d824e83d7060c9cd83b503d5356698491f30cde016a6a2c67b0d0a139a6a1cb391a5d34fe7998faf08223fea686c4a50ade06fa683d23d0fa931a663481be995b059c68943fb87f6575c2c04c7d8e2e2d12634c1590ade5bcc2d549ad935a33b2612d4fb07d6191479e4c11836e301630f832520f52f667f188b71f5d2ede0818db494231d8c1d98a108ad312944178568976b1d1c3d24a119bee0672119ca1104652e8e2b881c497071d9c9a94b758ece0de44f3871296db239c01c87e50fd248fc17a82f307d641546e84b6996d22db457c85c915dd2db62e385cf16392da65948af10baa2c525a6cd370d920f4a53cd0f914f2420256fd3f91f092b5e7e08fc31fa23e242b184de8fff287c81c86ba8ffb1ff43ff4ac78ec6464404c828d07660672553d08f0986421a34bc69722ad2a668859457213122ce7448a4f26d6079c5c145f7916617da536ca41154e301251ec16f1bb1283e563966b1531281eab083629403360c9e88db11b7501e669f807883ef4fa40fb95c1265a122cb4f48b1a36246d433245ed8bda17ac34086792e0d080610088b0938f435c1f390b892133db40df48ff85e20bcc5db4607821638c217dc2fd05f602222e6c60716521734589460795be173430348c594de29c4536869126211e661a1836d068d0b5ea3e86d884531a3c34a8bd880f331f46a140078b421524003405b88f653943264043a47e25fa003c0072612016c02195b7266601e40dd8ce31ccd010e003805b118a364c003804300b64c240bf816100520b5c003804300b61e642d388c5263235f46568a1f0d7608a4ad98e588453001c02d88c500864c64984844f02fe058401782231c3a23fc2d38d7d00624edc11486ba91ff016c0bf800700861e640b08029195a169c98482d708a108a6114803902de073c63448c597e24cca3ccd2af2666374cb13467588f6481a16bcad710ea02fa02dc05b0086001c984876505ae4654380946b16d212d44da42d78086169c02d93e9000e4c2422780e505ad169e25a850a863b0c745a6859785e20cc218ecc250be90b5e0e78b7481cb30946868d0680b7001c5f880e51b26016a072c18528820d8a02dc00714b2010c07282d7284a001c02d8a0706390c7e3208fae863b0eec1dc829d0691016e5f883cd00b637a216bc0e5000e2fc40218765037e014498c8097138e1b2c24586972659067e2a3960a81cb010cae08043037e0b9ca00405bab6e4c62021c05b26661684003804300b64c2456b853117e205fc0b0802f044601e46e994410b52114c23b847328b21e649d781bb1b26369c70e86bb045228f450f405b8b42010c072800726122b5c2dc841f00b5) (ReplayFast.packedGroup 6 0x3f5c7ed845d12e907ae0d68f3c83c7187c0e4ce051f5d067e2ef81d0832b091c14e81de816f155c05b815782ae3f8c7998e631ff5055e6d883eb1e7a398c7ff40b78aae02da096c8e702a204547c5404383a213943fc82f5008503a617982f1184902de4278bb3016a4b042ef81d10fee1fe43f1923f063e239c7ea87871e2d02d67a98fed211e39ec80a40a981520c1436d400d8ade0032054ca6b14aa4b02050c1f70b7902464de958c8027299452e84f30d35003645a90f7220211547e890991eb2440480c804f069900060488c8b0142003428584bf2b06040c074854508ee50fc8fb8557002633e400040138122322c05080a9001a16fc3be87630a1612fcac1810301d215142a38477287e47dc2ab8e79038a0ddc096400d815202842a2859f0a4a151c2988c8b012211dca1f91f70aae125c20f80130a2629cc07480b50e9202dc0068f171fea3f8c7f48e4b1cb609e43ac8fd6801b11dc8fb800c819b2da473340b78e9233e4313862d0cf6078c70340b58122322c05085310b3e1514054841f00262edc53984b3092e14942a38477287e47dc2ab80b5016e15c40ad81b7170606743cb802b043e0b7c36880a51de637fc71c81ad16d102de23b943f23ee02da009c49708ee50fc8fb8557097e4db406686dd15be00042b78012819b125c23b943f23ee02d40da80b79a86004e72d800d801a004a05acd471aa22ce2054c0a11916024423b91f70152560c28580e9020612fc9b680b50a8a167ca1f86470aae0334478856f1a5d02d62a292b70b7d02a605085450a4a151c645809108ee50fc8fb8497083e02dc05a80a91bb21d1c3a48647116a4452054c09108ee47dca1f8c8b0142151c24b841f0b72151405b80b50b3e055c2b88cf9083e125c2988583032a23943138d510e4619ec0548e0682af024423b91f7287e322c05084970a8a02dc36e859f0aae055a0cac6471a8d055e23b8d511bbd02d625f936d016902de5db84d51b250286645809108ee50fc8fb85572642370c2d58515097e05fc25984ad014202dc63486dd038a0ddc2de87630ef604b6000856d09a607f205bc0911916370c23b93210a2a12b425984970b5605fc0c2816526da12fca1f91f70aae135c26a8b932c5e02dc6a885bd0ec613441bd9683021a396c10995270fd2216c56b84df035a3d2a05bcb39016d0286048847723ee50fc64593211b8616ac041806f030a05fc0508515095a125c9b684bf0b7a4adc05ac6470869028623b8515095a12cc24580a1016a26f496e870509a251a44d58de5181d028626b84ad0a5612cc24585bd0ec6134462380a128d226ac132852d006a0edc189812c816f426c7fa8fd301f22db2048c091016e151c2a28549032a067c2b88cf919162a640ad85250a62055cae084a503922e0cb0a41c98d7605bc50f84510ffe04444b08a311efd055e54c85310aae2ecc0ab81b501ca00020abcbb31c12269c35d816f0072287c42187570bbe055a0cfc0b70a9215142cf859d0a8e14c4048855719161aec5e2810f02ce239c68787e50fb204e418d84fd2b82155c35d8bc511ce1f8c3f4816700721144a00807f1afa2f14025927d046618cc53c4195816e152429285470a6202440cf857103922a640f595c10c1626f40ca460b8d7605bc50f84510ffe04444b08d5b1efd07ae0e489a7016e152435d819f0a6202445d98e09288605bc01c8cf9143e356c0ab87568393067c67c80b70a4a151c3bc91870f39067e05b85490a8a167c292859d0a8e0244645819f2b82376ca8289bd2d6e06542b68749094a384a0cfc0b7191613f45e2415782ae443205bc5bb0123155c645819f02fe36bc67c80b7033e05fc2d58453264202446458daf0d7600e421b8a9919f215c424b855702de16f43bd8ac708a207242ef8a79211e443487e80f903d502de2ce80b683d708dc1274091833e33e46458daf1532125c2ab8090833f322c5e2804b0aae182c0f5859d0b3e152435d816711ce343c3f487e3191612e453c85490d7600e42cf85250b3a155c05b84511ca615b404c80f9033e18cc11b8ef683d7322c5e2860b264212e4025855702d216f40f586bb0072239c3f487e314f2394c07c82f50c65182e6458bc50096155c4d380370c1614c42a385450a921aec0b388e701ea29e43f287e90fc61f6444a831b0c66089493e82328c673a043d5460b99162a644d38bc50aae341cad886bb1c12072445b85df0636423c9698c2889fb16742cf85490d763824687419f8a8e2e0c0cf44378a8a3a9a127c04f0f6a01ac424884d049d000606680011e66421c84084371ee103367ad910321f210dc7c240019c22394411b80cd000205bc7898fc11eba10de26f808d28ce032a000c0590f7200043d587d110ae032c26f8f7a819b01647e18f4d04263df40b780cc886b3d6c7e996cd1f090d360b782f50115093e1f89447086d084e7e181ad1e99055e11b86d321fa50f43e282f307c630a49cb90e70c16287a05bcdb70d7605bc01c8a99092e024425c84ab14f202dc8478aa72136421c07d85df086a583a05bc497153203e405b910d2206177c2618b84816f125c6db82370da63b9487e804f0b820fc43d587b5097e039442b8849049e361421b963b048a08fc4f540919b6e1aec0b789a71766382404880b7211e2a9c2ef87fc8123443488185df012102de11b86d321fa)))) (q (q (ReplayFast.packedGroup 6 0x2a405a8b6f0916071426a84d701ba453c18080d50b5502a6000847716de247424580b90f461e3c054830126b60eea05cc00108ee2474084818123be13a4175858301720382074c41f0c8e4c9c7fa8e312035038695183bf071602ea05cc00108ee2474084818123be02d45b7848b0b7a02e416684d509ae0c0406ad5850dfe0b8205cc0010cea107c25f8497037e5bac56f95b1017210d205dc04300ee2e545d78a49173901de3488076816b000423b8b6f123a15ac2b8817f0ade02d43b180d50e2651b44d7856b0ec615c4389848b0ade02ec35496c906020a241da83b309a228740e140d58e5a16aa05dc0a106020ecc05483d2816b02d405d800108ee2474ae887a302fe014c2b7865f16de12b46c985aa8177000423b891d016a57443d180530ade2dbc24581092d920c0414c8289016e1344000847716de2474245856f2d920c0414b829902fe014c4d982430ae253ac32f84bf092e12b46d78609086a2b7c05cc1cb1bc102de44e8ec11d5102d62b7800108ee2dbc48e848b01420c0405483d7000211dc48e8b6f091615bc0508301015215c42b581bb1a8a0f4c1ba87130a8e16f2054c76525461e4417040a1859a451a021c6b30d622e9a000cc8b0002010c3838477287e47dc002803d0aae028402f8ef51c9238dc2138461009605a4ab740a18002010c383847723ee001401e92f10cf21a042ab83591b5e51d424b8e951dea38dc76b80f9084e39440b7824e812317a42f58b392515010e000847b2a05010627c8a6e801b413415a82bb1ed50006645800d0002010402185470a8a0284048874902ad0246000800d0082010c2a385450142149423d91f7287e155c04840a1a802541403f82a1053a18349b540918a8e2e0c2a285310132125ca12819d2c16377408681231c56392c7728ecf01f2549c025816908ba1f943f4884923fe105c11285f126d5010e990960928022c9494786a50c1a1dec2de4041801a000423d943f0086151c2a2804108f638349f3864d1c2a1a9c4b240418086151c00085451ab2167c292800d08f650fc3a48b83008216fc3b1877d23221c4c0fe819d0cfe1b243638021013e142c08586072b5a0edc12683d303c62a22020c54508f650fc2dc804107720eec96a8e1c808716ec0068043137a000423d85ff010619543a481852c1250fc35285bd0ef602449938199014a3a2c36480a8808716ec000847b0bfe020c32a93090e9205fc03796092642003435285bd0ec61dec8c880430d4a14f40ce89e506f645e4a32925080871d241bb8b4c802719cc34284bc801b322c000800d0026010c2a285250a8e11ec8fb80b7014216fc3b1877d1c1a18343a481950e250286a158df916d5010e00985450b3e14942a3800108f600348fb80b7287e0e2c2ab85b90976055c3a48043093209c414e80bb01723a244f68a4f1c86038432b942b001e37c46be8225109e08240fb87ab0fc604b44738640802716ec000847b0bfe020c32a800d016e50fc05091f7030a4c8425d84ab0b7a1d8c34b86190d921b1c18e8012814722d4779404399f237dc9a693e901ca22d45bd8b7916ee2dcc3598739112d00360008495000202dc074800d08f650fc02085450aae028c942884f1766384405a816b1c1e258c02140a3800202dc074800d08f650fc02085450a4a151c2b88cf90146383432686a70931028e2cf852508f62dac8ef8991094a035452740418a8a167c292854708f616e4020945902ae25e43a484991b321ab43038685014612344e682d282af1934352805a801b03a4292800108f600340ab85150a165a8c43a41579c3a167c2ab8e8902ae0cd47bc400d800203a42cf8547016e15c467c800d0426142c6a296c0801b151c6fb8e1d0a8a11eca1f84970d4a00342848e6a81d302dc00080e9037a16ea0f7cced002e34ca0b5c0b509f205aa0dec47b0bfe05fc0c28165287e125c2ab895102d608cc71f416b84ca36c40258bb3016a13ec17982f507d644ac79e40e9800211ec2ff80830caa1d240bf9609264202dc6e19583275a477c36386a501d21604384816b22f103a66e193212b06000423d85ff0106195436393ad19b502de000847b287e18c41c580b723ee03a429885470a4a15140f782792b8216fc0de8d7d1b9e343402c87630efa38341df8713061606541ba860d2782195c03f822504820314ada916b222e1abc1ae800f109e0fca13cc5450b3e14942a3847b0b7212ec02d874909320a7405d80b91d12390c32b80710e9207040df958527d611144fc83b883df00042b880b701d2151413c815b19f2014c2cf852508f647dca1f81ef2b8212940728e330bea08cc65841ef8a8a11ec2dc84ab0932100c14e80bb051e02e445989f908320c541dc40e988f64c842ff85bb010605fc25d84ab0caa16f43b186970d921b1c60540b7816e03a4000849508f650fc2cf81bf03de4a146dd431f9d124daa132cfe31ff63ccc1328fae816f16ec000847b0bfe03a40c2943f092e4a1405b42659cee423a074c0010ae205fc2ff843704f211ec0f780e90376187a074c0010ae205fc2ff843704f211ec0f7943f250a03a20f7d43f1c9e14c40f782651ff642647998faf1c06044481c875712c2084ca7d4279a856517c19a832b132a19cc9b742658a62125c69f42338bbe293457e421f81260042109c1032b0507de7c48fe51fd2) (ReplayFast.packedGroup 6 0x312a06dc05100ae129205dc3cd0f2d02deabe883d2cc102a60e28377037d02461e096bc8087372445240018002010c04880a9030e06f42ce8779030e0c0483487010e1e476ca1f83b72c020d22054c6790f4e47ca048c5e90bd61e949458de103960242021c001008606542dc89210ef202a43b1859d0a4a1cb43be854501c202ec9b68549256e02dc07d8e110b3e14c425f810b02d6014408082c50592290c06e80db2af222741128639025a065c915810d109e37cc8ff87ab0fba215c56b88f1026d05ae252856d03bd042e05d800100861d8c0ca859d0a4a1cb43be854501c24db495b85b912421de42a480a906020ecc0858199025b108c0f1410b832a167c000804306020ecc2dc89210ef202a43b1859d0a4a1cb43be854501c202ec9b68549256e4a8c096856d0ae212949ec810b02d6350a096c1950002010c18083b301761d8c2ce85250e5a1df42a280e126da1de495192b70b7224842a480a9025a2d0c06c9585142206ec0f5412da54604b20f5c1e31c7e08cc6228de1078e402a0f1c5311672351c72e80b683bf1b3c2b484a50a96138c02b844705f62c7c1db83751219065605d80430ec600040de819528d216ea096c3d31cd903a60f58fb48177010c05d872d0b3e14942ce8763015200043be85b90ef215242a2892101c24adc074874725621e5c4dc8e1b06020ed49018e47025a38fc54b8e651c8904b69848a3116723d442be90131f8e03cc72c40e9808602ec2a280010ec61674292872d0efa038495b85b9124215243bc80a905d603a454b80411a5a1acc39c863f28521c641f0868f284103a68858de316d1038612586750f961d2430687130522077a05dc04300021de40ca92b1008600040de83b525a64e6c14883b3052e1de43be877b01520bac05d80e1235610a407490f51f9242f481a910d0be6378c1918aa281d32a5c02082750a6634b2070c47b0bfe19d43e5817f0e920fec30640bb800206f40ca82af00860ed49cd829107660a5c99087790efa1dec3b180a903ee46ac07080bb033203a4096928d2aed04b60f1823312a103863a489ad016e13cc0708ab081770004021877b0efa06f43bc8195076a4b4c9cd83b3052e1d8c05482092aea02ec0ab82d12aee07f425481c1025a26b2104c0430ef61de400082970efa1d8c05482cd01720b3c69b84a9037e03a410b8053025b056c0b5812c83ef092c23d86750f960c1c30684a9170d03a671f8d82817707140e195750ad62dd452240b7a21a3d4c7e481ad1671028e49893f71335010e00085bd0b3e16740218a4304860144080889d0176028c48f82fb2b622592051c0a3000216f42cf859d0086390402880e90f4e02ec10484d909b602dc16281f684131e9c2a28d930b7d010e05185bd0f4e4a8c00080bb01520bac25284470cea010c1049115221a242c2ef827b19d9082600084a5088e19d4323841f0b7d03a605187a72546000405d93b9014616f43d38001017612fc0548557094a15bc223867501d216fa05bc10100a2122418080b705c1080622080348177028c0548001017639b406e80d9229e122418080bd0b5616fc2458d988177000405180a90176082408080dd057a06ec8c28181229e1224180824b23be093c10087a7287e350c66b8233188a378480d424f8002082405180dd0329082600080a301521294686805708da15b496d8e0106ee082495185bd0b3e0bec1e9420982261e8c3c887650a9502ee14b931507920eea051c5bd0b3e1674000824f01460144530932324120822051c24f000216f43d3838b01465bac05d8797116a23147ac81ad019b15247e840bb86ee45c48f983d48147093c2de87a70b3a0e2c0518797116a406446281a1287e3f42051c5bf049e00042de87a70b3e167405485570176041414b94ed2dc64c546f583bd005a092c95896a10226112c05180e501d102ee05d91f30b3e167429885490a8e028c06688b51c7e08cc7c1901912923f42127c0010b7a167c2ce824f00a20404521889d0486099415e8d712da60bec1dd896503224fc2132c0010b7a167c2ce824f015216fc991810100a2099422182971b320bec13cc48f01c5099608082cd06024c5414480e2849f000413280a90b7a1e9c2df96eb0a4a09e4089824f174607145c1815b07760674144c48f1b31093eb7580bb0b3e167470083770532366434296830046093a13cc1f107724b6c1bc8ba305a509960df8dcf0386014c2df85bd0f4e167c2ce80a90002093c3b3837507924c54169424f87760a5c17d80bb23e60f4a10bc1bf0ade03946584209a2fe07de17d844283c722d48858f831eb228f47e841bd8c9e4c8490885aa814715c405196c08083010453784f31a6106568a784890b5505ae0708de282af42f41f090e6825b2bf4148827100260b844e481d30bbe3f4486382172075042e1e38de121d503862ef80d59fa206b47ac40bba8b215142de40a9800211dc48e8b6f091602a405a8477199502e616182cf0d1502d6327969f229d02a605c800108ee247405495d10f4602d45b7848b02120e2c05d84d509ae2e4c070867501aa16acac286ff0a8212bc6c940d58c9e0b84aa586471ded02ee23b891d2ba22dbc24580d5021213a405d40e18e92477ca7582c9060d02ee02187a305d6160c05d807712e22e5444e83e1218d035622386c709cd02e60008477123a)) (q (ReplayFast.packedGroup 6 0xdbe0c5836f2c310ad666c818b06e1007e6758cef097633b4066801f079a271415a43ab99da18c431b8de11456107215ac6910e2e0ad420695db1806103a15ac2b5075512ee066801f079a584a24acb970b7d007e67780cd003e0f3c5768ceb138a33b4b0986910e2e103e3b682b5920a230c207401f819a2bb46488ceb19da1c5c348876d120a23f445091bd228a007c66c86f103163064b0c83bf05f233a415a89a8881f33342078cb0856b0ad45a7440f91f233a200fccd90316103c3b98c350cd6007a207c2590ee6062c66c440d98d631c4b7d8c6087531adc3588c3a86571c7431b8559199903360668ab885a753a44c940cd819a33c2147c48723425b6a066c0cd199908f61a9871d2a9103360668cea8337122c5dd40cd935a03342dc86b319465c0466c40cd999a1d0416980cd1b8a32e4600869f075a369428e8dc916a90336066819b061e0b4c601828f2a4a06242df84950792099c20691a9091649b48f5823d2abd0a3e16986b3180633bc3a0860d0ba6225a0cdcccd05a62f2c0668741075233ac14786b303350a3e1478cef0d661a441958783234e18b2195c6b3081a28e4520832b091646a448291eb05d656fa1d4cbcb19de18641d485d319b10b4e06680bd05a6576caee83af077e0f240c481b70f46186414791af121e1eb42078d8d2656363a207c34d074e31043c58da8869b437c7f3855d21c10b4e666888119d60a3c066876705a627a414788810d66066ca34840d0f06243c3d6862d19dd066e0cd8cd885a7186466c85d3112e33ba0cdc5d3112e0b4a066c0cd033635fc68d42098d261a32066c19b019a34a41048d210e8234943598783121e47342dc8632833733c41c88cd9199a49ec0cd431fa5aa1544631431d8ec2199a173cc39186a30b40c58bee819b33c40668cec817b02f40038cea842f49ec67840cd99de0c7c66c40bd957202f42d080cd0716085c2dc872d05ce152418e4335834a06bc7ca40cd842e0332160ca53200d03362d080bd0f4a15042d085b9136a1d8c17394410a921df42ce840d0bda0b0406686cf2b690c7615b95c10c1205fc0df4217817a0b9c2d087a50b7250042ff80cd8b421e942dc89b505ce510467685450a9219cc0669117061215a2066cd9b14720d4c79e8fb5132e42d205ecced017a2ca45848b271a922c5205ec0bd019a085c44095dd1805085e066838b017a5104440944f2b621bda066c21705ce16843ce80bd019a1034a2085bf0a92122c16091eb09662eea160c34d060e165c19a421799da0624160879d017a16fc1a6924b19da1c5c5a28903112610342458cc713ce1d9c2d082e70b06085c6858867051a12ec8f5826122f20cd48f7840e842f160c2df85470a7e15243298b830e6e1d44a5d8631083e280205ec21701790b06160831d1b1e12546e2431d8e721c5c9c0912511fa22b488c968b1b490b066c88dcb1b564e0428e949c842f33b467787170736085a05ec79d19da1684a2085bf0a9202f418e86470a8216741dd834d24960824898936b140218fc2fc82c11dea3bdc2c5431d8f3a33b40c4831d08ee47dc2ff924b19b233c418fcd4919990c7605e85bf09161e7467685a105ce51048f584fd060e0c7c18e8a9907760ee423d91310cad0c7e10483350782492c10483350e2e182a05ec5a10a9216fc3ce82e7288210342998db501aa0c742ce8099017a4a3c18f8a988ce715246f1437186e2306232ac30b012119367df81a12011191e5f083b90a8119063bc82b686f336240d083788c730ecc9cc46339a42344494e8d228c331acc9bd43a98e82186448787ad0c5a31dc1d48c008c5b387c44b8c708c335bf4675460d987232ac5fe44958e821accb448783092a36a2305c2590edd18263b185b9017e0314ae08029030e24247264607820a16e4a0045ffab6203522cfc97d219d167652690188a97152c514458ba8d20cd2066c7a320320684066456981aa15a40e4457d835e3f422b4ca6d05e60d322a5c1b1035e3c3a2a0c74d0a923efa27ecb231b1a371c1a684fc8a6710346c68dc71b8a3694b498741112d14261c88d2481a3464c06844fd9a4a369489e8c3c89f71cb49b844af93963882254c72d0efd12661e390ce892b1a449ca43fb87f642941f5907288a300e49928968888f08ac11a904488871be43868dc1000910fe0028405193910d61a98b62884f38ec63d82a28807021c0418402884b1c3c79f834a884734742c48d18882f0e3caad440393824aea1fdc3e907ce418a1f9c4b50f4251321eac1092b410dee61f907707ba41ea1bcc3791ff20f9c7fb437987d2597a1bac375219a0f84851437587ba0f9c8564359811a10921a6ccb91b8d0cd656d8c4286570ea48c6431d8f3a438218ac55b08b2166217dc11d00690b8692393c285a75c0469d42cf97ca28bc60042cd8b0a2c42162cb030b122bea161ca810b1229ea0cad4ef169249b20b5ca3103290106020816a857b1a2cacb8d0085771ce4a3f8752851f1d0466642898b16198a13dc0411b8d09d65f18a6684cb0214b65424f84be00d2119c1f906d5085e6908d2910fe348a104c43f1a5107de08196d083d707d494541e3a65a030c6b9809d09c5004e009945903f9077e80c8f59034e3f420ded5c1013237420caca3315c505ae6a584eb1ad104b665885d519b1042e39c83c3061a5abc89040e186a6) (q (ReplayFast.packedGroup 6 0x104664812c8447103c84742218442088c0418a9c89a7134c36846478df61c24381870d0a4a462a309c28d2b1e4c8417b440fa10e3dc48408c991ff5052620785b90291052e082814a872f184c1cb414b81ae56d20a4c14b029201f4aff463398aa173c070462d86e231542e487688c33127c64246138a4a184a196c55102920cb40a54559a1aa17742ac46099ac22742303c8e91a05080606d8201094916d637a86fb0af505b6025816c8b330dc407085d518a903860708cb68877040c21d44ff8132455ca8285b926410c6618c8e2e866b0cd48024279806600bc2258085028509a613482790979016e02d87a489c7118c27f92330b310e7e80081a11f6d0de649d8bcc83c737bc0f1433583463d0a0f1c1e31f7109ee12f852c8083010413d4319834a06bc7c941e3835a3d020adc4eb21aa177486b4133873e16d202dc05b03c6182202dc5b10eca1d1c09992a10a4a1e9c3968a1703c657441cb815b0ef21ddc0db8a450af62344978805b1c7a3ada160c3350581078e2d8874702664a843d383190e8e184c1ae86cb0eca1de43bb877506f207f42f4870d03c50de63bc87470c310c663d3872d0b621494099835d0e8e4a843b28779072e18b40ad41e3830e291c711415b8b721ddc3bc872d0b6214943a3813325421b2cb3687650c82181c51d81e32b82061c0df84e30e26056c18c9430826704cc1bc860983960ea65ac8cec86f316c43a38525072e0de43c883cd0f4e0d7439681330b6259b43a387650ef21ddc2dc850b0c120ea432081b703fa561446882731dbd0ea6304850b0c0e37d21bcc7a706ba04cc3bc85b90a1618246eb41338f4e1de43bb87750c8e04cc1e687910b621d1c1ae8765073e18cc74d81fc8267191c3d387790b621d1c1bc86130cae06d41ae839f0c660ea47d890a51ee6219c0998dd70396131c6a6465785f259b43a3925101024c846d046478f4e1de42d8874706f21866309835d073e1864319c35329e10de62d885250e8e0de41cbc1411c2e15ea1bcc7a70ef21cb42d8852506ba1d1c3b28397079a0de4316ca45222617a40c3820b1c450de61cb87910f4e16e43bb87790b620d74b3687650c820de4303c301020a061cada43978f4e0d741cb85b90a161de41cf8dd7152e0d4c84e83a907c6181c82c43978b621d1c1cb461d88c6017230ccffd03423ec2309c14b02924e6c9a4459988c61662304c60918b9183623585128c170e44534460998b6317a06bc10501ae51321cbc1c31a6a0e5a0d3cfb51ffe069c79e45ff830a168a2fcc353217d17de1e08c27183d17b65dc8cde8b6f0d4c66945b587220e9c62c45b18396007a1c0c3b30701066e354819a8b2f172c27996ac8b17142c86b456989e621522acc5e121ad14fe175865885df0bbc03b4533879a4a84382967c8a133ac43bc8eea89fb551c7a144bb8e2e531a20ec68f0bed103e06196dd018910360d281b11e31100632d8be687570bb45fb43a9a3b23cd21cbc1c1028219021c1c39f07462f0a1c0d69f29d2272a1b8cc5106a63382196c0292ae10b9636482e4865709541428815237a45146c3431d8c7e2f1a18bd2e12c3508260c58485072e1b8410442cf9e92068c80441818302092cafe42bfa29e197a15ac7030aa9029e0df811d014d0a3e12c83c1065908f635886372c72184c107842b0c39082637686e70dde0c742da409190720242066c3912c4502f655c801f819a007c10483cd017a08f495082f90e0a1c0cb3e828f235247b432795c32c790a3eb3e8ced002e315c180828f0762462418b94e9070619dc1368189197e315c2dc8ceb199a0ea41d596770dae23548e68cd90a3a56e4651428f99da005c1ae966320c6333465f90610aba156c7ee905d29ea456c15f423d99da033400f8209079a0ad4a6b8e8b24422fc400b823d0b7232fa11ec23d1b1a369461e8d5f1b7a300469c875f0d7a5b6c2f382532bc2226a11ec50b0602315c1d4967706e23a5c749908f070228dc167873d04a60a3c11e42b5819a007c1048a9b19da005c65f82b5019a007c195820887030ea43af8d8b1aa630d41c08bf4847b2fa46ae8c610d2a08f21c0c4870bce53fa1b8cd811b4a368c39e863708190cae1e687770ef216e418b94e919b2100419595db2312315c1368ceb075259dc1d586d711aa47341b8432b99d60ea467683cd19b2598c5c794e9062e15fc19587050dca0e0498d826d18ae59dc1d59420880333b433f86af23120e04185832b99d61d7c674837118a60cac44c42b5819a2f24104cccd192233ac00f8209080233b467485e70ec22e3c3588637056a336428e840f019a207438083cf003e33b400b8765197e314c20e8bd70b620b9a15ac391002e336465f82b50a3a20ec8e996a905cd1076355969f28d209741da849324da45549334401999a32441048cd919da33a4675818b0a3a32c42e884870801103e38e94a0880316dc92988f884133334066801f0e8a082440e8cd90a3a324466c839103160ad441d91d32b7233b400b8cbf05cf16e46514209819a007c3a286c505ce0f3c676820919b2174465842e785f20332104c0170412336428e8c91056a100441d91d305cd10366d28d5717fa31c435a869505e61c7439a42098a120e4468d8d150b7218cc6888209113510060c583c104b2588c88e88390cba121c6af82f108010dc666696db1961) (ReplayFast.packedGroup 6 0x89e3d3822684ef543c1ab870f086a0d1c71186830ce20a9421688d11d223bbc75b8edf1cde38d413b85df035e29f21abc4352a1e089c1ab8dcd04150d5e21a950f0d061c3c33882a5069610b422583871b2e51747778eb71dbe177c9cf83568897026426c44359916089ea8781eb044e359c6ce4227886a089a0f5c1eb1de2177c771405f9d6e3a947378e351cbe017c225823108a10f4e0c3921684fb388ca2e8a751d6e39bc13e8dfa84171c3c2f485ef07a6082a24ad3a7092906b60d68d9c87a70f4c1a34495800a3acc7138e551c1614dc4a440f7800a3b7c07b8dfa80f310fc00284050bd217ac8df84951d6e01e46a044d98d0636e49d88900895309249e24495800a39a42f98eb6845b125411c822d1ce51256752822b1cfd112e0b781751c4910d638686f91475103e51383e9000a17a46f68e69144a3ada1e9c005080a19c42f782451ad90ee6aaa9558827314dc09c4227844e061c2164379900621242cd432b87320caa1b4c07300da145215ec29f05790d56676801716fd06b671b81a1035a3984b758dfc866b17dc510421b8f522e3410d4305860a2d1a196c4850ac90bee9c6889485b334045c6826e85a315242d042cf8aa212b42e141298e1604a4b4142b5888e31e214cc40d2b3509e621a8b5284432d8c2c48b5a83e3308460a85891831079e2359454825b19343a6812c83bf161466941bd9a06367c6bd41a7834e06940d78f8a834f18947d2413380fe020ca9040e98002001a070c3350362069479040d585320b3a05dc6f5056902d64e78388810b31cc0c9803480b71ce4a518754801f0d7402d85b1016a4a8c00780bb010a545406a8279140a563c30996750ed2315c83340d58266016c2d881b70172195ca8284ff0b6a4a92042c0bb00b616c405a92a3001e04cc2dc950504f214943b1814129c245cc08e96a30af215ec041806f08821c1438080850a7a0714b1e819d006a136c26c822104d61a2c0f386a30419021603e80850b7206e405c84a90a2a31b205cc377076d02d602d85b101aa1e5c0078133016a038405c8a05180903860a086472a2a052429885b9034d02d602d85b10f2e07040a080b481ab010405d81b7001e04cc02d85b10a6214942dc9505034e035407080e8834f155ca7091730af215ec042816504ca1d2417b844b0c361da41f78f3d217a430c85a849f0c9502ee007813300b616c40d380b51aa202ec0f841a780b616c40078133028205240df829903be0e5c70b865f0ed21c143a482f70af20edca928368817303542cc80e8801f003c02040b580b64a04316859c801f04cc02d85b9001e3a2c2d88797016a02e40d38629222606f413c41a780b616c43cb81330386369c0d340b9aaea05042a881c10a7a14ac88982fa816b003caba805b02663a2c35584a90b72301416c892101c219cc0ef81410c52444c08e8a86814f00e401e8fc0801f04cc355805b0b62003c05d83b326ce4dcc13082d10952209c0db85b5172616ec99d932109561f0c05380b514b1029e16c8a590b3219ca007c133030e1d8c02d85b1001e4a8c9ec83d32d3e51a412e85bb0d9e016c2d892a302661d8c292872d142e0b64053862d250219cc074911305c6298ca0040a78282029a007c133030e003c05c804081c303841b842d9a18e072c3b440e18ed2171c07040b98b62016c3a381330ec614942dc872d148a0e5c28592810b3a17d42ef8768801f003c020c1cb1359003e1e9825d00b604cc0c386ab0ec616e419681b70c5206e4409868b01720b6428592c10082003a196c05b065a050494085990b390cb6099805b037e44e46d392c10c5a077a168c6570952545214cc1a503623c920f8c3b70c16052432641df9ffe068c79e41338266199c1de82970b62016c1dc80bb03be0504339862d01a904ce2d8805b03be04cc05d814103e20a643354133826607c60ef81410cce016c339864d0ca61da4433840e83bf077c333805b0b6207c41dc83bd01760a5c13cc0d50c5a03a20f8c1df109e199c02d85b10aae07c495186730cae41040828279053318b42be42798cae19347f38fbf205a219c592804b11ce08c486c90d10fd209a607d835483e3077c333805b0b6209a405d867303e22204319857c84d3077c333813303e3016c2d885570ce6195c3268fe71f7e4104082886711ce40b493a8299081e43643f48c6109e213d4a1641df8b62199c0ef81f107720ef4054810104d209e41e4963c84f304040288e17072e09a42bc87010e920b442af82790929077e2d8805b03be4a8c32396a31c2e0e5c2bc865f0e0a1c04099837911024c6c17b85bf0792134c8ee41df8b62199c02d8e17072e1c1432f813306f2220498d82f7079250da0d3c05b03be18b40d342998cae3efc3268fe711ce500459288670fd2125c868840f21b2217422e80fb0a0909a614c82971c2e0e5c2bc87010e922d0c1b4832d04d216fa32fc65f215119ce335928101d25bac854466b835e3ed2333c67300b619ac333467380b616c4339874701760ee409983970c9919ce02d867318aa1da41b885c9258119ce02d85b10aae3ffc0d181a11e7a3ed403081411c2e42f47f282f7141a430a335d2db1809199e02d8a588cbf438486f85dd0ed11976433865680eb121c03a46579cae194a207c657035e103c870465794963f42207c5df21b104b60d28f968083))))) (q (q (q (ReplayFast.packedGroup 6 0x3fec31695d70aa214c4226462da13640948408d2b04e20312310d067048a093400e909b0c4212e459b4621a0ce093400e82ff048a409401d807f010e020c4e09045009a119484780fb044a119c3da88032ac60c6c00784e50c27177c84c446782d205dc0b78fe3212a25dc7d74465803a021c8fb42ffa1361194230908f268e420200ed06702e6007484c41739e66072494181b12b3241da00ed0671e6603cc1229025007601fc043808313824114026824d213608942339095003a1194230845b211e42044289086803b0894833824d213601fc0438083138241140268245204a00ec79980f308ce42540b9860b077e47fc3da87dd0fea48fc00e8ffb036e56c47f18cad1f5d00767999067011e4e5c00e80671f5e044417f92630319182e0b4817702de184c7f141739e6603cc1229025007601fc0438083138241140ea804d049a426c112907b02e63dc43108fe3036a42647fd928308ce4254319862d02de182a319c46508c2116c8479081210e13541fb856f2b8d18b60b98f7101e6411402687ab011613943df84970bbe0854847840b0c21119e0bb84670bba1392310c24d048a409479980f3213605a431090952ad21fa4312c1530aba4262310c1691e6603cc126909b00fe021c04189c1208a091411286211f5e07246874621a04a00ec0268917210211848ff87b50fd2200c9e38d2b1ff6566400e4613a12a182e6d78fae82e703cc822808d2b221f44406947282733ebc229847708e211ac84a90812dce421c0b983f10992156c21988590fb204dc09c831b001d0b8607682e11bcd019611c8064843f05bc0d0821e8bef1f0c84345f5ab623fea2f9cc332b563dc424b95c0886b10d4b0a45efab823dc229ac7f70ff21f8c3ec88e70a6a034a2f5ce9911c6100c0e445e982d205bc7f188e31f5d174e2018f708ba3178485f44178bbe177485b41ad87460e7449d8aaa835706ac20b89148143023402480f3006e0284272414b814a065a06bc14b01ae06b217dc2fb11cd12ee25d89a08b83014c94445b78a4a1cb426c44dd89ce301c26e45b5879a003c2da801e81230e4c12c84c10dc21b944c680908b6b1d1c4ef45af8d9616b405e42438bc622ac45388a1239a16bcb0b4195832a53bc121914c89d71c5c39c8b6688031c9c62b840109d62fac1768c2e8b630e44510459d8d6a231a2cdc17f086d093e131824e85c7027c1714431800e2d82030c43100c11666089944a8afb272c6df8034851f03c4024828e85df1adc17745738cb63554200456586c61bda195c2f30655128e34984a28a7b446c3dd44a3815e27c4a4d84a28a6f197409641298baa2ac2002c0050251035e00280d6829700140a543f3800a0fca295c00518f508ce00282328027001400942bd800a0af2282c0050d2d140600295b489ff00145de429f800a0a7a0fec00503f913d60028b9685ab001416a41db800a076a278c0052d05138600289d8850f001414344d9800a26e21b5c00506d51346002960a895300148ee40a5800a029224ac005137d11be0029468867b001419e4451800a1882225c0052b2d110e00284d0887f0014abb4435800a464219dc005067510960028572881f00149b74135800a04d2201c00528d50f4e002944886fb00141be43b9800a1a2a1d4c0050e250e5e1e4862f2352576c87f40b582260c3c05a437991d614021acc3c515090d5e39c8ac086ab00143b2878f17410216a748084862f4ed496642d1862e0ade39d822c84fb1bf4382839724fd09ce2e98ab4845b1ac4b4642278e9252544ee94a481870314ad2807f018507d61e18aac81a3001415b83190582052c36981a68187570406180c505be00ac06841efa3c62af20f5c6b30d7e2bd20d6c29b2b49068e2db8c4e830301fc0c04187849a100a013c02d004d05760d193f881d703ac1ac410b871a042a0a4c60b101d017e35b805e81ef00f42e040a18092320a03cc69316e100260bb895a800700240014027804e27ba030c5d117e5017e1e09198800b01840f580050e0219e4340870f00be06b40c38f3f00f20f4c1a2839702ba0c043d28dad01421e6a03cc1eb035a061c79f80612a1e07bc002870f1dce089c6328345029248bc1168ced002e01e40fa8dfb036203da113c1eb2aa20012030c1eb000a12a4a8781ef044e1de403042278f4e0186a8c806119d9082e04396d683d706b402f8779030e082c21681ea80bf543c02f420b83de543c77381f51d225514a8781ef1dce07d4a8f81ac83df0014380870d05a250fc2368daf0b0107aea87800507721a0c33882a90bd2103a0d6d50f0f4e017e00281eb01fa3bc477a8eed0bba07d2002c20b00be001421a8b21044e061c79f842504fa061c2128f3f0bd217ac1e986f308863b9c1aa8ead0751001600284050e0219e4340870d0bd647ec27091c108863b9c21f846f19da005c6bc81ef0aee137488f8d6b08623532030cef10bba3bb202fc20b0bd217bc9a581ad2a1e1c3c1a58005080a17ac0308a05085a4cb46cb933d04e6388c5518aa51552248c31a805e84e7365c341870f070e092493e880f092901860c3806104e50a961bc87b484e71e9c0f541ad84160a5c216932d105e09cc64581ac84e71c0438691fb04e6110c773857704ef33b400b80bd16f9082e34185e90ce2543c21a82770552082c2074277aa1e10d413b820b030e) (ReplayFast.packedGroup 6 0x176203fc05d1ff601247f19099036e031c6d781c910ce423c2ef84c7003e39b46584049801e044c02e8ffb01da031c74c814d0092419c0b9809910ce423c03f90952b623ebc0d79077213202a461985df09a2421c2b6801e80ff01747fd804920ce05cc433908f02d2003c08980030bc2118c00f855701ce222c3f188e71f5e4594acc8bfb246d01260b4800f00ba3fec076804900fe56c484a8087211e219c79981b120ee0cfc81289bb01161fa40a981cb0aae007a045d42d2a8611648408795210d021e0b485e108c6007c2ab808382a64954073407f80ba3fec1a78169001e0c6c7d781c90072358c43387e50fd2423c3ec87d3112a14c4041807f0569020e024821d014207cc84395d7210101fe02e8ffb0392219c847800f0006086c1578c81213101760638189037e021ca9b805d010e03b42989099023605ec2a48551212a42040b085dd08be155c287405d810e046c076804900fe022ca9b808327e2154481290670a62007c84a8175210200ec118855708be0172043c1891f5e0cc40b78111010e258484c4087816e3f8c7d7811102de062419880ed207214c404393c30f9a1fdc84c81d1043e1774847909502725372043cfaf02de062419890390a6202dc7f180ed010e074484c821f099217748479087212a11ac0bf8804810f3ebc0b78189066258b40638087077e070a043c1890662024c7d781110fee1fbc0c78487010e063412c87f9247e1b0c25f8e971d26426410f84c9211e421c0f38f330faa4e5c350919f072902de05b87f70fc6007205bcfaf022205bc0c48331010e024c07681d1018a1f443f980cb031a063c00e87e50fb240e405b962c818b1f9c00e4087810e062406381be815709c414e93971e65022e00781a5066e41da043c99f0f9a1fdc74c808729ea42642ab808b20ce047c055909502ee17746f3896d034a41da055c11b028e049c7b683a88117022c6d7909481171f343fb81750fa2223c0c485dd1bce039c941845308c647dc847408783120cc44cf8faf02de1f443ed90390a62250c84c821f0bba423c84a847729b9020e6d78ff1213101fe0c4800f0662069419f9076803b05a49e3401188ee11cc236822280070bfc03f8faf003a000c84a817900223fec0db81b91fc642647b8855d0bba03b409888e7211e1f8c43387f70392074203fc003212a00447fd822501060bfc0db81b91fc642647b8855d0bba50142a880ed0a62420422f816c800700447fd8083010e56c47d780031fc616a42d58d0f0aae14c4007802d86360bea001c0111ff6000c09189a28023022c01684b5018a3dc402c801d02ea022c0168189044a01fc8479439017a02ac2ab801122ae0cc401484b901424fc407a40ab818a3dc402c801d02ea022c0168189044a02f42ab8011001e0cc425c80a1222e02ac07ac891212a41f407340118126004484c40c5803a022c0168003069e01fc74c932d0d5a12ac062931909b6141452c40c5803a0d3c74c83d305ba3012050c4b50972423c1349080811700b424b8189003a0d3c799808f01164a0c0ba87d508fa1f143e087e70fde30140dd8fe321320454a9385c5031d022e7b880591e6600b424b8003003a089403f817502ba11f404584bf09de1834847402d8312000c00e822500fe021c07a80591ee205d4076802d0a1a347c25f8f332506572c84c803705c21f443e785dd0f724254a1f8132805b03b40ba8189044a020c03f8087211e05c405080bf005a00a425f93c30fa21ee401c803d1f5e051484040a19e664a0c050402da11e05d404980c5017e00b42248557049a3f8c2b79099212a0bdca07924901cd093607681152a4e1fa41f3942d20ee0a74812417188ba118c8408831212903d6001840b211e007411286132b820624941817508163ccc07a8037211e11f449b84e509ee2c8a099c8511f5e4204088840881ef013c112807f010e47fc22b8515211d01362b19098800709347fd804d210e00741a78225010601fc04380031e664a0c0998f7102e2423c22b834101ee3f8a0b8c08700fe013428a413381e600dc0ba81710266423a0b8c457014104ce027850d097e4f0c3e887b90f921132001c01d02ea01348438225010e47dcae085bf211e3dc409984571856000a099c04d210e013c00e822500fe021c06291f72b8216ec88b908f1afa14c4007813308ae05c47d7424d849a0134843807f28020d6a226c455212a104e21b908086b73ccc84c80f3006e3f8c00e82250ac60bfc0dc8f710992572c3e887e70f92239c84a95b11f5d0bfe00e834f1809093600e834f182103de0dd8c04809b01347998497210e013c00e82250106021c0ba80f301ee423c256908108aa261404585311ff650142d596e681ef03cc01b9087009e115c12686131891013624b9087003a12d425c908f210205d407d80f70099093684380f789864262026c04f08ba00f411287ab10ae2614041808706b6312407b8d64803b020c03f808720ce2704122824d208a409484d81d5003a0bfc232908f089a421c02684970972420443b83f10826214c425881110ae4ffca0682af097e4c64615404da11e093417f8245204a01fc043808313824114112807f28023fec30580fb007601343d587cd0c0617ba226d06708ca423c07d824d003a0bfc1229025007601fc043808313824114026822508ce1ed440186212802)) (q (ReplayFast.packedGroup 6 0x14c40268011034a4a0c1988403273641dc9f88059067e019ca1f8029204a419c040845308e611ec05f9157007608c4840909b092e09c41524011809214c40c48015212a000c2f48047003606140348fe3022a16842d584372a76155c23b9081210e00440a8908f07e24fa43f484bf10b6573a00dc0490a62006c0348fe28037419c023804d002a425400185e900960074229847708e611ec236908f2102426c843803d047231d41f8806b0fa2296441f860300363dc200ec04d20ce012c0238015212a000c2f48e99287e3ebc01c8a65080647dc7b8908f003a0fd41b087e906a213bc8ff4047809214c400a909500063ccc02e818311c63f8c02390670b56005484a845308ee11ec8478a152135011e0018015212a0124298805d11c63f8c08a8f3300ce41dc02394d880bb01fc7f18faf00ba3ccc02680490a62062400a9095012625fcaf7908f092e4c84ac1407f809214c4034c015212a05fc00189510b5611dca1c405d9e66005484a805d0b363f8a02ec015212a11cc20280490a62000c2f4943f0b4216ac7d78557030a0c9408a808f02a24fb445b87e50a361ca491f87f10a764e5c0c694ad10f5013600a909501f603cc8478f3308ee47da024c0031d32013407980ed0091013600a9095009a000c2a48cbf0396297a023c0470fc901360c48015212a000c2f48faf066200e40889039283a1f5c3ee87ef213225842ef8f71211e0144081847712ae135484391f71e66023c208818f092e171407b8cfb011205fc7f140498ba63cca023d23f0fe203cc0d540158006426400a85570aba3f8ca468faf008e0cc40e481af02be41dc45e8c04808f000c84c85dd14c9005684c85dd0b06000c2f48b89002a421c2bc8459008e002407380fb01e603b4445908f1e663dc442b934727d2420425f84de802b42642ee80030856299484c85dd00062e242c185e91d2e3a4c0238fe3009233b44a896a70a8615442bd90810e6e1d1c3a4845f173e2e640739517111a005408b8119109210544708719284501267d783310392219c098908e808f000c2f588e31ee23ebc19881c9035e048c43395a720ee423c1bb808b20f5000e0248f71009a423c21d8003212a01747f190990aba17740238f3301e6421c2bc8459003e0022026c003212a118c2f080471e6603cc02e8fe3213215740438008808f000c84a8047211e1784026404780923dc40238003212a01747f18561210e12d4205404d80fe011e0248f712b82011c3f688790fd2000c84a805d1fc605a402590990142177403480e6808f000c84a805d1fc605a43124003808e000ca1c401b812e03fcae09161092e58ec812400380923dc4001801b030606148338c051f5e01747f180491ee206e47fd8331213201342058497096a3ccc3ea8093818a1f12026c0491ee2040c02e8fe300063a64843856311ce22dc3f587e506360c841918811247e41dc81280ab29de08341028b49208a111c01581d3042a4c2c30882af0bf6110c071404780ba3f8c0248f710006011c847801b030606147d780930876239c026908681273ebc83380491ee21f8c3fb809901e6024a04cc05d1fc601247b883e10a5241ec0dc8ffa808f01747f1816900923dc400180fb008e3ebc84c8099037241ec1f09067030a02a447387e90fc621743fb81d1039203fc2f985f6815301747f180471f5e03ec0248f71013206e483d83e120ce061484c81690aae158c00f908703a211b429a409980ba3f8c02380fb1ff60cc4ab34047a13217d40c1805d1fc605a404c8f33008e11f42ab849f0a9a420204cc05d1fc601247b8800301fe36143e18473210e42042b18121104a39d202ec05d1f5e36bc02e8faf00923dc484c81b51ff642540bb85dd013202a4847846301623ccc941847d0012125c24f855b2102421c2a895d6816342540248f712132177402e8faf037641ec0dd81b5017a4cb40a087972bba085a054c09900923dc484c85dd00ba3ebc0bd81b500a2000c081808908a611ac843855b00124eec9414099809202647b8405d80923dc402e809981f603cc8478093a7763cca02ec05d00923dc40da8ffb034205bc84c81bb0006074460285dd0bbe05f484a801b211d01760b7812f00923dc484c81b51ff61fe43fd87d9111e40e4298805d212a5b9c2ee96a7062a421caeb8497097211f4799405d80923dc40da8ffb0fb240e484c800302fe006c84785df1afd012602e8ffb013201247f181b706f5012684c809900ba3fec04995b11f5e01240768a59030a343c229846d125a421a04cc0990aae01747fd80932b623ebc0b7804901da031c84c80a91fc6071447388b70fca1f8c18d923f0fee07442ef80b9211e09c4433858d1e6502a6049805d1ff6000c0db944f18090266049805d1ff602646e98fe2813342640a680bd00ba3fec04995b11f5e012406385df0152423c4338f33001612fc26485cb0b9e421c5899309089d002eae580eb0fa209c43ed83b70636002a049d099212a05dc02485dd1bce1fec447809908c6024a04cc049212a05dc2ee8de70ff6223c3fc923f0fee1f3402e8ffb01da3a5c749908f10ce3ccc04680b301621ec4ae586a104a61b0c466845f0127039c03fc5570179012602e8ffb00923f8c0db907b213201fc84a85dd003e155c045908f10ce05cc602408b8bba05dc263846301ce222c447880b07fe) (q (ReplayFast.packedGroup 6 0x33464b4029805e00a40e58aae805302b4049869309f200a445d84850cda305455a86b72c2e128c46a8bd3106a14cc0668c8c8053027c026809302261b2c3b287470b5a103c2928311062600a405480a1117502a60e58abc8143121427c86930c6e27d446b88d51182219415b84a1085610145c884ae812722e4675404d8b7600be05686cb0eca122c04980db0152168405e80b1005e340c6618cd1157e06f466f85c526ba44448488c090ef20f9486d402f815a02a404980db017a044c01786a90eca073c05093b50ef20134a7280bf017253d4aef8d95067902fe29983cd29d2264c9a240b98152044c05680a1276a1aa401780930eca1b2c24580db017a073c9668779009a53941a780b1077202e415e84b5069639c4002842b01a22acc55e8ac10e360b4205cc34f017207a405f81070a960bc4a0140bf957a2b0455d873b131502e6151834b080e0794002968f04de03640df40a1815a024c05e81cf0ef21b2c24180ad0d521d9424583b9015202e498680db0162024c05e85a1022600bc02684bd0a0e53941fd940305e2028405280bf280a04f427883cd05a502fe37b82d8817302b4054809301b602f40e787650d96122c05885a1022600bc3548533076a02e405f957f03fa0efc06982f101430fec05085df1bea12d42068ab50b8a2ada05fc7650e0a1e3c1a394f5027a13c40e040b9839e1d941fd940305e202e43c785dd06e902e608981fd0676069c3cc40b18226453c1809541050e0ed4a49833b068502a606d802f0126003c1ae809b000e2acc55e8a85152a2ad4560863705e2161c1a9906121821224903409b801e2afa044c00700d30d7400780bd156e2a5455a8ac10b8a16242fc402f815a16e405686cb09060be40548745005e330493583cd07b6024c354876509160ee44d6809b049e031403480b1084602e466240698d52122c1dc824f018a0d7405f89ad0b420224a0182f120c201a41b840c596be0ed409a4089817e1aa424583b9049e168424190910112061c1f590be81134244086843d0c1e1aa424583b909060784044905102ca05547f7814f0fd6204417893be817f26b464a8c1f1a06337c6618cd10b8a583441b80cd157d026e05682f9079a26b404985a1005e0efc36586a90eca122c1dc8251092e12fc180826f01b2026c5fc84e9017e307c66f8cd117ba06f417693ce817f26b42d080bf17622fb45e98bd505e24f3a05fc9ad0b420bcc05f81f1182a4f3c60b40bf8d2a0bcc4d685a10d6e585c46a88d30396205c40f8cb527f2553c797838f0162108a017c0ad2612024c36586a90eca122c1dc8033005e07942dc87650e8a1dd429783a881271b2c05686a90eca122c1dc8a51015a027c36585ad0e8e120c3b280c50b72024c05f40b99826330cb358c4c81271aa4225848b0772141498680b9012612e4b4a40c581b603144d640db8b7202b2062d5d1077e1b2c2d6848b018a2fe427384e90856034c0e58abf157a2b041788637056e22bc32c40d3983e30346108c1d182e2a146098801072258fc47540cb950a2ab4560966b1529031636580ad0d521d9424583b92546027c2d687472ba203640dd81b9018a13542c08b930af21c4429680932676513c0d981dd03065534320834902922aec55f8a85157a29dc54a93011b65031605692a3013e1b2c2d687470d521d9424583b909221de405c80bf801e2a5455f8a85155a59ac56040b981461f7c1b580931a0102de2c186de81670e4c1d38aac81635a9c0ef8cec815b02b40458d0500ba022c64a808b01620f0412c8cdf1a061c5c2d28abe8163022c60f40ad8f4e2fc2055c3cf150902a60c083068147044c3ef83a8814341cc2ee9070813f014402b80db19c60da204cc4f9090a2ffa049c6ad0772098c13d408f8c0e011a045c61501150236b3680bc81171e9c95180bc80fb08f446088d701ba01f45a782510dd501fe35294e480fb179c3588637047a22fc460835f11ae11fc8cd406b875a0bba034c5c50345019eb5382cc80bb0f344e2404da2b612b47384049846a08e436b40478602002a014ca1723be4db418892ec803b0ec4a1786ab2bb65774906837c80371e9c8fc4015817a2992008c30700170044005908f000642642ef89508023005484a80111ff656c47d7800b211e007479980f30036000c2f485310a8a420424f86130159002e0088ffb002a4254001800b28863f8a005c015212a002c52c8477003600447fd95b11f5e0614687400b802a42540088ffb2b623ebc23b801b1a1e002c00d800300223fec52d84b3002a425423b801d1e663a6403e8185180a0ddc0148f71013e255c26b82d501bd002e00a9095092e002c1098f708017007479980111ff6005484a800300163f8c68b812302fe518484c8557210e1324ae587d1108e137c209400b803a3ccc0468497002a42540088ffb2b623ebc079801b000617a408780470016155c0a887e90fa6032c25f93212da1002e23b85a30bfe099425f8a59180a0ddc0054047803a3ccc0468015212a00447fd95b11f5e13a4079801b1d2e3a4c2988545055a034c67d8c3121021f5c350849d0f9a032c4cd85cb22ce5b62014c3d10145007600d80111ff6000c433908f0c26299200dc0111ff6005484a80032b623ebc0e481af10ce41dc84c908f0bbe2e6c00080e91415004600a9095000617a474c81890092) (ReplayFast.packedGroup 6 0x3c9a28793271101e60b880032c9a16e431c9345070a094433f8ab902ca2f0459d8b1d15d2055c4ce8b6900f1059655c941f06022a1401485ad0a160d7455f8a3100d2001c8448f2d20de059414082c28007000c1d8809a82e30f345624003800605c43bc938282e30ec40b6c00f1589000e1d8800f076601a4180800282cb1adc55b8a9515822ac43af8353090e2a4436c4157801e00a456240038ef2000a064c13d02ca003c06483b314ee0594007816d02e20f241d982f30ef216e40018aaf0c9e480c55c921309f2055a0b8c3b302ca003c5428a77152a19a4560416d82ca026a064c165001e2afcb268165001e2a141e28165001e04f42dc8ab90192244c45081cd155d03260648ab682cb1e043d2938882c3007409c415f892e16ea0aec3b12d75055605e8b5c82a71c5c2c485cb253d011e179804682a32a7c1a98b1a80cf09dc03382c4829f1eec8f18b34829b044c2a982032a9a092c1514149acc231fc05c40198d2613e4b0b88d5239a0bc435b848500f24a6c2d9825704b614842918018828f12fc2e3858a812b025412c8257003105166438a56827b04f455941438cfe1e448c4413d839632fa062c6b3018904e63d2911682171c6439c83c3071a0c341a9810b22ee1a74a57813302ee210447581ed07da5bfc07c8643058d04d6aed8c2282670c341e1838d10560c9a00ec1132bb6445c1e6801c8263029427f412f91261ba2093c2f10015048e95992cb224504861ae93ab076a16e428082a8814705dc9bb400d801a028a08cc00d0b69045e006857c810b003404240b5801a02d208ac00d0c1104460068380821b003415f40f7801a38b207ac00d1ac103ae006841881d3003427a40e3801a138206fc00d1235036e006821881b3003441940cb801a277a061c00d0fbd027e00689da80ef00344ea4073801a14b2038c00d139101be0068526806b003401a406d94364222035ca1b2115015e20b85d1217101560068551027e2a2a029d5070b66121464f405196ba01260e58a56804b1c5c348876b1206224c48288a11186179c35886371352342c39d8b4f2c36009402486d502f211fc74288a30f7e0ac40ec8210804b1ac431b822d29861b52011c029039632c2010c1cb01a50036006892b01a6072c495400d801a24ac037806d00ae008c010805100a601c4039802507b6353c02a819d037e25ac4b7896712be255431b818b098a030a02ac02500a2014c6f48952804b1e94006805700460084012805100aa08042e0800101ca27ea02ac06b125601bc036807100e60154509812c80d70154035806f00e21592035c00d1256015c0118021004a0144007820101ca256202ac0570046014c9f88578801b037c00640118f4a535a006c06f00da01c4039800d002225ac50980548023003400880230042067402ac0d9038d004603680730a26003404f80d909d224ac037805500a201c44b8897312aa1a44359839b056601dc5d2894e801b0da403680730a2613a4495800d01960174365896b12e2253c254806b1299003603680d900aa014403887a30022576c18482df0019004603680730a26036c3d1892b0ece0da400783bd12d611bc00840db81b224ac037806d00aa008c02880710f4614dc0a195db292e0c0c006c00b001a25ec4cc40d9925601bc036805700a201c403983bf01b2062428983690916036c00796c9013e139c5098377060e037c3d180030b7a14dc43385431c5211440508bbf18ae17b439b86e281bf01b403880730a26036406d806f1256284c51f809f286a003a06dd20d01b3014402981bf12a50046008894e81a7007c5ae40d18d660b5a021c0430bc5032e1e585d714321252062c78511a60f7a061c05100ae12944ac40bf8e861624030401180da01c415782f1002102e635a96b28163171c92f40a98e8a5832050c3011782002a046c2ed14fd02261d58c3680fb423484985db212d01a61788a84809b1de40e7402fa2b61372014c6cb0eca00a440e966d079e037437a87370e8a00bc00380ad009a0224034807d158233fc5ef82f3071e1ac434a8255011a32a45d68ce30a0e13a4215915b0db201fc46b8cf711821c7a046c28529065ac203ec7650d9600a4b3683cf103a1d140178007015a01a40448761009a1cdc046869500fa333c55e838f0b1202840618ca5015e13f2050c04d005220743a2966d0d962fc401780890ec20f3c39b808d0d2a01f46678589015a0e3c00386f501ba2eb4671850722b6383403f877919e618fc86e408d8eca1b2c014966d079e20743a2802f000e02b403480890ec21cdc06e8bdb00fa1a4c1148bd119c6456c637406981ba097423786ab244e0ba4249915500d20ed49334089805e02b401483cf0eca028404680a908de14cc64486930111028656080a1192d02a653b8bcf0143306c007408d805e1a54044c029005e02b4b368007103a1d1439b83cf0d9601a440c8c8f19261d7c03e404d811a00a2017cceb00520374b368765013602b440c8d0319a2325466f85c5005e329c2378ce317ba10ac55f838f27aa0dcc443402f8b1217149598899237a2224452966f27a900a6014800f157e00a400786cb019616b40444029812600bc01485af194630646488ab919b21a4c35b839104b20822014c0ad012600bc0148c211952338456086b705e213e424296b1094623545ef88350a66)))) (q (q (ReplayFast.packedGroup 6 0x434c7bb842503760cbc2cf40ada9ea0344a9b81130a4a3ae405690d30aea1094295832f19da56f44398a58815b034455c88e321c23ae42648f77037606d406a80ad06f5034608d90e10bba4fc486f40cda3ee06a2060d0e1097e132465d90d2808f09c40234031a15208c4018902c816f1504a9b812c816b12b421485452296170a04bd38b04e2025c07f8eb901820a2c14d902d08864c6416582af0592438c437840b2096434486981d51a564ff49ff40b19eee02b6ae0932d0d5a129c1458443087e4c6204ac5df10ce4362038c0712cad00c68548eb9045608d411c904b20ee438c0ed8031012902aeae58f768133043406c83d508de26c204acb812836076c189813f068d01ee238810900f5024607d819e80eb06940d78f9080c72d74026c04d2cda3062026cceb1572013403183a700ea0464648407587162ae40078d272d02300a031cab9001e013401187471922046422883cd19de149405a8cd90d2232fc0c48074809b2ae40268063107222844d68029196246741734063819a3362026ccef015a2ae4348839b02c62ae41cd800f0e8e1d9432a840f197e1c8465884c119b1011602286b50e2e133c53b4045803201145628691009a18c431b863f0aa62cac57087450d8a1ab40318ad1012205c2031c7650226576c09895dc809b1ad438b86910daa23543d68b450166576c1e68a56808b1ad43488ac5008a1b5446a87ad28662a52022c637008a1ad438b82f109620e8454a4019892e00642df4045950a02ac55e40199562044424b804d01a202c42858ab900324ab455980b11562044402680d11572125c28580190eba025455c80190c7e1ad438c841d03d2581c46b889311ba1ebc467840500c61cb43a385b70a4a49fc13e857b151e238c022967e80c7160c2a486df0bc60d3c2e3834302a1006655c849700c619b42dd8ab90b8e1a4c05b8939127a2c2c76d8a572cda2a1404c8018816f1cb455c85c70d46125c52b8ab5028e271cb3683e927565584183908a80c7125cb3d8ab909021ad465e8b170e5a1a8c5d488ab11e6165c52b8b070b6e59b4542919d11aa219403184052cd218141b6863104fa054405b40b181a2013455884810d6a044424b850b1572053c597872b0d462ea444d88ab1636295c2e380b12566178c28b8b110b061d1c2bd89c702b2281a0a7cab90ec61ad434985f1029e21a4450853901721b54b0b89f116060bac59c8a8515021b14355825d024237d20a7cab9113617c42f2894512821a4c52b814f11a605ecb368a851636075c2e3801882f72c449598b1a829f1ad4349849701721b54b0b89f105d62ce45428a810d8a0f3c355958681a3013455886b502221a4c0688b3f1572053c0bd8b0302fa2cbc29c886310d6446446e878907c602e20bec4810d6a2ea4489835723e905ee59f80850f4a13ec5404179810a2a02068c04d2d762ae455880d102f22bfc1448b3082f34ab4b038b050e4a234a068c11115622ae429880d115622ae4b0388d322321ecc56240d189021ad43498b31127224f439c87b30b9e198c48980d10b22164c07c886910e2228403184cb2932249c32492e2809b1de408884970a16360c0268ab882e70624001417181562a120adc5c515dd04a602f9432822313b4558405f91fa1eb488c805e818b1acc0628aad07861e2455c80c78b922ada062c05f239a03145588845156d03160638a85010a29dc02f87ad018a07bc1df8a572bb6157c54a811128662b0a062c0c7150a031406d8a5680bf017c54280c786ae48ea02fc05f018a021453b826102b6235443681290e7e2af452b86b30792036c55b8ab1090e175426584cd0856031ca5282e50c6214fa094c7670d6646bc3c183bf14ae157c55b85d5156211bc8d4811105d62b9c36c405f80be04a20a7cced0b9e2bda02fc0c5104207d452b814f155a477c06d820f00be2a120adc15b03ea1eec5604129956e04a40fa8b5082b7295c3598ab724de2ad42748ab7117e0d5c91d88db150a2ac406d80dd0c5e2af4b8584a4818b2ad4b438ab6810b2b0434a82f30e72021406288b1078a056c54240858c7e05c40bc838b071e05cc8a5808515a105e631f8abb02e218c439c869505e61acc8d581e9010a07d48d7891310360a0c12a8aac810b05c431b863f0c621ce417982710f02021455d8abd02ba46ac95b80c929de14f447d83bf14ae2a140ca96a10c5502160b886370c7e18c4138838b073a05cc023808514ad05ce3c087a4810b0f242af959d258602145518aa50d464bca0b8c17104e209d40fa84eb158505c617987810f3e002c138817302e206b41de9205019242a20b9c3bf15860e94275417184e21e043cf804704ce18dc31886950d665964a4b838b15862af413f89a114ae24142af819311422adc113827282b70f645618aad0d2a0bcc39c88b1077e306c34a82f30e72199446b88932dfe2a520abc0fb09864eca0a2c71d07860d4c4c440ab8e8a051204aca57161e1a4c24084f3012a1d143628c870afe2a14566961717fe235437691cd01622c1a04acb0d161e1ad4588863709e61a4c36a88d71182587c21788d5239a234c2f381cf000e12044998935160e171c94d85b302ae056c29180950155056e3d390e50ef20f740ad41658f7a23ac4ff41578ebe121c2ce40c995820d4c54a4079956e29dc2e488c8800704f4064800300f2) (q (ReplayFast.packedGroup 6 0x9141a340a7847e08ec1a240a384921dc204cc015157d025e2a980df25a900f60428abe80770eec004403983ea2b1201bc3591589005e01b8039002e3c4c05384b9007a278c01c803b002e3e7c01b8f13014e38e451693470d763f2423a8601048e1f1c27695a90ca227cc363829e807b00dc01c80171e26029c01d8f9f052612e4ad24017806e00ec04c8f27002e0cfc004803d13060e8c55c403d807600dc04c8f27002e0cfc1998097007a4afc88b8a2305b628d200bc03b006e02647938097002e2694051829111060022051c03b006e0264793803d1e96025c5498917127e33b204cc095012e005c01d803d1572026481780a3001212e449040a387160d1418789d707360e6451a911713050266089810513020a4c19f8333261a56940048387254a237a04bc03b007a025419c902f0aa226b200bc095007600f46768017197e025c2a8902e812f0cfc52c40959572003c5ae4091aa6233b2046c49b06f1022634884870d6a171c69e84f301725b6c26684cb0bc608dc077845b0145021e59c8b2d1a05020e0e18a5680f703148d3947a80eb00a452b4069809a2d72032c30100162a14034808c80bb23fc044405980ea0e7a026c04d0179013e299805c80971a1c0714031a16643a43a790ea805b1bf44ae401580322aba006c0c3001a103c11980728013005486f80090bba4382004c01500120d3455c801521be00247f380311f7e043c0169517157200b400a90df00123f9c0188fbf021e0d92016c01521be00c4231853721b10056870804b002a43640188fbf00123f9c027810f01f6177ca0e80d3001e155c016404fa1c2005486c85df16b9012e298804f201200c4025865321c202546bf404b802a43640258ab8809f00c47df81a1002a436407d80091fce16842ab85fd0097177c8704015802a402423b91f71e9201640048fe700623efc0878167009e14c409b84110fae125c3e6804a809f11dc00a900900123f9c8fb8f4927c6013a02cd009006203347df4015806214dc00a404b88ee347c28582131e9212fc0554015802a155c025847700623efc0048fe70b560614854916d116d012e0188fbf001233f47f34015806214dc05a90d1002a219c7a490e100123f9c0188fbf021e059c02c804b21a617142e585a10a6204dc3eb87cd2b963ddc26a8aee809703cc0048fe708ee00c47df810f02ce00e40258eb92a4e33ec45b87e30a6217fc8548a5906a202643d5846121c5016607980091fce11dc0188fbf021e059c01c8eb90ac6549c67d87e90a6217fc8548a5900ca0264871404f9cea1f9491f815f0fa900c687080310bbe177486c80fd21bd00c60188549135900c6004834d21be3f9c0b48b5d017a15e401890d90f2a434422f8082806300247f38b5d21be021c55c400980620024069803100120052018d0e10bba437c2ef90d908ee33d4004d0e1009e437c2ee8d7f009e437c0bb855721c2177403d90d108be039c448885d11161f3401e8009012200c486c80fb190a140c24b95c100b23ddc30e80cf044a0bd415791a320ed00c6048803121a611ac68f84b50123438402790df0bba05dc2ab807b21a2117c073888b0f9a00c486980091e9203cc30c90d9012213540818af11ae20352048c009015501ee870804f21be17742ab800900f6125c04884ad21b102460bb80fb190a005c271407b8062434c1fb8469009e437c0bb90e10bba155c2ca84210e62025c86c846301ce222c447807b0ff657040bb90e10aa2195c04840978062434c23483f708421654398914b009e437c0bb90e10bba102c7bb807b0fee379c167853680f7438402790df0bba2d747bb80ed0062434c2ba855700121f3440593c3019e176480482af0f0206dc08a84988063013c86f817721c217742ab800908b2039c445885709be434405690d9095a33b405690d90aae013c86f8459001205dc87085dd01ce222c42b843307de137c8688439112200c49d980f901e603b483b8f49012e3dda018c2250c7a00c403d90e300164f4c117902c815b155c004804f21be11640bb90e10bba039c44588570872183c26f90d11122217407d81570a06089431d912721c5013e870804f21b2177c2b780091d722ae405b80ad0163129465840ad836a238c2018656809f3ae4056804f01f203cc076907701623d22056c0ad0ad615c475c817502de42a47df854f023e0ea2027c0c1015a14c42b790d3009e15ac2b8855700123ae42a485450a8e3efc29b90d1014e0ea426f885910ae1f6442487ab0276249c1128b8b063617c4a0a902c818302b42b790d308aa151486840ad82fe43844d685df03664362004c009015a02f4056800921c2177c2ee90d921be11dc0bf85a30a620302056c0ad21c22d742ef90d90a6e295a004d0e10012034486f85dd16b9034625f90e10ade434c26184c921b22edc7bb4009a1c2056400480d10bbe177486c81b321bd03464d680098a620024060c0ad1f7e12fc87085df0bba436486f847728aa03047a48f77036a07dc23c90088013155c05690e101a2437c06c90d9098e00247bb81b5025903660568537157103460568fbf097e43842b780c121a63ddc26181b521b2402409680d1057102b6a9b8549015a0502068ceb901f203cc07690771e923ddcae09319094e12dc21f400981f6118c00440ada9ea238c8708eb9022602b486c84c3098e) (ReplayFast.packedGroup 6 0xac016872f005600840068ab50d56004c0258057150a217c03c8c87006653d489c40578056008455c8029012a033c066858910aa14741218af4809700340108ab515721734014808c80830f3c06e8082807f02d42dd402d94ae00860068020805700ac2dc8040805700345608003152a16e40338ab90ec604e455a873d00562adc016803f15d62c0457f846f0dd2263c18e8a8511e62284153403f801a2ad428e875f0e7a000c54a83b5157200fc06a807515e900fe03a8af2805b04e42dc83b502261aac3b192d50aa6080c8c0969d0836092caa6825d04c6453c3a2833b01ed00ae0018a9502262ae400686ab005632f458c875d0b2e037c58b402b8b961cf42b4933524be0184580889916661b140544027879a4c6a006c027001a004a013c00d0047003c0284013952a000c560400d80a2008c355802b0ec6004c1dc825f04c601cc08991170f4a136418981610e8e07f4016800d0a3e045a006c02b0026489c0b086ab0ec60ee412f826300e6445c3d28747022613640fe8023005a0af41da831313c2003402693190b4e06fc0ac8027007e0d0c06093ab275e4cec2dc8500807f0ed40898763065e0cec2a485b90ab216c46fa40278b4e1aac3b183b904c60ed40898abf007e0cbc19d85510a92009ca428057151a021c05b403f8d560ed43b18343276a0c5c9d580970a0255b404385b90b562acc03e80d3100d00b688b83b50ec6109c01682a280471aac015876300260ee4131825f00e6489c08991170f4a136418989e102c21d1c0fe804d076a035cacf82870912319c903814d06860cec2a485b90096142c05080cf019a021c01185c72211004e009802b222e0ed43d286cb10be1e4401f96271c5100fe36581c326320404076401382c200ac88b83b502261aac3b186290f4a1b2c026885f0e8e1b143c88435007e38a40a68489286e499400985bb0a4a103c295836d00b20cd40f1402b82c200ac3a3813880670ed438285bb063e19f434486ab0ec60d1c09093b50492513cad480ba805719f43449117076a044c355876303fa00ac04e848f055616ec292840f0a5600b6320836c80571aac089867d0ec607f41da802b0d12003403983f9091a0ff41d492d50b76499c1b6833303fe00b49b58627076a0b040e58090805700cc015800c812b03cc6814079879e1b34ac3405980b22eac4fe4039860a041a00cc0af03962fa2001c051000600a418d800f1562000c028804d00320d4c18d800f06ba025403c91230b9623b48e6803900060144026831b001e0d4c1ae809500f2448c47a87af0b2e2c6204ac04d2cda02542e38ab6812b2a1425f8abf09e60bc485c943720c501e6028831b001e2ad201cc4872cc205cca6f401980720c6c028800f012a2b4c00c8ab5224623d43d780790b2e2b2203cc0510052000a00cc039063601440078ad3012a000c00c802915910066b368c0d001e12fc00c85b9159e45045654039863601440078ab9007201e402880032d4e0e341a9830d0ec20c6c007871d2cd62a14b368007156a1cf428c850902c900e601c80798636026c028403980060144014838d0e3a0c341a9831b00a2003c001966b150a59b455a912311da20a419488eb110a162439e808d0072147407d4039824a159a001c31b00a2003c55c80ff018e0c6c028800f01fe2ae439c80032dfe23ac88c803906ce48ec54287b301921c7415d920b00f2026455840398072031c9bc40038636014400780c901fe1ce438e8631000604cc492892903d203f48d58aba80070c6c028800f01fe000c35c86c1150a01e40f5809981b62af203cc31b00a2003c556831b00a2003c07f86c1150a1afc55c8ab7156a2ac4091819b155d000e18d8051001e2ae407f81050006162455a40038636014400780ff15720414b5386310132000c649863715a5000e07a8051000606440c9813d0636003c07f8ab9020a160c31881030856110401a863115721ce455b8abd0b9218d430b8abb041e46ac20f81fb0c5e2abc542803700f1041639c912111d62adc88c86988207003c064835d1572031c08140f5827a014400186310636003c064835d157203fc39c8b690f06244444991210b0603d418d8051001e2da400180c906ba040e8ae85790ef206dc85283dd215d03d6396861b24fe16e48b9826500ad026618d8051001e032407f87390ec64db43a48b690f062444449912113fe160c04c8003027a1cb429283a90aee111407a4099a6da0c6c028800f159616e404c40ff863605b402840958636025207dc0fb00a103f6085863f028900660798019141d03ee0078ab681f30c0409340f380322b92077c74300c10226b30808881db1b349ab803e807709d401d40e7862251140fc8345047e1662071c00f0191008e0118ab081a717842ef86d3221d03062ac8319035e0302050c55901a60382047c79303120f341df800f2b3a044c88b92a506020284005808f0e7217b462b85730b920cb2038c9930b76106c03840dfac9e22a206cd5072c9e226206ac63f0e3248a4538831d11da0c2c0f4887d2c420d2a069c5dd0bc2069480840d1a00654147a040cf82d62ae2066cadd00322c62062d14b09f6081a046c5cb02b5010e39c85c90a361444b5388ef0e36372402183e10119030e55d81cb19cd030627485df10c102de1f5807c816b14c400140ad840e1662055c11d080e))) (q (ReplayFast.packedGroup 6 0x191479e826127320e244e9829705421bf42c782e505be09043f08026805f0d7400e87a5216500a601e8051000e00cc0078029006e03745b44029806600bc011c3bf0066007401e8023152a014400383c90036024c01d86b700721c74014805a804700cc011403d801a00cc1ae801d218d00e6094803880772cfc4c3802c806700341d7809300660ebc18782612312577405180e70b32260414a805107920c1c8a78c6702121bdca028055004100ce1309189001600cc1e4805080670bc400d402f801a007409a40279672432200cc02700a1000e0018018800b001400680f900350016028800d0792001200ec0e304f1006e54281cb1831005600d8015150a072c0268b4a802b0034003802f003a0052017c02f02a9005604986b700762d8c5ab871709e60bc400a402f8126073c031402b855e03e200ac0150961000e1c180028053177455c4007800e0f340204027801e004a00cc019001100760039194802b008405983a70716005400e802700520144aed95dd2b3a064c0c881b901ce03a401780eb0c46134c3a582010da100a6aee845114ae064c073806f005d009e187802714ad00761d29636802b0e84b15401380662ae455f8021003a2ab401f83930d22004c03d89f7128e252c672890511fa241c0788871114246f43d7802915f213cc00a4029950a097452b827108de1b3c06e8e190c8a0fcc6ff401d94ae0084027869100262ab41c989f7120a23f44838823114246f43d7801d150a0bc414780b9125d007602787650d9a59b41e98ab508fe236457785971635005602280888027003400240118e2e017c5a240078e8e055400380110092011c0069110802300ac00880150e8e1624560801d075a004c47e91bd19c21624b6d8cb700520882015c051002a1d14014803d156e2ac455e80bf1581001e00a87450b06001c0158029007a2adc55880ef157900ae3a38430800f1d1c0038b6100221d1c2d080070b0600543a287370052011c015805319ba338465784bb02a6202431880571941014e34f8053196e32cc25d92ab0c6218d464d8057883e030a029c51d01de465c38b8cfe808f00540148732807b0f34aed800e802b1d1c00a8ab5001e2d6a00ac747007a2ad41d38053002a003400d804719a1014eaed83af0f1e002201ac0850069000e001878c809f000c045401b8006006a025c00319dd010e0018c028083000ca69403f80061e8a01ec00319a900ee0018b648073000c59e403580062a0a019c003158500be00185bc805b000c5a0402b80063412010c0030b7d00760018d088033000c1de401580222f5a009d39d27022f7a008c1cb14ed003600187a6800b00ec001c013002a0ec4187801d00064e249a283870b76027c05a84510f1e4c5a001c01d0b7600440068013002a00141d8808f07ae005400983b1000a0044047800d0032282c0068013002a000c00283b1003a28243d2800903623d6200cc01500260ec400280110006023ca17837f001a00741878763081e2ed40ae872f005602b43378a030146029c1714011801a004c0088014801b06240098015000600141d8801d14120c3c2dd91e90b6e0c0403480210052142c00c81072b62003200cc01d0a16004c00a8003000a0ec4504805d0bda181c20085c5003206c47a74021802600541d88021000a0074136800323d20c045048a030071008600a801307621d8c8c48021005a050c3bb80a4805b005400983b123120f34a17801d0b760c3c001914b005656c403480ad04160bda015c013002a0ec437b8715048a0312010c01500260ec41e6942f003a16ec187811300de065c1aa811d080e02ac062401d802600541d881130ec61aa4952802b0286008400e80a523121e3c27f401d8042000c00a80130762001401591e9060216e4135826d132600740168107023a5014501803500524894038402d802a09ac00983b10b72000c010899306fe00ac089828d0972020417c807e803b00840c48013022600541d8802b00d247a400e86a90b7204f4001805d0bda03643034021803a004c00a83b10b7200ac2d0800323d20c04034934500420f342168305001900ae009948f002900860018301003a005400983b10b7204f4002829901c201742c28c56803b004c00a86a9076216e408992a5061e000c3b18bb508a201dc095801d285e052c4c9814302b900760098015061e044c1d880770196023c0024015802a26b42dc800500062f5c6518cd919d60cac64840198a16000c00284010bda15cc02e80d110aa006200ac1cb0009004e0118005800a000c53b4005800a04f4009803d1589004e55f85b914ae00a400a400594ae004c0028ab9156e2ac40148ac5124a021449480428027001455b8ab922822afa002cab71572000c681869502f20bcc59f81490009003603585dd00d900165b1802915ed000e010802b005a001400e8a95000602540278050800b00b40098021158200340108ab5157200ac355876300062a5408983b50b7600fc0038005011a1b2c27881fd023a4bac3a28033005d00160cc8189009619b42b4804115b20c7c3658004809700a4066404180a619b444c812f15c100fe0108abe805b0084016800302722a52016c0211581004e0108ab900560034016803f156a004c1c583b5152a000c58d8ae515aa14749598661113e2cfc90d957d150a010404a40138d56) (q (ReplayFast.packedGroup 3 0x3a246b78d771aea00c2009c1b5084a03940584011872e1b3c241400d83960032005c00b06c6187a006c0691922024c676804b0f4a005c0068aa1078e336467880bd073631f447e91bd0eb620b465889c30d9e036c0128ce8801b0e6c63e88fd228a46f41b784eb1b55000e0498013002a2b14009800700320034001800500ca525c1c5801102f100660098015005a001c01a40038032001c0068002800f00cc028800f000e007401b8023005d0076014803d00a2001c019800f00460d7400e876704e20abc0068f750c8a3cf40138b6926c611bc17e9400804f00cc00e80230052024c006835d00a2003c15782711eea) (ReplayFast.packedGroup 2 0x1809300a2003400a87a5000e003c187802b00365494006800f002a001c00280210f4a072c00f802b0036004418781130ece00040e289b7002629cc6d6800a800300543d280070086002400089ad119614940da8579002a1e9400380430012044c0028ced135a00ac00d80110c361554acc833f180a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37402 : (runProg 6 (evenMask 217) (s37402,get4 s37402 0) p37402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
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
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h64 h78 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37402 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7353,(R u1 Z4 1)⟩,⟨Z903,Z4567,Z903,Z903⟩,⟨(R u65 Z1703 65),(R (R Z5174 u112 112) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6030,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z170 68),Z3713,(R Z7666 u64 64),(R u68 Z170 68)⟩,⟨Z1096,(R (R Z4765 u78 78) u124 124),Z1096,Z1096⟩,⟨(R u53 Z1874 53),(R Z5405 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z6449,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3875,(R (R Z7831 u64 64) u111 111),(R u68 Z366 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4864 u78 78) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2053,(R (R Z5502 u27 27) u91 91),Z2053,Z2053⟩,⟨(R u121 Z2936 121),Z6734,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4142,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R Z5016 u15 15),Z1495,Z1495⟩,⟨(R Z2241 u111 111),(R (R Z5789 u109 109) u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3211,(R Z7030 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3538,Z7502,(R u65 Z24 65)⟩,⟨(R Z968 u91 91),(R Z4642 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1760,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1760,Z1760⟩,⟨Z2649,Z6118,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3750,Z7691,(R u65 Z213 65)⟩,⟨Z1122,(R (R Z4792 u78 78) u112 112),Z1122,Z1122⟩,⟨(R Z1945 u46 46),(R (R (R Z5446 u27 27) u91 91) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2763 53),Z6510,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3978 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,(R (R Z4884 u78 78) u112 112),Z1300,Z1300⟩,⟨(R u57 Z2100 57),(R Z5552 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2952 57),Z6774,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z653 16),Z4266,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u32 Z1513 32),(R Z5042 u15 15),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z5817 u109 109) u112 112),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7106 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3614,Z7568,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4681 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,(R Z5296 u112 112),Z1802,Z1802⟩,⟨Z2678,Z6206,Z2678,Z2678⟩⟩,⟨⟨Z277,Z3787,Z7725,Z277⟩,⟨Z1153,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z1153,Z1153⟩,⟨Z1981,(R (R Z5467 u27 27) u91 91),Z1981,Z1981⟩,⟨(R u53 Z2821 53),(R Z6600 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z482,(R (R Z4037 u78 78) u124 124),Z482,Z482⟩,⟨Z1334,(R Z4903 u78 78),Z1334,Z1334⟩,⟨Z2164,(R Z5694 u120 120),Z2164,Z2164⟩,⟨(R u57 Z3011 57),Z6842,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R (R Z4342 u27 27) u91 91) u112 112),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u32 Z1555 32),Z5072,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),(R Z5846 u112 112),(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3372,(R Z7151 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,Z7638,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R (R Z4742 u15 15) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R Z5366 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z6290 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z329,Z3833,(R (R Z7767 u64 64) u111 111),Z329⟩,⟨Z1177,(R Z4843 u78 78),Z1177,Z1177⟩,⟨Z2026,(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),Z2026,Z2026⟩,⟨(R u57 Z2916 57),(R Z6669 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4094 u15 15) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2198,(R Z5737 u112 112),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4470,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5108 u112 112),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u16 Z2472 16),Z5962,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3420,Z7230,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7361 u64 64),(R u1 Z9 1)⟩,⟨Z914,(R Z4593 u112 112),Z914,Z914⟩,⟨Z1723,(R Z5189 u120 120),Z1723,Z1723⟩,⟨Z2609,Z6054,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z174 68),Z3719,Z7673,(R u68 Z174 68)⟩,⟨Z1104,(R Z4773 u78 78),Z1104,Z1104⟩,⟨(R u53 Z1891 53),(R (R Z5419 u27 27) u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),Z6455,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,(R Z7840 u111 111),(R u68 Z379 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4869 u78 78) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2060,(R (R (R Z5506 u27 27) u91 91) u124 124),Z2060,Z2060⟩,⟨(R u121 Z2940 121),Z6739,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,⟨Z1499,(R (R Z5022 u15 15) u112 112),Z1499,Z1499⟩,⟨Z2248,(R Z5796 u112 112),Z2248,Z2248⟩,⟨(R Z3235 u64 64),(R Z7052 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z7520,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4655 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1764,(R Z5251 u112 112),Z1764,Z1764⟩,⟨Z2661,Z6138,Z2661,Z2661⟩⟩,⟨⟨Z225,Z3760,(R Z7696 u64 64),Z225⟩,⟨Z1126,(R (R Z4796 u78 78) u124 124),Z1126,Z1126⟩,⟨(R u110 Z1955 110),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2787 117),(R Z6532 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,(R (R Z4888 u78 78) u112 112),Z1311,Z1311⟩,⟨(R u121 Z2119 121),(R Z5571 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2956 57),Z6818,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z658,Z4290,Z658,Z658⟩,⟨Z1518,(R (R Z5053 u15 15) u120 120),Z1518,Z1518⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5821 u109 109) u112 112),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3319,Z7110,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3625,(R Z7587 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4697 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1813,(R Z5309 u120 120),Z1813,Z1813⟩,⟨Z2684,(R Z6230 u64 64),Z2684,Z2684⟩⟩,⟨⟨(R Z302 u15 15),Z3803,(R Z7732 u64 64),(R Z302 u15 15)⟩,⟨Z1161,(R Z4815 u78 78),Z1161,Z1161⟩,⟨Z1995,(R (R Z5472 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R Z6618 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4046 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1338,(R (R Z4918 u15 15) u124 124),Z1338,Z1338⟩,⟨(R u110 Z2175 110),Z5701,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 Z3039 121),(R Z6847 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4350 u27 27) u91 91),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1593,Z5077,Z1593,Z1593⟩,⟨Z2404,(R (R Z5850 u112 112) u124 124),Z2404,Z2404⟩,⟨Z3378,(R Z7162 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,Z7643,(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R Z4746 u15 15) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R Z5382 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2734 53),Z6362,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z334,Z3854,(R Z7790 u64 64),Z334⟩,⟨Z1181,(R Z4848 u78 78),Z1181,Z1181⟩,⟨Z2030,(R (R (R Z5489 u27 27) u91 91) u112 112),Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z6682,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4106 u15 15) u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1450,(R (R Z4976 u15 15) u124 124),Z1450,Z1450⟩,⟨Z2217,(R Z5749 u120 120),Z2217,Z2217⟩,⟨Z3158,Z6964,Z3158,Z3158⟩⟩,⟨⟨Z864,(R Z4498 u120 120),Z864,Z864⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5141 u112 112),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5982,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R Z7271 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R Z7385 u111 111),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),Z4599,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1734,(R (R Z5211 u27 27) u91 91),Z1734,Z1734⟩,⟨Z2623,Z6078,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z182 1),Z3729,(R Z7679 u111 111),(R u1 Z182 1)⟩,⟨Z1113,(R Z4779 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1909 117),(R (R (R Z5424 u27 27) u91 91) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),Z6486,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R (R Z7847 u64 64) u111 111),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z4873 u78 78) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5525 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z2944 121),Z6746,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z637,(R (R Z4194 u27 27) u91 91),Z637,Z637⟩,⟨(R u32 Z1503 32),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2259,(R Z5801 u112 112),Z2259,Z2259⟩,⟨Z3246,Z7059,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z7551 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R Z4659 u112 112) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z5266,Z1782,Z1782⟩,⟨Z2666,Z6150,Z2666,Z2666⟩⟩,⟨⟨Z249,Z3775,Z7703,Z249⟩,⟨Z1130,(R (R (R Z4802 u27 27) u78 78) u91 91),Z1130,Z1130⟩,⟨Z1963,(R (R (R Z5457 u27 27) u91 91) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z6549,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z453,(R Z4011 u78 78),Z453,Z453⟩,⟨Z1319,(R Z4893 u78 78),Z1319,Z1319⟩,⟨Z2136,Z5662,Z2136,Z2136⟩,⟨(R u121 Z2980 121),Z6827,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z666 16),(R Z4303 u124 124),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1533,(R (R Z5058 u27 27) u91 91),Z1533,Z1533⟩,⟨(R Z2318 u46 46),(R Z5827 u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,Z7118,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R Z7624 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4722 u124 124),Z1023,Z1023⟩,⟨Z1817,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1817,Z1817⟩,⟨(R Z2715 u120 120),Z6246,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z310,Z3823,(R Z7747 u64 64),Z310⟩,⟨Z1165,(R Z4820 u78 78),Z1165,Z1165⟩,⟨Z2007,(R (R (R Z5477 u27 27) u91 91) u120 120),Z2007,Z2007⟩,⟨(R Z2857 u120 120),Z6630,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4062 u15 15) u27 27) u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1405 32),(R (R Z4934 u15 15) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u110 Z2180 110),(R Z5717 u109 109),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R Z3073 u64 64),Z6872,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R (R Z4366 u27 27) u91 91),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5090 u27 27) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2412,Z5856,Z2412,Z2412⟩,⟨Z3385,(R (R Z7171 u64 64) u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,Z7647,(R u68 Z162 68)⟩,⟨Z1076,(R (R Z4750 u15 15) u78 78),Z1076,Z1076⟩,⟨(R u68 Z1857 68),(R (R Z5390 u109 109) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3861,(R Z7802 u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),(R (R Z4852 u78 78) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2036,(R (R (R Z5493 u27 27) u91 91) u112 112),Z2036,Z2036⟩,⟨(R u57 Z2928 57),(R (R Z6706 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4116 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R Z5003 u15 15),Z1471,Z1471⟩,⟨Z2225,(R Z5757 u120 120),Z2225,Z2225⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6981 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z885,(R Z4522 u109 109),Z885,Z885⟩,⟨(R u1 Z1663 1),(R Z5154 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z5998,Z2560,Z2560⟩,⟨Z3443,(R Z7286 u64 64),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R (R Z7396 u64 64) u111 111),(R u1 Z18 1)⟩,⟨Z956,(R (R Z4622 u109 109) u112 112),Z956,Z956⟩,⟨Z1743,(R (R (R Z5215 u27 27) u91 91) u112 112),Z1743,Z1743⟩,⟨Z2645,(R Z6100 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z206 65),Z3737,(R (R Z7686 u64 64) u111 111),(R u65 Z206 65)⟩,⟨Z1117,(R Z4787 u78 78),Z1117,Z1117⟩,⟨Z1925,(R (R Z5429 u27 27) u91 91),Z1925,Z1925⟩,⟨(R u53 Z2759 53),(R Z6492 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3950,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1282 u91 91),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2086 57),Z5542,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),Z6767,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4240 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1508,(R (R Z5037 u15 15) u112 112),Z1508,Z1508⟩,⟨Z2267,Z5806,Z2267,Z2267⟩,⟨(R Z3261 u111 111),Z7083,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,(R Z7560 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4670 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R (R Z5285 u109 109) u112 112),Z1790,Z1790⟩,⟨Z2672,(R Z6168 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z264,Z3782,(R Z7720 u111 111),Z264⟩,⟨Z1136,(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),Z1136,Z1136⟩,⟨(R u110 Z1968 110),(R (R Z5462 u27 27) u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2817 53),(R Z6568 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z464,(R Z4025 u78 78),Z464,Z464⟩,⟨Z1328,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1328,Z1328⟩,⟨Z2152,(R (R Z5689 u112 112) u120 120),Z2152,Z2152⟩,⟨(R u57 Z3000 57),Z6832,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z745,(R (R Z4330 u27 27) u91 91),Z745,Z745⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5065 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u110 Z2391 110),(R (R Z5839 u112 112) u120 120),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3353,Z7131,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3644,Z7633,(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z4737 u15 15) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z5338,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6266,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z322,Z3829,(R Z7758 u64 64),Z322⟩,⟨Z1173,(R Z4838 u78 78),Z1173,Z1173⟩,⟨Z2016,(R (R (R (R Z5481 u27 27) u91 91) u109 109) u112 112),Z2016,Z2016⟩,⟨(R Z2883 u64 64),Z6654,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z526,(R Z4080 u15 15),Z526,Z526⟩,⟨(R Z1418 u27 27),(R (R (R Z4956 u15 15) u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2191,(R Z5731 u109 109),Z2191,Z2191⟩,⟨(R Z3078 u64 64),(R (R Z6882 u64 64) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4398,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1607 32),(R (R Z5096 u27 27) u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2426 u15 15),(R (R Z5869 u120 120) u124 124),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,Z7658,(R u68 Z166 68)⟩,⟨Z1088,(R Z4754 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1863 68),(R Z5401 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6422,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3866,(R Z7817 u64 64),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1205,(R Z4858 u78 78),Z1205,Z1205⟩,⟨Z2044,(R (R Z5497 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u121 Z2932 121),Z6719,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4122,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1479,(R Z5010 u15 15),Z1479,Z1479⟩,⟨(R Z2237 u111 111),(R Z5769 u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u110 Z3200 110),(R Z7008 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z895,Z4530,Z895,Z895⟩,⟨(R u65 Z1692 65),(R Z5162 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z6018 u111 111),Z2585,Z2585⟩,⟨Z3470,Z7333,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7356,(R u1 Z5 1)⟩,⟨Z908,(R Z4578 u124 124),Z908,Z908⟩,⟨Z1706,(R Z5176 u112 112),Z1706,Z1706⟩,⟨Z2606,Z6038,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z171 68),Z3715,Z7667,(R u68 Z171 68)⟩,⟨Z1098,(R Z4766 u78 78),Z1098,Z1098⟩,⟨(R u53 Z1877 53),(R Z5408 u120 120),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2748 117),Z6450,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3876,(R Z7832 u64 64),(R u68 Z367 68)⟩,⟨(R Z1231 u120 120),(R (R Z4865 u78 78) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2055,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z2055,Z2055⟩,⟨(R u121 Z2937 121),Z6736,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4161 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,(R (R Z5017 u15 15) u120 120),Z1496,Z1496⟩,⟨Z2242,(R Z5790 u109 109),Z2242,Z2242⟩,⟨(R Z3232 u64 64),(R (R Z7035 u64 64) u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,Z7510,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R Z4649 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1761,(R (R Z5220 u27 27) u91 91),Z1761,Z1761⟩,⟨Z2656,Z6122,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z214 65),Z3756,Z7692,(R u65 Z214 65)⟩,⟨Z1123,(R Z4793 u78 78),Z1123,Z1123⟩,⟨(R Z1948 u46 46),(R (R (R Z5447 u27 27) u91 91) u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),Z6514,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3987 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1302,Z1302⟩,⟨(R u57 Z2102 57),(R (R Z5559 u109 109) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2953 57),Z6777,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z654 16),Z4275,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u32 Z1514 32),(R (R Z5044 u15 15) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2290 u112 112),(R (R Z5818 u109 109) u112 112),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7107,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3615,Z7576,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4682 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,(R Z5297 u112 112),Z1803,Z1803⟩,⟨Z2680,Z6210,Z2680,Z2680⟩⟩,⟨⟨(R Z279 u78 78),Z3789,(R Z7726 u64 64),(R Z279 u78 78)⟩,⟨Z1157,(R (R (R Z4811 u27 27) u78 78) u91 91),Z1157,Z1157⟩,⟨Z1982,(R (R (R Z5469 u27 27) u91 91) u120 120),Z1982,Z1982⟩,⟨(R u53 Z2822 53),Z6602,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4038 u78 78) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,(R Z4904 u15 15),Z1335,Z1335⟩,⟨(R u110 Z2169 110),(R Z5695 u124 124),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 Z3013 57),Z6843,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R (R Z4343 u27 27) u91 91) u112 112),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 Z1557 32),(R (R Z5073 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R (R Z5847 u112 112) u120 120) u124 124),(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R u110 (R Z2400 u78 78) 110) u112 112)⟩,⟨Z3373,(R Z7157 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3671,(R Z7640 u111 111),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R Z5369 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z6350,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3835,(R Z7768 u64 64),Z330⟩,⟨Z1178,(R (R Z4845 u78 78) u120 120),Z1178,Z1178⟩,⟨(R Z2027 u111 111),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2917 57),(R Z6670 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4095 u15 15) u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2207,(R Z5743 u120 120),Z2207,Z2207⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6930,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4485 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5113,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5966,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3422,(R Z7237 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,Z7368,(R u1 Z11 1)⟩,⟨Z915,(R Z4594 u112 112),Z915,Z915⟩,⟨Z1724,(R Z5201 u112 112),Z1724,Z1724⟩,⟨Z2610,Z6062,Z2610,Z2610⟩⟩,⟨⟨Z175,Z3725,(R Z7675 u111 111),Z175⟩,⟨Z1105,(R Z4775 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1900 117),(R (R Z5421 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z6456,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3880,(R (R Z7841 u64 64) u111 111),(R Z384 u80 80)⟩,⟨Z1235,(R Z4870 u78 78),Z1235,Z1235⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R Z5507 u27 27) u91 91) u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2941 121),Z6740,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z609,(R Z4174 u120 120),Z609,Z609⟩,⟨Z1500,(R Z5024 u15 15),Z1500,Z1500⟩,⟨Z2254,(R Z5797 u112 112),Z2254,Z2254⟩,⟨Z3237,Z7056,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7521 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4656 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R Z5254 u120 120),Z1765,Z1765⟩,⟨Z2662,Z6140,Z2662,Z2662⟩⟩,⟨⟨Z228,Z3761,Z7699,Z228⟩,⟨Z1127,(R Z4797 u78 78),Z1127,Z1127⟩,⟨(R u110 Z1959 110),(R (R Z5452 u27 27) u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2788 117),Z6538,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R Z4889 u78 78),Z1315,Z1315⟩,⟨(R u121 Z2123 121),(R Z5574 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2977 121),Z6819,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z660,Z4291,Z660,Z660⟩,⟨Z1519,(R (R Z5054 u15 15) u124 124),Z1519,Z1519⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z5822 u109 109) u112 112),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3632,(R Z7596 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4698 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1814,(R (R Z5316 u27 27) u91 91),Z1814,Z1814⟩,⟨Z2690,(R Z6232 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R Z303 u15 15),Z3806,Z7735,(R Z303 u15 15)⟩,⟨Z1162,(R Z4816 u78 78),Z1162,Z1162⟩,⟨Z1998,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1998,Z1998⟩,⟨(R u117 Z2846 117),Z6622,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4047 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1339,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1339,Z1339⟩,⟨Z2176,(R Z5704 u120 120),Z2176,Z2176⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6862 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R (R Z4354 u27 27) u91 91) u120 120),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1594,(R Z5081 u112 112),Z1594,Z1594⟩,⟨Z2406,(R Z5852 u112 112),Z2406,Z2406⟩,⟨Z3380,(R Z7164 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,Z7644,(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),(R Z5383 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6370,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3858,(R Z7796 u64 64),(R u4 Z335 4)⟩,⟨Z1182,(R Z4849 u78 78),Z1182,Z1182⟩,⟨Z2032,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u120 120),Z2032,Z2032⟩,⟨(R u57 Z2922 57),(R Z6685 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4108 u15 15) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1464,(R Z4991 u15 15),Z1464,Z1464⟩,⟨Z2219,(R Z5754 u112 112),Z2219,Z2219⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6970 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z877,(R Z4502 u124 124),Z877,Z877⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5144 u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5986,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7277 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,Z7386,(R u1 Z15 1)⟩,⟨Z940,(R Z4606 u120 120),Z940,Z940⟩,⟨Z1735,(R (R Z5212 u27 27) u91 91),Z1735,Z1735⟩,⟨Z2634,Z6082,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z186 1),Z3732,Z7680,(R u1 Z186 1)⟩,⟨Z1114,(R (R Z4780 u78 78) u120 120),Z1114,Z1114⟩,⟨(R u117 Z1913 117),(R (R Z5426 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),(R Z6489 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3884,(R Z7848 u64 64),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R Z4875 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5528 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2945 121),(R Z6747 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z639,Z4230,Z639,Z639⟩,⟨(R u32 Z1504 32),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2261,Z5802,Z2261,Z2261⟩,⟨(R Z3258 u111 111),Z7062,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7555,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R Z4663 u112 112) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,Z5267,Z1787,Z1787⟩,⟨Z2667,(R Z6158 u111 111),Z2667,Z2667⟩⟩,⟨⟨Z250,Z3776,(R Z7704 u64 64),Z250⟩,⟨Z1131,(R (R (R Z4803 u27 27) u78 78) u91 91),Z1131,Z1131⟩,⟨(R u110 Z1964 110),(R (R Z5459 u27 27) u91 91),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2808 53),Z6550,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z459,(R Z4013 u78 78),Z459,Z459⟩,⟨Z1322,(R (R Z4894 u78 78) u120 120),Z1322,Z1322⟩,⟨Z2138,(R Z5665 u112 112),Z2138,Z2138⟩,⟨(R u121 Z2981 121),(R Z6828 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z669,(R (R Z4314 u27 27) u91 91),Z669,Z669⟩,⟨Z1535,Z5061,Z1535,Z1535⟩,⟨(R Z2319 u46 46),(R (R (R Z5832 u109 109) u120 120) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,Z7126,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,(R Z7626 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4733 u15 15) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R (R (R Z5320 u27 27) u91 91) u112 112),Z1818,Z1818⟩,⟨(R Z2716 u124 124),Z6250,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z316,Z3826,(R Z7753 u64 64),Z316⟩,⟨Z1167,(R (R Z4822 u78 78) u120 120),Z1167,Z1167⟩,⟨Z2009,(R (R (R Z5478 u27 27) u91 91) u124 124),Z2009,Z2009⟩,⟨Z2878,Z6634,Z2878,Z2878⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z4064 u15 15) u27 27) u91 91),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1407 32),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2182,(R Z5718 u112 112),Z2182,Z2182⟩,⟨(R Z3074 u64 64),(R Z6873 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4367 u27 27) u91 91),Z811,Z811⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5093 u27 27) u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2413,(R Z5860 u124 124),Z2413,Z2413⟩,⟨Z3386,(R Z7172 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3690,(R Z7649 u111 111),(R u68 Z163 68)⟩,⟨Z1077,(R Z4751 u78 78),Z1077,Z1077⟩,⟨(R u68 Z1859 68),(R Z5396 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3862,Z7806,(R u16 (R u4 Z345 4) 16)⟩,⟨(R u32 Z1197 32),(R Z4853 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2038,(R (R Z5494 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u57 Z2929 57),(R (R Z6708 u64 64) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4118 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,(R (R Z5004 u15 15) u109 109),Z1472,Z1472⟩,⟨Z2230,(R Z5758 u124 124),Z2230,Z2230⟩,⟨(R Z3183 u46 46),Z6982,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z887,(R Z4525 u112 112),Z887,Z887⟩,⟨(R u1 Z1666 1),(R Z5157 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6002,Z2576,Z2576⟩,⟨Z3445,(R (R Z7291 u64 64) u111 111),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7397 u64 64),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R Z4626 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1744,(R (R Z5216 u27 27) u91 91),Z1744,Z1744⟩,⟨Z2646,Z6102,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z207 65),Z3738,(R Z7687 u64 64),(R u65 Z207 65)⟩,⟨Z1118,(R Z4788 u78 78),Z1118,Z1118⟩,⟨Z1928,(R (R Z5443 u27 27) u91 91),Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z6494,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3954,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R (R Z4880 u78 78) u109 109) u124 124),Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R Z5544 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),Z6768,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4242 u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1510,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1510,Z1510⟩,⟨Z2268,(R Z5807 u120 120),Z2268,Z2268⟩,⟨(R Z3263 u111 111),Z7085,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,(R (R Z7565 u64 64) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4674,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1796,(R Z5293 u112 112),Z1796,Z1796⟩,⟨Z2673,Z6190,Z2673,Z2673⟩⟩,⟨⟨Z270,Z3783,Z7721,Z270⟩,⟨Z1137,(R (R (R Z4807 u27 27) u78 78) u91 91),Z1137,Z1137⟩,⟨(R u110 Z1970 110),(R (R Z5463 u27 27) u91 91),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2818 53),Z6570,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z466,(R Z4026 u78 78),Z466,Z466⟩,⟨Z1329,(R (R Z4900 u78 78) u120 120),Z1329,Z1329⟩,⟨(R Z2157 u46 46),(R Z5691 u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3001 57),Z6837,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z748,(R (R Z4334 u27 27) u91 91),Z748,Z748⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5066 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R Z5842 u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,⟨Z3355,(R Z7134 u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3645,Z7635,(R u4 Z146 4)⟩,⟨(R u53 Z1039 53),(R (R Z4739 u15 15) u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1828 4),Z5352,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z6270,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z323,Z3830,(R Z7760 u111 111),Z323⟩,⟨Z1174,(R Z4840 u78 78),Z1174,Z1174⟩,⟨Z2022,(R (R (R Z5482 u27 27) u91 91) u109 109),Z2022,Z2022⟩,⟨(R Z2884 u64 64),(R Z6661 u111 111),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z532,(R Z4082 u15 15),Z532,Z532⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4957 u15 15) u27 27) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2194,(R Z5732 u112 112),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4406 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),(R (R Z5097 u27 27) u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2459,Z5923,Z2459,Z2459⟩,⟨Z3415,(R Z7226 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3707,(R Z7659 u64 64),(R u68 Z167 68)⟩,⟨Z1090,(R Z4759 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1864 68),(R Z5402 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z6426,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3868,Z7821,(R u16 (R u4 Z352 4) 16)⟩,⟨Z1209,(R Z4859 u78 78),Z1209,Z1209⟩,⟨Z2047,(R (R Z5498 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u121 Z2933 121),Z6725,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4124,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1481,(R Z5011 u15 15),Z1481,Z1481⟩,⟨(R Z2238 u111 111),(R (R Z5770 u112 112) u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u110 Z3203 110),(R Z7015 u64 64),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z897,(R Z4540 u120 120),Z897,Z897⟩,⟨(R u65 Z1694 65),Z5164,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2599,Z6022,Z2599,Z2599⟩,⟨Z3471,(R Z7342 u64 64),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7357,(R u1 Z7 1)⟩,⟨Z911,(R Z4579 u124 124),Z911,Z911⟩,⟨Z1712,(R Z5177 u112 112),Z1712,Z1712⟩,⟨Z2607,Z6046,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z172 68),Z3716,Z7671,(R u68 Z172 68)⟩,⟨Z1100,(R (R (R Z4769 u27 27) u78 78) u91 91),Z1100,Z1100⟩,⟨(R u53 Z1879 53),(R Z5409 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z6453,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,Z7835,(R u68 Z372 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4867 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2056,(R (R (R Z5504 u27 27) u91 91) u120 120),Z2056,Z2056⟩,⟨(R u121 Z2938 121),Z6737,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4162 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,(R (R Z5018 u15 15) u124 124),Z1497,Z1497⟩,⟨Z2243,(R (R Z5792 u109 109) u120 120),Z2243,Z2243⟩,⟨(R Z3233 u64 64),(R Z7036 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R Z7511 u64 64),(R u65 Z26 65)⟩,⟨Z970,(R Z4650 u112 112),Z970,Z970⟩,⟨Z1762,(R Z5228 u112 112),Z1762,Z1762⟩,⟨Z2659,Z6126,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3758,(R Z7694 u111 111),(R u65 Z218 65)⟩,⟨Z1124,(R Z4794 u78 78),Z1124,Z1124⟩,⟨(R u110 Z1952 110),(R (R Z5449 u27 27) u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2785 117),Z6526,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z3989 u27 27) u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1305,Z1305⟩,⟨(R u121 Z2112 121),(R (R Z5568 u112 112) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2954 57),(R Z6778 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4285 u112 112),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨(R u32 Z1515 32),(R (R Z5048 u15 15) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5819 u109 109) u112 112) u120 120),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7108,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3619,(R Z7577 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4683 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,Z5298,Z1805,Z1805⟩,⟨Z2681,Z6214,Z2681,Z2681⟩⟩,⟨⟨(R Z280 u78 78),Z3797,(R Z7730 u111 111),(R Z280 u78 78)⟩,⟨Z1158,(R (R (R Z4812 u27 27) u78 78) u91 91),Z1158,Z1158⟩,⟨Z1984,(R (R (R Z5470 u27 27) u91 91) u124 124),Z1984,Z1984⟩,⟨(R u117 Z2843 117),Z6606,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4039 u78 78) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1336,(R (R Z4914 u15 15) u112 112),Z1336,Z1336⟩,⟨(R u110 Z2173 110),(R Z5698 u120 120),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u121 Z3036 121),(R Z6845 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R (R Z4344 u27 27) u91 91) u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 Z1562 32),Z5074,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2402,(R (R Z5848 u112 112) u120 120),Z2402,Z2402⟩,⟨Z3375,(R Z7160 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3672,Z7641,(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4744 u15 15) u78 78) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R Z5375 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6354,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z332,Z3837,(R Z7784 u111 111),Z332⟩,⟨Z1179,(R (R Z4846 u78 78) u124 124),Z1179,Z1179⟩,⟨(R Z2028 u111 111),(R (R (R Z5487 u27 27) u91 91) u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2918 57),(R Z6672 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z546,(R Z4098 u15 15),Z546,Z546⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z4964 u15 15) u27 27) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2210,(R (R Z5747 u120 120) u124 124),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4486 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1617 32),(R Z5131 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5974,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z7247 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7381,(R u1 Z12 1)⟩,⟨Z916,(R Z4596 u112 112),Z916,Z916⟩,⟨Z1726,(R (R Z5208 u27 27) u91 91),Z1726,Z1726⟩,⟨Z2611,Z6070,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3726,Z7676,(R u1 Z176 1)⟩,⟨Z1108,(R (R Z4776 u78 78) u109 109),Z1108,Z1108⟩,⟨(R u117 Z1903 117),(R (R Z5422 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z6462,Z2753,Z2753⟩⟩,⟨⟨Z387,Z3881,(R Z7842 u64 64),Z387⟩,⟨(R u57 Z1242 57),(R Z4871 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2078 u112 112),(R (R Z5508 u27 27) u91 91),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2942 121),Z6742,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4178 u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1501 32),(R Z5028 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2256,(R (R Z5798 u112 112) u120 120),Z2256,Z2256⟩,⟨Z3242,Z7057,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R Z7530 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4657 u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1773,(R Z5261 u112 112),Z1773,Z1773⟩,⟨Z2663,Z6142,Z2663,Z2663⟩⟩,⟨⟨Z242,Z3762,Z7700,Z242⟩,⟨Z1128,(R (R (R Z4799 u27 27) u78 78) u91 91),Z1128,Z1128⟩,⟨(R u110 Z1961 110),(R (R Z5453 u27 27) u91 91),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2789 117),Z6542,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,(R Z3994 u78 78),Z436,Z436⟩,⟨Z1316,(R (R Z4890 u78 78) u120 120),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z5657,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2978 121),Z6823,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4298 u120 120),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1520,(R (R Z5055 u15 15) u124 124),Z1520,Z1520⟩,⟨Z2310,(R Z5823 u109 109),Z2310,Z2310⟩,⟨Z3331,Z7116,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3633,(R Z7604 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4699 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,(R (R Z5317 u27 27) u91 91),Z1815,Z1815⟩,⟨(R (R Z2713 u120 120) u124 124),Z6238,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z304,Z3808,Z7736,Z304⟩,⟨Z1163,(R Z4817 u78 78),Z1163,Z1163⟩,⟨Z2001,(R (R (R Z5474 u27 27) u91 91) u112 112),Z2001,Z2001⟩,⟨(R u117 Z2847 117),(R Z6626 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z493,(R Z4052 u15 15),Z493,Z493⟩,⟨Z1340,(R Z4926 u15 15),Z1340,Z1340⟩,⟨Z2177,(R Z5710 u112 112),Z2177,Z2177⟩,⟨Z3066,(R Z6868 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1595,Z5086,Z1595,Z1595⟩,⟨Z2407,(R Z5854 u124 124),Z2407,Z2407⟩,⟨Z3382,Z7165,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,Z7645,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4748 u15 15) u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z5387 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z6378,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3859,Z7797,(R u16 (R u4 Z339 4) 16)⟩,⟨(R u32 Z1184 32),(R Z4850 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2033,(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R Z6686 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4110 u15 15) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R (R Z4995 u15 15) u112 112),Z1469,Z1469⟩,⟨Z2223,Z5755,Z2223,Z2223⟩,⟨(R Z3180 u64 64),Z6972,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z879,Z4506,Z879,Z879⟩,⟨(R (R u32 Z1628 32) u64 64),Z5148,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5990,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7282 u64 64),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R Z7387 u64 64),(R u1 Z16 1)⟩,⟨(R Z941 u27 27),(R Z4610 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1736,(R (R Z5213 u27 27) u91 91),Z1736,Z1736⟩,⟨Z2635,Z6094,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z192 1),Z3733,(R Z7681 u64 64),(R u1 Z192 1)⟩,⟨Z1115,(R (R (R Z4784 u27 27) u78 78) u91 91),Z1115,Z1115⟩,⟨(R Z1919 u109 109),(R (R (R Z5427 u27 27) u91 91) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2757 53),(R Z6490 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3885,(R (R Z7852 u64 64) u111 111),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5535 u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z2946,Z6752,Z2946,Z2946⟩⟩,⟨⟨(R Z646 u78 78),Z4235,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1505,(R (R Z5034 u15 15) u109 109),Z1505,Z1505⟩,⟨Z2264,(R Z5803 u120 120),Z2264,Z2264⟩,⟨Z3259,Z7066,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7556 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z4665 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R Z5278 u112 112),Z1788,Z1788⟩,⟨Z2668,Z6162,Z2668,Z2668⟩⟩,⟨⟨Z251,Z3778,(R Z7711 u64 64),Z251⟩,⟨Z1134,(R (R (R Z4804 u27 27) u78 78) u91 91),Z1134,Z1134⟩,⟨(R u110 Z1965 110),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2809 53),(R Z6558 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z461,(R Z4015 u78 78),Z461,Z461⟩,⟨Z1325,(R (R Z4895 u78 78) u124 124),Z1325,Z1325⟩,⟨Z2140,(R Z5673 u112 112),Z2140,Z2140⟩,⟨(R u121 Z2982 121),Z6829,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z742,(R (R Z4322 u27 27) u91 91),Z742,Z742⟩,⟨Z1544,Z5062,Z1544,Z1544⟩,⟨(R Z2320 u46 46),(R (R Z5833 u109 109) u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,(R Z7127 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,(R (R Z7631 u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4735 u15 15) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R (R Z5326 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6254,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z317,Z3827,Z7754,Z317⟩,⟨Z1169,(R (R Z4823 u78 78) u124 124),Z1169,Z1169⟩,⟨Z2010,(R (R Z5479 u27 27) u91 91),Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z6646,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z520,(R Z4068 u15 15),Z520,Z520⟩,⟨Z1409,(R (R (R Z4954 u15 15) u27 27) u91 91),Z1409,Z1409⟩,⟨Z2186,Z5724,Z2186,Z2186⟩,⟨(R Z3075 u64 64),Z6876,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4382,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R (R Z5094 u27 27) u91 91) u109 109),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2415,(R Z5864 u120 120),Z2415,Z2415⟩,⟨Z3390,(R Z7187 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,Z7650,(R u68 Z164 68)⟩,⟨Z1082,(R Z4752 u78 78),Z1082,Z1082⟩,⟨(R u68 Z1860 68),(R Z5398 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6410,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3863,(R Z7807 u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1200 32),(R (R Z4855 u78 78) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2040,(R (R (R Z5495 u27 27) u91 91) u120 120),Z2040,Z2040⟩,⟨(R u121 Z2930 121),(R Z6710 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4119 u15 15),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1474,(R (R Z5005 u15 15) u112 112),Z1474,Z1474⟩,⟨Z2235,(R (R Z5764 u109 109) u120 120),Z2235,Z2235⟩,⟨(R u110 Z3196 110),(R Z6991 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z888,(R Z4526 u112 112),Z888,Z888⟩,⟨Z1680,(R Z5158 u112 112),Z1680,Z1680⟩,⟨Z2581,Z6006,Z2581,Z2581⟩,⟨Z3446,(R Z7292 u64 64),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R Z7500 u64 64),(R u65 Z21 65)⟩,⟨Z966,(R (R Z4634 u109 109) u120 120),Z966,Z966⟩,⟨Z1746,(R (R Z5217 u27 27) u91 91),Z1746,Z1746⟩,⟨Z2647,Z6106,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z208 65),Z3739,Z7688,(R u65 Z208 65)⟩,⟨Z1119,(R Z4789 u78 78),Z1119,Z1119⟩,⟨Z1931,(R (R Z5444 u27 27) u91 91),Z1931,Z1931⟩,⟨(R u53 Z2761 53),Z6502,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3963 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R (R Z4882 u78 78) u109 109),Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R Z5548 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),Z6769,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4254 u27 27) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1511 32),(R (R Z5040 u15 15) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2270,(R Z5808 u124 124),Z2270,Z2270⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7087,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,(R Z7566 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4676,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1797,(R (R Z5294 u112 112) u120 120),Z1797,Z1797⟩,⟨Z2675,Z6194,Z2675,Z2675⟩⟩,⟨⟨(R Z275 u78 78),Z3784,(R Z7722 u64 64),(R Z275 u78 78)⟩,⟨Z1146,(R (R (R Z4808 u27 27) u78 78) u91 91),Z1146,Z1146⟩,⟨Z1973,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1973,Z1973⟩,⟨(R u53 Z2819 53),Z6578,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z469,(R Z4027 u78 78),Z469,Z469⟩,⟨Z1330,(R (R Z4901 u78 78) u124 124),Z1330,Z1330⟩,⟨(R Z2159 u46 46),(R Z5692 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3002 57),(R Z6838 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z752 u80 80),(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5070 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R Z5843 u112 112) u120 120),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,⟨Z3357,Z7135,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3647,Z7636,(R u4 Z147 4)⟩,⟨(R u117 Z1053 117),(R (R Z4740 u15 15) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R Z5356 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6274,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z327,Z3831,Z7761,Z327⟩,⟨Z1175,(R (R Z4841 u78 78) u109 109),Z1175,Z1175⟩,⟨(R Z2024 u111 111),(R (R (R Z5483 u27 27) u91 91) u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2885 u64 64),(R Z6662 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4090 u15 15) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R (R Z4959 u15 15) u27 27) u91 91) u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2196,(R Z5733 u112 112),Z2196,Z2196⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4410 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R (R Z5098 u27 27) u91 91) u120 120),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u16 Z2461 16),Z5954,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3417,Z7227,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3708,Z7662,(R u68 Z168 68)⟩,⟨Z1093,(R (R Z4761 u78 78) u112 112),Z1093,Z1093⟩,⟨Z1865,Z5403,Z1865,Z1865⟩,⟨(R u117 Z2744 117),Z6430,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3873,(R Z7822 u64 64),(R u4 Z353 4)⟩,⟨Z1211,(R (R Z4861 u78 78) u112 112),Z1211,Z1211⟩,⟨Z2050,(R (R (R Z5499 u27 27) u91 91) u120 120),Z2050,Z2050⟩,⟨(R u121 Z2934 121),(R Z6730 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4126,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1485,(R (R Z5014 u15 15) u112 112),Z1485,Z1485⟩,⟨Z2239,(R (R Z5783 u120 120) u124 124),Z2239,Z2239⟩,⟨(R u110 Z3204 110),(R Z7021 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z899,(R Z4542 u124 124),Z899,Z899⟩,⟨(R u65 Z1698 65),(R (R Z5165 u109 109) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,(R Z6026 u64 64),Z2600,Z2600⟩,⟨Z3472,Z7343,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7360,(R u1 Z8 1)⟩,⟨Z913,(R Z4590 u109 109),Z913,Z913⟩,⟨Z1720,(R Z5188 u120 120),Z1720,Z1720⟩,⟨Z2608,Z6050,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z173 68),Z3718,(R Z7672 u64 64),(R u68 Z173 68)⟩,⟨Z1103,(R Z4772 u78 78),Z1103,Z1103⟩,⟨(R u53 Z1885 53),(R (R Z5412 u120 120) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z6454,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3878,(R Z7836 u64 64),(R u68 Z373 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4868 u78 78) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2057,(R (R (R Z5505 u27 27) u91 91) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2939 121),Z6738,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4164 u112 112),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1498,(R (R Z5021 u15 15) u109 109),Z1498,Z1498⟩,⟨Z2245,(R Z5795 u109 109),Z2245,Z2245⟩,⟨(R Z3234 u64 64),Z7042,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7512,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z4651 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1763,Z5247,Z1763,Z1763⟩,⟨Z2660,Z6130,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3759,Z7695,(R u65 Z219 65)⟩,⟨Z1125,(R (R Z4795 u78 78) u120 120),Z1125,Z1125⟩,⟨Z1954,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2786 117),(R Z6530 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,(R (R Z4887 u78 78) u112 112),Z1310,Z1310⟩,⟨(R u121 Z2117 121),(R Z5570 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2955 57),(R Z6805 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z657,(R Z4288 u112 112),Z657,Z657⟩,⟨(R u32 Z1516 32),(R Z5050 u15 15),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2292 u124 124),(R (R (R Z5820 u109 109) u112 112) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7109,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7586,Z88⟩,⟨(R u68 Z1012 68),(R Z4694 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1808,(R Z5308 u120 120),Z1808,Z1808⟩,⟨Z2683,Z6226,Z2683,Z2683⟩⟩,⟨⟨Z281,Z3801,(R (R Z7731 u64 64) u111 111),Z281⟩,⟨Z1160,(R Z4814 u78 78),Z1160,Z1160⟩,⟨Z1986,(R (R Z5471 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u117 Z2844 117),Z6610,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z490,(R Z4045 u78 78),Z490,Z490⟩,⟨Z1337,(R (R Z4917 u15 15) u120 120),Z1337,Z1337⟩,⟨(R u110 Z2174 110),(R Z5699 u124 124),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u121 Z3037 121),Z6846,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4346 u27 27) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1568,Z5076,Z1568,Z1568⟩,⟨Z2403,(R (R Z5849 u112 112) u120 120),Z2403,Z2403⟩,⟨Z3376,Z7161,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3674,(R Z7642 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R (R Z4745 u15 15) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R Z5379 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z6358,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z333,Z3839,(R Z7786 u64 64),Z333⟩,⟨Z1180,(R Z4847 u78 78),Z1180,Z1180⟩,⟨(R Z2029 u111 111),(R (R (R Z5488 u27 27) u91 91) u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2920 57),(R Z6678 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4104 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,(R (R Z4972 u15 15) u112 112),Z1447,Z1447⟩,⟨Z2212,(R Z5748 u120 120),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z859,Z4490,Z859,Z859⟩,⟨(R u32 (R u16 Z1618 16) 32),(R Z5134 u120 120),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5978,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z7256 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R Z7382 u64 64),(R u1 Z13 1)⟩,⟨Z917,Z4598,Z917,Z917⟩,⟨Z1729,(R (R Z5210 u27 27) u91 91),Z1729,Z1729⟩,⟨Z2613,Z6074,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3727,(R Z7677 u64 64),(R u1 Z180 1)⟩,⟨Z1110,(R (R Z4777 u78 78) u112 112),Z1110,Z1110⟩,⟨(R u117 Z1907 117),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6470,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R Z7846 u111 111),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z4872 u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2079 u120 120),Z5521,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2943 121),(R Z6745 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4182,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 Z1502 32),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2258,(R Z5800 u112 112),Z2258,Z2258⟩,⟨Z3244,Z7058,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R Z7545 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R (R Z4658 u112 112) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1777,(R Z5264 u120 120),Z1777,Z1777⟩,⟨Z2665,Z6146,Z2665,Z2665⟩⟩,⟨⟨Z248,Z3763,(R Z7702 u111 111),Z248⟩,⟨Z1129,(R (R (R Z4801 u27 27) u78 78) u91 91),Z1129,Z1129⟩,⟨Z1962,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1962,Z1962⟩,⟨Z2806,Z6546,Z2806,Z2806⟩⟩,⟨⟨Z440,(R Z4005 u78 78),Z440,Z440⟩,⟨Z1317,(R (R Z4891 u78 78) u124 124),Z1317,Z1317⟩,⟨(R Z2131 u109 109),(R Z5660 u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2979 121),Z6824,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z664 16),(R Z4302 u124 124),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1531,(R Z5056 u15 15),Z1531,Z1531⟩,⟨(R Z2316 u46 46),(R (R Z5825 u109 109) u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,(R Z7117 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3635,(R Z7622 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z4714 u120 120),Z1018,Z1018⟩,⟨Z1816,(R (R Z5318 u27 27) u91 91),Z1816,Z1816⟩,⟨(R (R Z2714 u120 120) u124 124),Z6242,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R Z306 u15 15),Z3809,(R Z7740 u64 64),(R Z306 u15 15)⟩,⟨Z1164,(R (R Z4818 u78 78) u109 109),Z1164,Z1164⟩,⟨Z2004,(R (R Z5476 u27 27) u91 91),Z2004,Z2004⟩,⟨(R u117 Z2848 117),(R Z6628 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4056 u15 15),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1394,(R (R Z4933 u15 15) u120 120),Z1394,Z1394⟩,⟨Z2178,(R Z5713 u120 120),Z2178,Z2178⟩,⟨Z3072,(R Z6871 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4362 u27 27) u91 91),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1599,(R (R Z5088 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2409,Z5855,Z2409,Z2409⟩,⟨Z3384,(R Z7166 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,Z7646,(R u68 Z161 68)⟩,⟨Z1070,(R (R Z4749 u15 15) u78 78),Z1070,Z1070⟩,⟨(R u68 Z1854 68),Z5389,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6394,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3860,Z7801,(R u4 Z340 4)⟩,⟨Z1186,(R (R Z4851 u78 78) u109 109),Z1186,Z1186⟩,⟨Z2035,(R (R (R Z5492 u27 27) u91 91) u112 112),Z2035,Z2035⟩,⟨(R u57 Z2927 57),(R Z6702 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4112 u15 15) u124 124),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1470,(R Z4997 u15 15),Z1470,Z1470⟩,⟨Z2224,Z5756,Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),Z6976,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z882,Z4518,Z882,Z882⟩,⟨Z1659,(R Z5153 u120 120),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5994,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,(R Z7284 u111 111),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R Z7391 u64 64),(R u1 Z17 1)⟩,⟨(R Z942 u27 27),(R Z4611 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1738,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1738,Z1738⟩,⟨Z2639,(R Z6098 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3735,(R Z7685 u111 111),(R u65 Z202 65)⟩,⟨Z1116,(R Z4785 u78 78),Z1116,Z1116⟩,⟨Z1924,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z6491 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3886,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R (R Z4877 u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z5538 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6763 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4238 u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1506,(R (R Z5035 u15 15) u109 109),Z1506,Z1506⟩,⟨Z2266,(R Z5804 u124 124),Z2266,Z2266⟩,⟨(R Z3260 u111 111),(R Z7067 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,Z7559,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4666 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R Z5281 u120 120),Z1789,Z1789⟩,⟨Z2671,(R Z6166 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z254,Z3780,Z7718,Z254⟩,⟨Z1135,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),Z1135,Z1135⟩,⟨Z1966,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z6562,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z462,(R (R Z4023 u78 78) u112 112),Z462,Z462⟩,⟨Z1326,(R Z4897 u78 78),Z1326,Z1326⟩,⟨Z2151,(R Z5687 u112 112),Z2151,Z2151⟩,⟨Z2999,Z6830,Z2999,Z2999⟩⟩,⟨⟨Z743,(R (R Z4326 u27 27) u91 91),Z743,Z743⟩,⟨(R (R Z1547 u78 78) u96 96),Z5064,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2321,(R Z5838 u112 112),Z2321,Z2321⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,(R Z7632 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1036 53),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),(R Z5333 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6262,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z321,Z3828,(R Z7756 u111 111),Z321⟩,⟨Z1172,(R Z4824 u78 78),Z1172,Z1172⟩,⟨Z2013,(R (R Z5480 u27 27) u91 91),Z2013,Z2013⟩,⟨(R Z2881 u64 64),(R Z6650 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z523,(R Z4078 u15 15),Z523,Z523⟩,⟨(R u32 Z1413 32),(R (R (R Z4955 u15 15) u27 27) u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2189,(R (R Z5725 u109 109) u112 112),Z2189,Z2189⟩,⟨(R Z3077 u64 64),(R Z6877 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4393 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5095 u27 27) u91 91) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2418,(R Z5866 u124 124),Z2418,Z2418⟩,⟨Z3412,(R Z7214 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R Z7651 u64 64),(R u68 Z165 68)⟩,⟨Z1087,(R (R (R Z4753 u27 27) u78 78) u91 91),Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R (R Z5399 u112 112) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6418,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3864,(R (R Z7816 u64 64) u111 111),(R u4 Z347 4)⟩,⟨(R u32 Z1202 32),(R (R Z4856 u78 78) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2042,(R (R (R Z5496 u27 27) u91 91) u124 124),Z2042,Z2042⟩,⟨(R u121 Z2931 121),(R Z6712 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4120 u15 15),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1476,(R (R Z5009 u15 15) u124 124),Z1476,Z1476⟩,⟨(R Z2236 u111 111),(R Z5768 u112 112),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u110 Z3198 110),(R Z7000 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨Z890,Z4529,Z890,Z890⟩,⟨(R u65 Z1689 65),(R Z5161 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6010,Z2582,Z2582⟩,⟨Z3469,Z7332,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7501,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R (R Z4638 u109 109) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1755,(R (R (R Z5218 u27 27) u91 91) u120 120),Z1755,Z1755⟩,⟨Z2648,Z6114,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z212 65),Z3741,Z7689,(R u65 Z212 65)⟩,⟨Z1121,(R (R Z4791 u78 78) u109 109),Z1121,Z1121⟩,⟨Z1937,(R (R Z5445 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z6506,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3975 u15 15) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,(R (R Z4883 u78 78) u112 112),Z1299,Z1299⟩,⟨(R u57 Z2097 57),(R Z5551 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2951 57),Z6773,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4258,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1512 32),(R (R Z5041 u15 15) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2272,(R (R Z5811 u120 120) u124 124),Z2272,Z2272⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7094 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,Z7567,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4678 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R (R Z5295 u112 112) u124 124),Z1799,Z1799⟩,⟨Z2677,Z6202,Z2677,Z2677⟩⟩,⟨⟨(R Z276 u78 78),Z3786,(R Z7724 u111 111),(R Z276 u78 78)⟩,⟨Z1151,(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z1151,Z1151⟩,⟨Z1977,(R (R (R Z5466 u27 27) u91 91) u112 112),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z6594,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z476,(R (R Z4034 u78 78) u120 120),Z476,Z476⟩,⟨Z1331,(R (R Z4902 u78 78) u124 124),Z1331,Z1331⟩,⟨(R u110 Z2163 110),Z5693,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u57 Z3010 57),Z6839,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R (R Z4341 u27 27) u91 91) u112 112),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1553,Z5071,Z1553,Z1553⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R Z5844 u112 112) u124 124),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨Z3359,(R Z7136 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3649,Z7637,(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z4741 u15 15) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R Z5359 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6286,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z328,Z3832,(R Z7762 u64 64),Z328⟩,⟨Z1176,(R (R Z4842 u78 78) u112 112),Z1176,Z1176⟩,⟨(R Z2025 u111 111),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2914 57),Z6666,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z541,(R (R Z4092 u15 15) u109 109),Z541,Z541⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z4960 u15 15) u27 27) u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2197,(R (R Z5734 u112 112) u120 120),Z2197,Z2197⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6904,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4414,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u16 Z2463 16),Z5958,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3418,Z7228,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3710,Z7665,(R u68 Z169 68)⟩,⟨Z1095,(R (R Z4764 u78 78) u120 120),Z1095,Z1095⟩,⟨Z1871,(R Z5404 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z6442,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R Z7826 u64 64),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R Z4862 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2052,(R (R (R Z5500 u27 27) u91 91) u124 124),Z2052,Z2052⟩,⟨(R u121 Z2935 121),Z6732,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4130 u27 27) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1487,(R Z5015 u15 15),Z1487,Z1487⟩,⟨(R Z2240 u111 111),(R Z5784 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3206,(R Z7026 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z901,Z4566,Z901,Z901⟩,⟨(R u65 Z1700 65),(R Z5171 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R Z6028 u64 64),Z2601,Z2601⟩,⟨Z3475,(R Z7352 u64 64),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37402 ok37402)
