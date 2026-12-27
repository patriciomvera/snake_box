import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s27347 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 3288686631) (lf 9150395800859894513704) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412361) (lf 116007603994632) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 90169885884436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 5100634147) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 123151745384492) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 122606955462698) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 1062946279820984368) (lf 17114800375) (lf 17114800375))) (node (node (lf 450583) (lf 1008916280780783688) (lf 450583) (lf 450583)) (node (lf 4362592311) (lf 9298023804341949300790) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1062937482117349384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 129753378816036) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 7379508364282998194206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503843527) (lf 8855365006862502707272) (lf 15503843527) (lf 15503843527)) (node (lf 128108474212521) (lf 6567833600744187363340) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342661) (lf 130853695766576) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449403407) (lf 8265042157312772997160) (lf 7449403407) (lf 7449403407)) (node (lf 132505178595529) (lf 950363984375562252) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 801722101290909716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 122887) (lf 138549404860460) (lf 122887) (lf 122887)) (node (lf 1098981675319459988) (lf 1080987063388209196) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007691) (lf 129756532932664) (lf 1007691) (lf 1007691)) (node (lf 136905708437736) (lf 1540256) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671579283) (lf 1135020368882270286) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 1116992771199762486) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 97865662087176) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 6567833617236861780010) (lf 3473689) (lf 3473689))) (node (node (lf 26940786663433) (lf 864777994974527518) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 1080977167783411788) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1062952875548573708) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 130854501072952) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 864777994370547742) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 1080962874132037676) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 950367283447365652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 104463537258516) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5436219407) (lf 1135014320561684532) (lf 5436219407) (lf 5436219407)) (node (lf 3825655861) (lf 864790090139303988) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1071972722945146948) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 91270471270436) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014166282383) (lf 1135030262339436640) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421873) (lf 8855337980866691924032) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547813) (lf 8707529812508821061644) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 936852087995236394) (lf 3326245) (lf 3326245))) (node (node (lf 97318121824393) (lf 1116979577060163614) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 1008919572671791182) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135039063399416036) (lf 792721504877281294) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375457) (lf 129755123646526) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92368171745412) (lf 1135014319085289502) (lf 92368171745412) (lf 92368171745412)) (node (lf 92487031301390908245950482) (lf 105558753935404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023641) (lf 1004399484933111844) (lf 2023641) (lf 2023641)) (node (lf 136905641205941) (lf 792724804620124198) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704425491) (lf 107215269232704) (lf 5704425491) (lf 5704425491)) (node (lf 4228276267) (lf 1144013269855010868) (lf 4228276267) (lf 4228276267)) (node (lf 2089183) (lf 630578718380752904) (lf 2089183) (lf 2089183)) (node (lf 1139548160517701820) (lf 801730897383931940) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351843) (lf 9297915704756752678942) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 1116998268757901376) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 738667308461096972) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 855780690384846896) (lf 3359035) (lf 3359035))) (node (node (lf 15704875170) (lf 9372026940224896368670) (lf 15704875170) (lf 15704875170)) (node (lf 100948774286038799349235726) (lf 1135043453861691476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927759) (lf 738678309751390228) (lf 7449927759) (lf 7449927759)) (lf 3195245)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 4228259879) (lf 819747496795750440) (lf 4228259879) (lf 4228259879)) (node (lf 7583965263) (lf 1062965519663857672) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 6567806583544469602324) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 368653) (lf 5637693484) (lf 368653) (lf 368653)) (node (lf 103915996995733) (lf 139646433067052) (lf 103915996995733) (lf 103915996995733)) (node (lf 729161) (lf 122607358115888) (lf 729161) (lf 729161)) (node (lf 16577880247) (lf 97867272749106) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 5637767203) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 8855337975369133785142) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 7010510420318724866056) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 93469628776486) (lf 3326211) (lf 3326211))) (node (node (lf 6912663591) (lf 9150395795362336374814) (lf 6912663591) (lf 6912663591)) (node (lf 57729259987013) (lf 1008916274136907848) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 8781442889593360089100) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424585) (lf 1062947375842525234) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 13086916643) (lf 4630585349) (lf 4630585349)) (node (lf 401453) (lf 1080956277062533160) (lf 401453) (lf 401453)) (node (lf 1080987069898670280) (lf 9395920908) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 9002812830075578630164) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 647183) (lf 139648916504620) (lf 647183) (lf 647183)) (node (lf 34638307680295) (lf 1117024657037197356) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810635) (lf 1728568) (lf 1810635) (lf 1810635)) (node (lf 136905574121688) (lf 1071964474192019524) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 156136825323532) (lf 123151745450051) (lf 156136825323532) (lf 156136825323532)) (node (lf 105565935550622) (lf 9150593966940080570422) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852630117) (lf 104462731952136) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 9002803834970951778346) (lf 3391773) (lf 3391773))) (node (node (lf 31339370061861) (lf 8855301933377975222302) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 123151745450060) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 104463000387596) (lf 1941613) (lf 1941613)) (node (lf 3473749) (lf 13959299128) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9597689991) (lf 89620801486878) (lf 9597689991) (lf 9597689991)) (node (lf 7583703081) (lf 900819985864507436) (lf 7583703081) (lf 7583703081)) (node (lf 729159) (lf 1098994317488193556) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 9003074038853966594068) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1225023080049508360) (lf 927848737836482614) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 66524816023607) (lf 900818887158333492) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 1062977069569114216) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084845) (lf 846770199440212004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627843104910) (lf 1135039060579942512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624304816) (lf 927847081589702720) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040927463) (lf 765699906978791436) (lf 16040927463) (lf 16040927463)) (node (lf 3457325) (lf 9002866885365735079978) (lf 3457325) (lf 3457325))) (node (node (lf 128104984289445) (lf 8855364983772758523934) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 1144027563506171982) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554371817700) (lf 8781397854696597929998) (lf 138554371817700) (lf 138554371817700)) (lf 3490145))) (node (node (node (lf 109962438189190) (lf 878307491728326696) (lf 109962438189190) (lf 109962438189190)) (node (lf 8929043885775664726162) (lf 1135012667535654956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728663) (lf 1044951123033391140) (lf 1728663) (lf 1728663)) (node (lf 1117027414004498612) (lf 792727003643379754) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5704687637) (lf 105558753960000) (lf 5704687637) (lf 5704687637)) (node (lf 1414197357364789290) (lf 9371954894725486215220) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 12986944728738600517712) (lf 6272532570977943535624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 97867541135396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 864777994169057310) (lf 1351717) (lf 1351717)) (node (lf 125357748953282) (lf 9150593972437638709312) (lf 125357748953282) (lf 125357748953282)) (node (lf 108807751456828358694338600) (lf 9002749775282748817420) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375425) (lf 11811618864) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131685) (lf 819747494782402600) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 9372026976508780085344) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 87970862792724) (lf 140203907735783) (lf 140203907735783)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 7449485327) (lf 7379562412976084877352) (lf 7449485327) (lf 7449485327)) (node (lf 62128917192781) (lf 666609716234977292) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 9002776801278559600660) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9463480452) (lf 123151745310764) (lf 9463480452) (lf 9463480452)) (node (lf 103915996881045) (lf 1117005965339246636) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885001) (lf 14966718512) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 104464342564920) (lf 2039929) (lf 2039929))) (node (node (lf 3825393673) (lf 123158389325900) (lf 3825393673) (lf 3825393673)) (node (lf 8523341879) (lf 1080963973643862070) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 765686707202113544) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 96768163708966) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981128999074) (lf 819741998700740638) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 1144024264971288648) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 7010564465713276665868) (lf 7449976939) (lf 7449976939)) (node (lf 3375437) (lf 936852088532107314) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 86864371671070) (lf 2483200005) (lf 2483200005)) (node (lf 7583703081) (lf 9298167911833444024360) (lf 7583703081) (lf 7583703081)) (node (lf 942163) (lf 116008006647822) (lf 942163) (lf 942163)) (node (lf 7852679219) (lf 1062930883168108564) (lf 7852679219) (lf 7852679219))) (node (node (lf 113259295359110) (lf 98966985932852) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841255) (lf 1144050653250650156) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056403) (lf 1728700) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1071984265401319528) (lf 1024123) (lf 1024123))) (node (node (lf 156136825323532) (lf 131954482479188) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581121) (lf 9298239977124063477814) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 720657313635139596) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 7010564482205951082538) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999397) (lf 900806792530427934) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 139646433132620) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 127552744914956) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 16375513144) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 86867056025630) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685160) (lf 1008906378532012076) (lf 131954281685160) (lf 131954281685160)) (node (lf 974931) (lf 116009618112550) (lf 974931) (lf 974931)) (node (lf 112434676557187077582389300) (lf 765702107344224292) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 1080963973643681827) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 1144013269854945332) (lf 4362543157) (lf 4362543157)) (node (lf 1024093) (lf 1099008065611399276) (lf 1024093) (lf 1024093)) (node (lf 139105067245757) (lf 6567833613938326896676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12886220958) (lf 1144052856904466556) (lf 12886220958) (lf 12886220958)) (node (lf 1597507) (lf 1116998268757835840) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 855771899526365196) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 129753781469226) (lf 3424565) (lf 3424565))) (node (node (lf 1044931881915957412) (lf 1116979577060229150) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947140) (lf 9298276019115222040654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574823) (lf 801718802756026382) (lf 69826572574823) (lf 69826572574823)) (lf 3195235))) (node (node (node (lf 9597722763) (lf 98966985670700) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 109956800512044) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 14161313828) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 855777398426681386) (lf 8523817079) (lf 8523817079))) (node (node (lf 10000416900) (lf 1008913531800387648) (lf 10000416900) (lf 10000416900)) (node (lf 16913006781) (lf 9372062981116543303732) (lf 16913006781) (lf 16913006781)) (node (lf 123709622460577) (lf 7010402333927667777544) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204578889967) (lf 11006312484) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 88255274378863047984037892) (lf 86867056099358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9372026958916594040896) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 6494019602851450667020) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506497) (lf 8707718983484380266544) (lf 3506497) (lf 3506497))) (node (node (lf 59926403964965) (lf 1008898681950535720) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 9298276037806919712880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 1098966279941685268) (lf 140203773452495) (lf 140203773452495)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 4228210703) (lf 8855301938875533361192) (lf 4228210703) (lf 4228210703)) (node (lf 6510223433) (lf 950349690724188172) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107217) (lf 7010555462912068419604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9463480452) (lf 136347495268387) (lf 9463480452) (lf 9463480452)) (node (lf 846776247694688404) (lf 131948912214060) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 761931) (lf 14161428530) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 104466222415934) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1261056277933637652) (lf 113260637093966) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4228309023) (lf 8855364996966898057270) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 846773496096096264) (lf 1925283) (lf 1925283)) (node (lf 3391763) (lf 11140530214) (lf 3391763) (lf 3391763))) (node (node (lf 1384489) (lf 9150404802561591132190) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 9298276015816687157320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 1062926485121597452) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 9003074055346641010738) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 810737553727979550) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 864790088797028396) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 14161133582) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1071960075340202004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739465) (lf 1116991674574110772) (lf 1006739465) (lf 1006739465)) (node (lf 1107986125593821334) (lf 8855256909476329340980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056347) (lf 14161526846) (lf 2056347) (lf 2056347)) (node (lf 1007723) (lf 15973220462) (lf 1007723) (lf 1007723))) (node (node (lf 1288081174635470862) (lf 139648916504660) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223028280) (lf 9372080996614564446262) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443613413) (lf 6567707499954620760076) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 103365501976618) (lf 3473695) (lf 3473695))) (node (node (lf 57728185999369) (lf 9298059819944828796958) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 1144046255204073548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016382146554406048989228) (lf 134149814779916) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440987) (lf 15570796648) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73733) (lf 1008913529518686238) (lf 73733) (lf 73733)) (node (lf 131954281685160) (lf 1144014369366392876) (lf 131954281685160) (lf 131954281685160)) (node (lf 103367511432038938879508502) (lf 1728672) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641320629) (lf 1062939682751217700) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 1135014320695902262) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 1008905279020630068) (lf 66524816023593) (lf 66524816023593)) (node (lf 1040479) (lf 5239505895649074839560) (lf 1040479) (lf 1040479)) (node (lf 139104127525053) (lf 8707655926492527198244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15033958561) (lf 7379454321087469649950) (lf 15033958561) (lf 15033958561)) (node (lf 1614019) (lf 9150512907644345892928) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 10738565132) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 8707664940288851722288) (lf 3424567) (lf 3424567))) (node (node (lf 368683) (lf 9298167906335885885470) (lf 368683) (lf 368683)) (node (lf 100344827939109294114897932) (lf 1144037459110920276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 9529917454) (lf 7584211023) (lf 7584211023)) (lf 3178857))) (node (node (node (lf 11476787339) (lf 105564055535660) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 1135017065582231596) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 950363986120392742) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 1098971778305130538) (lf 8523800679) (lf 8523800679))) (node (node (lf 12080816260) (lf 109964249628744) (lf 12080816260) (lf 12080816260)) (node (lf 4362592311) (lf 864791189650931766) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714698912) (lf 666607515399782408) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555359906676926) (lf 8707718976887310499876) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 810740302977712260) (lf 1134993975837818910) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6912860231) (lf 927851479636213832) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803301) (lf 7010528436916257636364) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 107763951239216) (lf 3195205) (lf 3195205))) (node (node (lf 59926672416781) (lf 6715425583125804515368) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 950336496316022792) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788374734) (lf 6567779561946705330196) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3252619))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259883) (lf 9371756729744811786280) (lf 4228259883) (lf 4228259883)) (node (lf 5436465225) (lf 116011094310920) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946225) (lf 6567788569145960087572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 106507) (lf 13086851116) (lf 106507) (lf 106507)) (node (lf 64324987297813) (lf 131948912148524) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967257) (lf 14161362986) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 1071953479075741744) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 1117002671837872200) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 9371810780636921724982) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 1071944681372106760) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 130852890460196) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 810734799445983262) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9150512912042392404040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 792710503989641228) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293511) (lf 134152230699056) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 9371846801737359360040) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1004407179904008204) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 846774596413046804) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301723143) (lf 138546787147820) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1117015860944044076) (lf 1499191) (lf 1499191)) (node (lf 12765696389844770111562) (lf 129757338239032) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905708437720) (lf 1062953976402378814) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671579275) (lf 1144027568137027662) (lf 10671579275) (lf 10671579275)) (node (lf 140200686117047) (lf 1135007169977679926) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315726437) (lf 9127264264) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 792726996664057898) (lf 3490073) (lf 3490073))) (node (node (lf 57727649128487) (lf 7600923336363444011038) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 1117005965339246668) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 12617613324) (lf 16040943787) (lf 16040943787)) (node (lf 3375445) (lf 1540152) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 878307491057238046) (lf 11074183301) (lf 11074183301)) (node (lf 7583703085) (lf 1116991671687872556) (lf 7583703085) (lf 7583703085)) (node (lf 102762974708232082422267924) (lf 1044951121959649300) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727597867109) (lf 9002947938064399990804) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3288440841) (lf 878307492667850806) (lf 3288440841) (lf 3288440841)) (node (lf 66524279136309) (lf 8265006135112823734324) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 1098994320709419076) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 6494019616045590200356) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014032031895) (lf 1135030264486920288) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115691421857) (lf 9150485886046581620800) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369543845) (lf 9002677717688710758412) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1062952877561839658) (lf 3162407) (lf 3162407))) (node (node (lf 128104984289447) (lf 1134993975838081054) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 1080977167783460942) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 1071944681774759950) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408225) (lf 130854635290686) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960357789828) (lf 1144021518340046878) (lf 109960357789828) (lf 109960357789828)) (node (lf 133602945179827) (lf 1008911876090232876) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777815) (lf 116009483042852) (lf 1777815) (lf 1777815)) (node (lf 139104664461493) (lf 855775199403425830) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 172037) (lf 927848738507571264) (lf 172037) (lf 172037)) (node (lf 172631513350194) (lf 8855446060660679245876) (lf 172631513350194) (lf 172631513350194)) (node (lf 1826975) (lf 7674476113383164837896) (lf 1826975) (lf 1826975)) (node (lf 1139544861982818492) (lf 846774597486788644) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1368227) (lf 9371702681051725103134) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1135012667535818816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 846766899294666764) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 936845484885475376) (lf 3391803) (lf 3391803))) (node (node (lf 128654337392778) (lf 9298275992726942973982) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929465358) (lf 1144050653250650196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 765699907515662356) (lf 8523735119) (lf 8523735119)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 3288653839) (lf 8264961092519480180776) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395977) (lf 1071972718918615048) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 765693304271880212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 630797) (lf 13086916652) (lf 630797) (lf 630797)) (node (lf 134702859460787) (lf 113255335444524) (lf 134702859460787) (lf 134702859460787)) (node (lf 991321) (lf 950363986791481392) (lf 991321) (lf 991321)) (node (lf 17114783975) (lf 103366039699506) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 10939433036) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 9298059833138968330294) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 7674593206973476683784) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 792724797640802342) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 9297969747952281223198) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 1080973869248577608) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 9002803818478277361676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457353) (lf 1098976173398360114) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 136352529055779) (lf 1409392645) (lf 1409392645)) (node (lf 7583703085) (lf 1116985074618368040) (lf 7583703085) (lf 7583703085)) (node (lf 131956429430984) (lf 950340894765252622) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587504) (lf 97866467393556) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5301854223) (lf 139651063988268) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855638) (lf 1135039055815114796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 778296) (lf 2056413) (lf 2056413)) (node (lf 2056315) (lf 13154648132) (lf 2056315) (lf 2056315))) (node (node (lf 19059671060) (lf 123158389325908) (lf 19059671060) (lf 19059671060)) (node (lf 1144019871287656606) (lf 9298167919530025418806) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693637) (lf 114358336749576) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 96768432144426) (lf 3440925) (lf 3440925))) (node (node (lf 26940786647049) (lf 9150449838557864919070) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 131948912214092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930667) (lf 7674728317161321299980) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490133) (lf 15570108472) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11208302727) (lf 107212987531294) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 100060658843692) (lf 7583834161) (lf 7583834161)) (node (lf 974937) (lf 14161182740) (lf 974937) (lf 974937)) (node (lf 66528305913909) (lf 129752305074196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1225023082331226124) (lf 100066497560630) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 3825655849) (lf 9298059832039456702516) (lf 3825655849) (lf 3825655849)) (node (lf 761941) (lf 1099005866588143720) (lf 761941) (lf 761941)) (node (lf 1711436586065756252) (lf 7010528450110397169700) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8191210140627843072142) (lf 1144046259834699888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115624304800) (lf 105558754033728) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577798375) (lf 792721504743063564) (lf 16577798375) (lf 16577798375)) (node (lf 3506477) (lf 104465013653546) (lf 3506477) (lf 3506477))) (node (node (lf 128104447385737) (lf 9298086841542593069086) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 8855446074954330406990) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573168868) (lf 765690005736996878) (lf 138554573168868) (lf 138554573168868)) (lf 3514795))) (node (node (node (lf 109962438189188) (lf 900827139132686376) (lf 109962438189188) (lf 109962438189188)) (node (lf 1089970077883973778) (lf 1144019866924613676) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827015) (lf 1062965521542905892) (lf 1827015) (lf 1827015)) (node (lf 1135041812513980596) (lf 801734202898137130) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704425477) (lf 107215269298240) (lf 5704425477) (lf 5704425477)) (node (lf 139101174472885) (lf 9150666023434607001652) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 6493893499862860808200) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 936838887815708708) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29140078370853) (lf 900806791724892190) (lf 29140078370853) (lf 29140078370853)) (node (lf 109964384813188) (lf 9298167925027583557696) (lf 109964384813188) (lf 109964384813188)) (node (lf 108807751488355205487591464) (lf 90169349013516) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408193) (lf 12617908272) (lf 3408193) (lf 3408193))) (node (node (lf 26941055131661) (lf 864783491727196200) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532684431) (lf 9298276029010826690656) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058063) (lf 103364831641620) (lf 132507192058063) (lf 132507192058063)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 4228210727) (lf 864783492532666408) (lf 4228210727) (lf 4228210727)) (node (lf 6510223437) (lf 87970326142988) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488242360368) (lf 93468420816916) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9463480452) (lf 123158389325868) (lf 9463480452) (lf 9463480452)) (node (lf 134702859460773) (lf 1135020364117164076) (lf 134702859460773) (lf 134702859460773)) (node (lf 136354476007624) (lf 950367285460631602) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528440393785) (lf 129753110380600) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3825377289) (lf 136352529055820) (lf 3825377289) (lf 3825377289)) (node (lf 516127) (lf 1135007169977614390) (lf 516127) (lf 516127)) (node (lf 1892515) (lf 7010528434717234380808) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 801731996895559718) (lf 3440913) (lf 3440913))) (node (node (lf 1035920284480454790) (lf 819741999237611550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877828) (lf 9298167929425630068808) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 8707664920497642422284) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 12617924658) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 89620801224734) (lf 4630683653) (lf 4630683653)) (node (lf 532529) (lf 9371954888128416448552) (lf 532529) (lf 532529)) (node (lf 679955) (lf 116011094360078) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 1098959680723943444) (lf 16443662515) (lf 16443662515))) (node (node (lf 113260302033034) (lf 107214463991860) (lf 113260302033034) (lf 113260302033034)) (node (lf 855784546461073558) (lf 1144052852273938476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 1827004) (lf 1728667) (lf 1728667)) (node (lf 8523833459) (lf 15570567272) (lf 8523833459) (lf 8523833459))) (node (node (lf 1302559) (lf 136352529055828) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 9372026953419035902006) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443580645) (lf 6051198665889813790732) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 8707664936990316838954) (lf 3359007) (lf 3359007))) (node (node (lf 31339370061833) (lf 8265042151815214858270) (lf 31339370061833) (lf 31339370061833)) (node (lf 5167996939) (lf 1080987063388209228) (lf 5167996939) (lf 5167996939)) (node (lf 68727060930605) (lf 8781713105571002810380) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539287) (lf 12752224318) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13356032135) (lf 89620801552414) (lf 13356032135) (lf 13356032135)) (node (lf 16107577512) (lf 1080963973643681836) (lf 16107577512) (lf 16107577512)) (node (lf 974919) (lf 116012436684880) (lf 974919) (lf 974919)) (node (lf 112434528969722038816768052) (lf 792723705108496420) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 1080963973643788342) (lf 3422724115) (lf 3422724115)) (node (lf 3825639465) (lf 927840484922605620) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 15839420524) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 792723698129174564) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15033704606) (lf 756691601769955358) (lf 15033704606) (lf 15033704606)) (node (lf 565315) (lf 1135012667535753280) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 936836692819181580) (lf 16577781927) (lf 16577781927)) (node (lf 3522869) (lf 134151828045866) (lf 3522869) (lf 3522869))) (node (node (lf 1044931881915957384) (lf 1134993975838146590) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344237589254090412032012) (lf 1080987063388209236) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211047) (lf 8781451897892126474254) (lf 7584211047) (lf 7584211047)) (lf 3228003))) (node (node (node (lf 10403029131) (lf 107214463729708) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 1008916274136809516) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023575) (lf 14966620196) (lf 2023575) (lf 2023575)) (node (lf 8121147495) (lf 882798996190953514) (lf 8121147495) (lf 8121147495))) (node (node (lf 12080816274) (lf 1080971125838446656) (lf 12080816274) (lf 12080816274)) (node (lf 16912982196) (lf 7379562420672666271798) (lf 16912982196) (lf 16912982196)) (node (lf 1013431976714764496) (lf 7674485120582419595272) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204578824383) (lf 936852087592583204) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88255274414894044026257412) (lf 1008893184392396830) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 9298276011418640646208) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915977) (lf 6567806579146423091212) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522881) (lf 8781505959779352690736) (lf 3522881) (lf 3522881))) (node (node (lf 59926403964941) (lf 1116985074618040360) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 9372081028500401651824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 10738630676) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178869)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 7449600043) (lf 9298023796645367906344) (lf 7449600043) (lf 7449600043)) (node (lf 7583965257) (lf 1004392886252634124) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107185) (lf 8707655917696434176020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1155204) (lf 136347495456812) (lf 1155204) (lf 1155204)) (node (lf 1098981675319574692) (lf 136347495596076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007709) (lf 14161510456) (lf 1007709) (lf 1007709)) (node (lf 113643491687329514818043960) (lf 127555966599272) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028832359645192) (lf 113262784577614) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8523341879) (lf 9298086854736732602422) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 7010555456314998652936) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 855787294433984550) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 9297978755151535980574) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 9372081006510169096264) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846266603) (lf 1098955282677432332) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 129754318340146) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221568645) (lf 819744752982736926) (lf 13221568645) (lf 13221568645)) (node (lf 3288703017) (lf 98961147199532) (lf 3288703017) (lf 3288703017)) (node (lf 64327135043605) (lf 950349691261059092) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1098981673104474132) (lf 2007157) (lf 2007157))) (node (node (lf 3288457229) (lf 1116999922052169780) (lf 3288457229) (lf 3288457229)) (node (lf 1107989974220062870) (lf 9150404814656219037748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956932425629850) (lf 950373883738456132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833147) (lf 16375873652) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960982613777367054) (lf 139651063988308) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 900825483691229248) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676933) (lf 666609714423037964) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 1062942977796014122) (lf 3490079) (lf 3490079))) (node (node (lf 97318121824421) (lf 9371846796239801221150) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 1135043453861691468) (lf 15772278987) (lf 15772278987)) (node (lf 110016824868412175078228012) (lf 7010429358823966933006) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3490139) (lf 15839232108) (lf 3490139) (lf 3490139)))) (node (node (node (lf 335881) (lf 1080971123556745246) (lf 335881) (lf 335881)) (node (lf 1466419) (lf 900825483422728236) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 1310815) (lf 1777875) (lf 1777875)) (node (lf 139104664576181) (lf 1098968479770247204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013756563) (lf 1144021519950659638) (lf 12013756563) (lf 12013756563)) (node (lf 8120705081) (lf 1080962874132299828) (lf 8120705081) (lf 8120705081)) (node (lf 778271) (lf 5460866824533992112136) (lf 778271) (lf 778271)) (node (lf 1139548161054703836) (lf 8781442902787499622436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 756691604454309918) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 9298086860234290741312) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 6272631652368769122316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 9002812845468741419056) (lf 3506487) (lf 3506487))) (node (node (lf 352267) (lf 9371954882630858309662) (lf 352267) (lf 352267)) (node (lf 1695823) (lf 1117024657037197396) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 12617629710) (lf 69826438324303) (lf 69826438324303)) (lf 3211625))) (node (node (node (lf 11476885643) (lf 107215269134380) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 1144024264971190316) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 1062965521677123622) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 11409817642) (lf 8523800631) (lf 8523800631))) (node (node (lf 188435) (lf 927851487487967304) (lf 188435) (lf 188435)) (node (lf 532543) (lf 8265006136212335362102) (lf 532543) (lf 532543)) (node (lf 1013431976446263456) (lf 81372987424776) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148553160883421374) (lf 104464611000356) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1026919682362613922) (lf 1144001175226777630) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 98531217785703672605851654) (lf 109956800544840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 8707628891700623392780) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227973) (lf 114361021104176) (lf 3227973) (lf 3227973))) (node (node (lf 59926403915789) (lf 810740297004122152) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 950337595827666952) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788341966) (lf 738671706507608084) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 3288686607) (lf 7379517376979811090472) (lf 3288686607) (lf 3288686607)) (node (lf 62128917192783) (lf 950367282642059272) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 7010510426915794632724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3020005387) (lf 5637505059) (lf 3020005387) (lf 3020005387)) (node (lf 11363716797751741530132) (lf 136347495530540) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 794713) (lf 14966669354) (lf 794713) (lf 794713)) (node (lf 16712130743) (lf 1098975076840013872) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 900819986133090358) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 10738532360) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391))) (node (node (lf 3691323431) (lf 810734799982854174) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 9298086864632337252424) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 7010555458514021908492) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375433) (lf 103366038847538) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 3288703017) (lf 92364614500392) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353737) (lf 882782498349154316) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 7010564470111323176980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 253967) (lf 138551552344108) (lf 253967) (lf 253967)) (node (lf 34638441930803) (lf 1135030259721961516) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827037) (lf 130856044576824) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933528) (lf 12751994942) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86871821664394) (lf 123151745450019) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200686117023) (lf 1144014369366638646) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852597349) (lf 12617580552) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 7010555475006696325162) (lf 3522841) (lf 3522841))) (node (node (lf 57728185999399) (lf 864777995511398430) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 1135020364117164108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 8707718963693170966540) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 1062953972912341048) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 900809546275553310) (lf 13221798021) (lf 13221798021)) (node (lf 4362477609) (lf 1144013269854748716) (lf 4362477609) (lf 4362477609)) (node (lf 729171) (lf 1062965520469164052) (lf 729171) (lf 729171)) (node (lf 68727597867093) (lf 114359142055956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5435924489) (lf 900827140072210486) (lf 5435924489) (lf 5435924489)) (node (lf 35737953558569) (lf 9150449850652492824628) (lf 35737953558569) (lf 35737953558569)) (node (lf 794717) (lf 14161576004) (lf 794717) (lf 794717)) (node (lf 1144052860663513322) (lf 6567806592340562624548) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 8191075032088930599054) (lf 1144037463741677664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 9298059838636526469184) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449944167) (lf 81373255860236) (lf 7449944167) (lf 7449944167)) (node (lf 3375405) (lf 12617859114) (lf 3375405) (lf 3375405))) (node (node (lf 128104447402121) (lf 1144001175227039774) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 1117005965339295822) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957302051044) (lf 10738581518) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440993) (lf 134153170223166) (lf 3440993) (lf 3440993)))) (node (node (node (lf 900812293645844612) (lf 810740302842593320) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 819754100241744018) (lf 1080969471201902636) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728711) (lf 950363985986175012) (lf 1728711) (lf 1728711)) (node (lf 1135043461982863588) (lf 1062940782262845478) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 434197) (lf 105558753935395) (lf 434197) (lf 434197)) (node (lf 172631513350186) (lf 9150593965840568942644) (lf 172631513350186) (lf 172631513350186)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 8707664933691781955620) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 810734797835304990) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1144019866924777536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820840) (lf 7010501415318493364236) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 1062946276330897456) (lf 3506491) (lf 3506491))) (node (node (lf 128654337392778) (lf 9372080983420424912926) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929432590) (lf 1144052852273938516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 792721505279934484) (lf 140203907735787) (lf 140203907735787)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 7449485351) (lf 8855256902879259574312) (lf 7449485351) (lf 7449485351)) (node (lf 62127843418185) (lf 1098994316682887176) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 7010528441314304147476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167751181) (lf 123151745122339) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573477) (lf 1008919572671741996) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 1004407182319927344) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 11946688562) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 5637767235) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 9371846809433940754486) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 7674638259462424887334) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 9371756724247253647390) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 1117002666804412488) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 96766418878476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244363) (lf 11945836594) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 756691601501478942) (lf 2483134469) (lf 2483134469)) (node (lf 4362477609) (lf 1134999473396285480) (lf 4362477609) (lf 4362477609)) (node (lf 696403) (lf 950349690858405902) (lf 696403) (lf 696403)) (node (lf 1085498367650955440) (lf 855765297222058004) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86871016292486) (lf 819754099167117364) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104703966975552176150) (lf 1144046255204073516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1826872) (lf 1810587) (lf 1810587)) (node (lf 8523849851) (lf 13959954512) (lf 8523849851) (lf 8523849851))) (node (node (lf 19059671052) (lf 131948912214051) (lf 19059671052) (lf 19059671052)) (node (lf 139650863194270) (lf 9371954895824997842998) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693605) (lf 6493893502061884063756) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 801734195918815274) (lf 3473693) (lf 3473693))) (node (node (lf 57727649128485) (lf 9298023791147809767454) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 136347495596108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722712141) (lf 8707800028486463782924) (lf 62129722712141) (lf 62129722712141)) (node (lf 3539285) (lf 1099008059235991608) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208351879) (lf 927831144039825438) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 927841584031383596) (lf 132504104607913) (lf 132504104607913)) (node (lf 729111) (lf 116009483894820) (lf 729111) (lf 729111)) (node (lf 68727329300565) (lf 130851816718356) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1225023082331226120) (lf 107214598209590) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 8120639543) (lf 98961684267060) (lf 8120639543) (lf 8120639543)) (node (lf 8389369933) (lf 15570985064) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065690716) (lf 8707628904894762926116) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8191210140077751713934) (lf 1135043458626453624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624206496) (lf 1008911876090331200) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638257831) (lf 87970325921804) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 107763548586026) (lf 3162419) (lf 3162419))) (node (node (lf 128104984289417) (lf 1008893184392724510) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162573) (lf 9298167932724164952142) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8707655914397899292686) (lf 1957999) (lf 1957999)) (lf 3539297))) (node (node (node (lf 2885787659) (lf 92369916166184) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 109956263641132) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023647) (lf 1062972118612672548) (lf 2023647) (lf 2023647)) (node (lf 1135043461982748852) (lf 93469226237994) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5704687637) (lf 1008911876090232867) (lf 5704687637) (lf 5704687637)) (node (lf 12886450356) (lf 9298239976024551850036) (lf 12886450356) (lf 12886450356)) (node (lf 1585320401457315920) (lf 6567680476157833232392) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884494345342271550) (lf 1062939679261130788) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88253503491431971867082756) (lf 86866519228446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 9371954901322555981888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 6494001588452941152268) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440961) (lf 7231979457584931782704) (lf 3440961) (lf 3440961))) (node (node (lf 59926672416811) (lf 92364077367336) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 9372063005305799114848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 855771900063236116) (lf 140203907735759) (lf 140203907735759)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 2886000655) (lf 7600923341861002149928) (lf 2886000655) (lf 2886000655)) (node (lf 7583965261) (lf 116009215295500) (lf 7583965261) (lf 7583965261)) (node (lf 13577312604388730732592) (lf 6567833605142233874452) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9463480452) (lf 131952334995500) (lf 9463480452) (lf 9463480452)) (node (lf 134702859460757) (lf 1144027563506122796) (lf 134702859460757) (lf 134702859460757)) (node (lf 778333) (lf 1062965522482430002) (lf 778333) (lf 778333)) (node (lf 66528306077753) (lf 134151156957240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1261038683465875464) (lf 138551552344140) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1040447) (lf 1144014369366573110) (lf 1040447) (lf 1040447)) (node (lf 1990891) (lf 7674611221371986198536) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 846774597621006374) (lf 3457297) (lf 3457297))) (node (node (lf 8486322021408760414342) (lf 8264961087021922041886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 9371954905720602493000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 97865930522636) (lf 7315742763) (lf 7315742763)) (node (lf 3440973) (lf 8707718984583891894322) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9463472261) (lf 86865915248670) (lf 9463472261) (lf 9463472261)) (node (lf 7583834161) (lf 9372080988917983051816) (lf 7583834161) (lf 7583834161)) (node (lf 1728707) (lf 950363984509779982) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 9932570644) (lf 16577880243) (lf 16577880243))) (node (node (lf 113260302033030) (lf 1008905283517022260) (lf 113260302033030) (lf 113260302033030)) (node (lf 1107989974220161190) (lf 819754093865517108) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 1062972120357503038) (lf 2056395) (lf 2056395)) (node (lf 8523833451) (lf 1099008062188847212) (lf 8523833451) (lf 8523833451))) (node (node (lf 1288081172555022350) (lf 138549404860500) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047669808) (lf 9298276005921082507318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 6272559594774731063308) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 9002812842170206535722) (lf 3408159) (lf 3408159))) (node (node (lf 57728186064937) (lf 8855337962174994251806) (lf 57728186064937) (lf 57728186064937)) (node (lf 7181295691) (lf 1135030259721961548) (lf 7181295691) (lf 7181295691)) (node (lf 62129722466349) (lf 129751768203276) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359067) (lf 13154877508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 86867056287774) (lf 1122313) (lf 1122313)) (node (lf 16107700401) (lf 1116992771199516716) (lf 16107700401) (lf 16107700401)) (node (lf 581655) (lf 130856044986478) (lf 581655) (lf 581655)) (node (lf 112434676543674628493180980) (lf 90170691354660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10109185075051545919507) (lf 1116999922186387510) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 8120639541) (lf 9298086853637220974644) (lf 8120639541) (lf 8120639541)) (node (lf 794719) (lf 1099009165123027054) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 7010555471708161441828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123158188531870) (lf 6641584558137745408030) (lf 123158188531870) (lf 123158188531870)) (node (lf 581699) (lf 1144019866924712000) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1062937482385784844) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 801737494453698608) (lf 3359031) (lf 3359031))) (node (node (lf 1044931881915941000) (lf 1144001175227105310) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344827885064449117683724) (lf 1117015860944044116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574799) (lf 103363622928398) (lf 69826572574799) (lf 69826572574799)) (lf 3309923))) (node (node (node (lf 11476770955) (lf 100066497314860) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 1080973869248479276) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002143725928598) (lf 116009617260582) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147447) (lf 1044928582776586282) (lf 8121147447) (lf 8121147447))) (node (node (lf 98966046916740) (lf 1135012670153392192) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551351550132) (lf 864791189114060854) (lf 138551351550132) (lf 138551351550132)) (node (lf 8302034753247350751392) (lf 78074452492296) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148555360443678942) (lf 1062952877159186468) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517145063557) (lf 1080950779504066590) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912811079) (lf 9372062987713613070400) (lf 6912811079) (lf 6912811079)) (node (lf 136904835915945) (lf 765688906225369100) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 9002866888664269963312) (lf 3547567) (lf 3547567))) (node (node (lf 26941055082509) (lf 1134999473395957800) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 9372081032898448162936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 6272631656766815633428) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 7449436175) (lf 9371810772940340330536) (lf 7449436175) (lf 7449436175)) (node (lf 7584096337) (lf 116007872430092) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074449) (lf 9002803822876323872788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 136352529055788) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 138546787287084) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 680011) (lf 116011630624824) (lf 680011) (lf 680011)) (node (lf 13872496543862660726840) (lf 129754989854828) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1261056277933637640) (lf 1008919579315667022) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 69823216672799) (lf 1008906378532257846) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990819) (lf 96766150443016) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 12617826342) (lf 3408153) (lf 3408153))) (node (node (lf 31338833174565) (lf 9371765731446508404766) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 113255335444556) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 9395699724) (lf 15906726059) (lf 15906726059)) (node (lf 3408207) (lf 134152364916786) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000375941) (lf 878301993499017246) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672361) (lf 98961684070444) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632900) (lf 116008409301012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867123) (lf 12617678868) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5435940877) (lf 1135006070465789987) (lf 5435940877) (lf 5435940877)) (node (lf 9076653868811560468630) (lf 9297978767246163886132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1044951125180874820) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 6494001601647080685604) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521357615247) (lf 1080987068958376032) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047669808) (lf 900825484228100160) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 7010429357724455305228) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 1098971775351849002) (lf 3522847) (lf 3522847))) (node (node (lf 92919941079177) (lf 86867056361502) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576127045770) (lf 1144050653250650188) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 81373390077966) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539291) (lf 15973449838) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598025) (lf 1116999920575774750) (lf 598025) (lf 598025)) (node (lf 3691421747) (lf 105558217064492) (lf 3691421747) (lf 3691421747)) (node (lf 1827033) (lf 950350791846445092) (lf 1827033) (lf 1827033)) (node (lf 139104933028069) (lf 11007164452) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1116991671688134708) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 720652915320127496) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703804) (lf 9002803831672416895012) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 352291) (lf 8264898036627138740254) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1008911876090396736) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 6493992581253686394892) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211577) (lf 97868346441776) (lf 3211577) (lf 3211577))) (node (node (lf 876587) (lf 9150666011339979096094) (lf 876587) (lf 876587)) (node (lf 61028197556295) (lf 1135039055815114836) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523735147) (lf 104463134605326) (lf 8523735147) (lf 8523735147)) (lf 3342697))) (node (node (node (lf 13624500363) (lf 109962102112300) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 113254932774956) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 1098994318696153126) (lf 8120901717) (lf 8120901717)) (node (lf 7986798647) (lf 801737501433020464) (lf 7986798647) (lf 7986798647))) (node (node (lf 253975) (lf 109962102210632) (lf 253975) (lf 253975)) (node (lf 4362592287) (lf 8855301946572114755638) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 765699906710355976) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 114360215797796) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026913085091496068) (lf 6715425577628246376478) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893181639) (lf 1080973869248512072) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 9002776796880513089548) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 8781713125362212110384) (lf 3260741) (lf 3260741))) (node (node (lf 11068532859376786292748) (lf 810740297540993064) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843434573) (lf 950340894362599432) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144045712696983758) (lf 7674584206371291693076) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3408249))))) (node (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 7449485355) (lf 7600878305864728363048) (lf 7449485355) (lf 7449485355)) (node (lf 6510223439) (lf 1044951121154342920) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 6494019607249497178132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 106501) (lf 10939433004) (lf 106501) (lf 106501)) (node (lf 103915996995749) (lf 138546787221548) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901705) (lf 1004400585250062384) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 11812470832) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 1144024269602144328) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 900819986669961270) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 90169080578056) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 765703199876530214) (lf 3293443) (lf 3293443))) (node (node (lf 3691307015) (lf 8855247890182446678046) (lf 3691307015) (lf 3691307015)) (node (lf 44535120453701) (lf 9371873840927309676616) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789159081) (lf 8707655913298387664908) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408201) (lf 855781789896474674) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 107212987195422) (lf 2483101701) (lf 2483101701)) (node (lf 4362477613) (lf 1008898681950863400) (lf 4362477613) (lf 4362477613)) (node (lf 131956429430990) (lf 1062926485121818636) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507057660081) (lf 8707664924895688933396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5301854223) (lf 139646432804899) (lf 5301854223) (lf 5301854223)) (node (lf 31339772796967) (lf 1144037459110920236) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 134154579509304) (lf 1810643) (lf 1810643)) (node (lf 136905708339416) (lf 1062957274937262148) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 19059081228) (lf 123156241842260) (lf 19059081228) (lf 19059081228)) (node (lf 140200551833759) (lf 8855446061760190873654) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258149) (lf 7674701293364533772296) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 8707655929791062081578) (lf 3375389) (lf 3375389))) (node (node (lf 57727112241161) (lf 8265006123018195828766) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 1144027563506122828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 9002866868873060663308) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 12751192120) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 900827138461597726) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446953) (lf 864791188308672556) (lf 62126769446953) (lf 62126769446953)) (node (lf 778329) (lf 1071972719723921428) (lf 778329) (lf 778329)) (node (lf 68727597867061) (lf 127553281785876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5436219401) (lf 107214598144054) (lf 5436219401) (lf 5436219401)) (node (lf 4362543159) (lf 9298023803242437673012) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 14161674320) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 765702100364902436) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 1117024662070427760) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 9371846814931498893376) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274535) (lf 738678309214519308) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 8707718980185845383210) (lf 3391789) (lf 3391789))) (node (node (lf 97318121808009) (lf 927828390294700062) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 1135020364117213262) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554573168874) (lf 6493992582353198022670) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473761) (lf 134156257230956) (lf 3473761) (lf 3473761)))) (node (node (node (lf 900812293645844612) (lf 878301994170105896) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177462849698) (lf 1116998268757737516) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023635) (lf 1004407181514620964) (lf 2023635) (lf 2023635)) (node (lf 1135043461982863540) (lf 1071947981517602854) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 696341) (lf 105564055699520) (lf 696341) (lf 696341)) (node (lf 172631513251882) (lf 9298167918430513791028) (lf 172631513251882) (lf 172631513251882)) (node (lf 12986944728738600517712) (lf 6124958618387998687240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 9002812838871671652388) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1466531) (lf 819741997224263710) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 8855446067257749012544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 8707601870102859120652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3350935) (lf 1098975073886732336) (lf 3350935) (lf 3350935))) (node (node (lf 128654337392778) (lf 810740295393443880) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644899552838074382) (lf 9298240000213807661152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 801728704534691860) (lf 132507192090831) (lf 132507192090831)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 4228259855) (lf 9297978760649094119464) (lf 4228259855) (lf 4228259855)) (node (lf 5436448841) (lf 14161084424) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992432) (lf 8707628896098669903892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5167751181) (lf 123156241842220) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573461) (lf 1080977167783411756) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950553) (lf 14161412144) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 12617777208) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 13086916684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 100061195894838) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 6494019600652427411464) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 8707655927592038826022) (lf 3375377) (lf 3375377))) (node (node (lf 819747502366670982) (lf 7379517371482252951582) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 1135017065582329928) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855486620552901755048) (lf 846774595876175884) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342667) (lf 855787295239290930) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 756691603313459230) (lf 4630618117) (lf 4630618117)) (node (lf 401449) (lf 1144006672785244200) (lf 401449) (lf 401449)) (node (lf 680003) (lf 950350790370050062) (lf 680003) (lf 680003)) (node (lf 1085497268139327664) (lf 936830091722686484) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 927828394254614662) (lf 927848737702264884) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 1135043453861691436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 130856045215854) (lf 1728715) (lf 1728715)) (node (lf 8389615723) (lf 1062977066146562152) (lf 8389615723) (lf 8389615723))) (node (node (lf 156136825323532) (lf 131948912214083) (lf 156136825323532) (lf 156136825323532)) (node (lf 139650796011678) (lf 9150666024534118629430) (lf 139650796011678) (lf 139650796011678)) (node (lf 7852564549) (lf 78074720927756) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 846774597889441834) (lf 3490077) (lf 3490077))) (node (node (lf 31338833158153) (lf 900806791993557022) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 138546787287116) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 114358605185036) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359063) (lf 15838576696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 927848736225869854) (lf 13355835527) (lf 13355835527)) (node (lf 12886352040) (lf 100061195714604) (lf 12886352040) (lf 12886352040)) (node (lf 680007) (lf 122606553661476) (lf 680007) (lf 680007)) (node (lf 68727329169461) (lf 134150351650836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225023082331209736) (lf 1008913531129298998) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 35737953542185) (lf 1116991671688069172) (lf 35737953542185) (lf 35737953542185)) (node (lf 761933) (lf 1071986467847127148) (lf 761933) (lf 761933)) (node (lf 14020088513050675347548) (lf 93469494558756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454623) (lf 1144050657881211000) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115489988768) (lf 1080969471202000960) (lf 106115489988768) (lf 106115489988768)) (node (lf 16040911047) (lf 103364831576076) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 9003074050948594499626) (lf 3326259) (lf 3326259))) (node (node (lf 792726454291169416) (lf 1080950779504394270) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551661581) (lf 9298239990318203011150) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574827) (lf 96766553096206) (lf 69826572574827) (lf 69826572574827)) (lf 3162467))) (node (node (node (lf 5033271307) (lf 1008913530189774888) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 927851479636181036) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 1071972720797663268) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 103365502828586) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 1008911876090257472) (lf 98966046916740) (lf 98966046916740)) (node (lf 138551351550132) (lf 9298276004821570879540) (lf 138551351550132) (lf 138551351550132)) (node (lf 123709890896033) (lf 639585917635510280) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457101795695841518534718) (lf 1098968476816965668) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044227608610) (lf 927828389891768350) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125357547602052) (lf 9150666030031676768320) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803303) (lf 8707610877302113878028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473729) (lf 7674701315354766327856) (lf 3473729) (lf 3473729))) (node (node (lf 24741897609229) (lf 92364614238248) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 9372081019704308629600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1062937482922655764) (lf 140203773485263) (lf 140203773485263)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 7449436199) (lf 864783493069537320) (lf 7449436199) (lf 7449436199)) (node (lf 62128917192777) (lf 122606285062156) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 792714902036152340) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155210) (lf 131954482479148) (lf 1155210) (lf 1155210)) (node (lf 134702322458773) (lf 123151745450028) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 1062972119552196658) (lf 761939) (lf 761939)) (node (lf 13872496543863466164312) (lf 1310776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261056275651919880) (lf 139651063988300) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341855) (lf 927841584434233398) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 792708304966385672) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 936839987327336486) (lf 3522833) (lf 3522833))) (node (node (lf 1035927981061849222) (lf 8855256897381701435422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527523827993837576) (lf 9298239987019668127816) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449960523) (lf 855760899175546892) (lf 7449960523) (lf 7449960523)) (node (lf 3457357) (lf 104465550524466) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 107212987269150) (lf 10000343173) (lf 10000343173)) (node (lf 925745) (lf 819754091852234796) (lf 925745) (lf 925745)) (node (lf 1990867) (lf 1071972719321268238) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 936852086518841364) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394254614662) (lf 1008913530995081268) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107989974220161174) (lf 8264961099116549947444) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 1071972722542493758) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 15839002732) (lf 1040507) (lf 1040507))) (node (node (lf 1288081174635470870) (lf 138551552344148) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187619047669808) (lf 9372062982216054931510) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 6493920523659648335884) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 97867943788586) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128457) (lf 9150485867354883948574) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214667) (lf 1135039055815114828) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 130851279847436) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391835) (lf 13960183888) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 107212987596830) (lf 73735) (lf 73735)) (node (lf 131954281685160) (lf 1135007169977434156) (lf 131954281685160) (lf 131954281685160)) (node (lf 974871) (lf 1310803) (lf 974871) (lf 974871)) (node (lf 139104933028083) (lf 855774099891798052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 1135007172595253302) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 9371873829932193398836) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 15973638254) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 7674638258362913259556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123158188531870) (lf 6715371534432717832222) (lf 123158188531870) (lf 123158188531870)) (node (lf 614467) (lf 927847081992372288) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 1071944681640542220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408183) (lf 7010564485504485965872) (lf 3408183) (lf 3408183))) (node (node (lf 1400875) (lf 8855446048566051340318) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1135030259721961556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523751535) (lf 1071934784022183950) (lf 8523751535) (lf 8523751535)) (lf 3342691))) (node (node (node (lf 13624254603) (lf 107214597963820) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 1117002666804314156) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 116011094556710) (lf 1777753) (lf 1777753)) (node (lf 8523800691) (lf 1062942981286101034) (lf 8523800691) (lf 8523800691))) (node (node (lf 98966046916740) (lf 1135014321366990912) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564735) (lf 7600923349557583544374) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 720657313366704136) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443547838) (lf 12617809956) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229469349) (lf 1116979577059901470) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528711) (lf 9372081002112122585152) (lf 4899528711) (lf 4899528711)) (node (lf 128108608430249) (lf 846770197829599244) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178821) (lf 104465416306736) (lf 3178821) (lf 3178821))) (node (node (lf 59926672416805) (lf 1144006672784916520) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 630578720192692232) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 6493992585651732906004) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3342709)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 7449600039) (lf 900812290088566824) (lf 7449600039) (lf 7449600039)) (node (lf 123709085573321) (lf 122604942196748) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 96766955749396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5301723147) (lf 138546786959395) (lf 5301723147) (lf 5301723147)) (node (lf 1098977826827436180) (lf 139646433132588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007699) (lf 127557509644344) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933528) (lf 134153036365940) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1261056277933621256) (lf 1117005970372755534) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8523341855) (lf 1080963973643927606) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 7010564463514253410312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 104464745218086) (lf 3424537) (lf 3424537))) (node (node (lf 31339370061863) (lf 7379562407478526738462) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 1008919572671742028) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 936852085981970444) (lf 16846282987) (lf 16846282987)) (node (lf 3457359) (lf 104466221613112) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 864777994168983582) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 1008905279020367916) (lf 4362477613) (lf 4362477613)) (node (lf 102762089264516544363790356) (lf 116011094409236) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 8707718968091217477652) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5435940873) (lf 1135006073083625524) (lf 5435940873) (lf 5435940873)) (node (lf 35737953558581) (lf 9371765743541136310324) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 1062965523690389572) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 7674593222366639472676) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282391) (lf 1117015865977405536) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926222979120) (lf 8265042170506912530496) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443547845) (lf 7674512144379207122956) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 11408965674) (lf 3227941) (lf 3227941))) (node (node (lf 128104447402149) (lf 1080950779504328734) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388921925) (lf 1144052852273938508) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091621) (lf 747685508603494414) (lf 139104396091621) (lf 139104396091621)) (node (lf 3318163) (lf 9003074061943710777406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899282953) (lf 1134996726899245086) (lf 4899282953) (lf 4899282953)) (node (lf 7717969971) (lf 927847081589604396) (lf 7717969971) (lf 7717969971)) (node (lf 1777863) (lf 950356289404665892) (lf 1777863) (lf 1777863)) (node (lf 139104933028021) (lf 765703206855852070) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 172051) (lf 105564055633984) (lf 172051) (lf 172051)) (node (lf 94300641436780481776877608) (lf 1135006070466052148) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827023) (lf 6493884492663606050824) (lf 1827023) (lf 1827023)) (node (lf 1139548161054572732) (lf 96768029491236) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 417827) (lf 9150341752166807830558) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1080969471202066496) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 6567779557548658819084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 103365904629808) (lf 3309881) (lf 3309881))) (node (node (lf 11476942986) (lf 9298239963929923944478) (lf 11476942986) (lf 11476942986)) (node (lf 100949364644900102929465414) (lf 1144046255204073556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 114358739402766) (lf 69826438291535) (lf 69826438291535)) (lf 3178861))) (node (node (node (lf 7453250302387237781643) (lf 109964249595948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 5637767212) (lf 64325255864357) (lf 64325255864357)) (node (lf 729173) (lf 14161330214) (lf 729173) (lf 729173)) (node (lf 16712130803) (lf 103365905481776) (lf 16712130803) (lf 16712130803))) (node (node (lf 188423) (lf 109964249694280) (lf 188423) (lf 188423)) (node (lf 8523358271) (lf 9150449851752004452406) (lf 8523358271) (lf 8523358271)) (node (lf 942115) (lf 103364831543304) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 9003074047650059616292) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 7084360459103108497438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 1144024264971223112) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 93467883945996) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 129754184122416) (lf 3293509) (lf 3293509))) (node (node (lf 11068532857727317475340) (lf 8264952085320225423400) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465229) (lf 950356287525617672) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p27347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x441e87389f709b213148839092a24327a4888c2c72221447e12782331ed1447618d86e8a23720043ac5119898a121484981190f8a445e400871ea22b193c83451139fbe4262888c6b7211d443e18490eca15342a43b4510d9036442a847c305211e426a81fd03f1031442e3b48336a21308cc74350ed89b2131487651078f86204439490f7025544162f683eca2071384192814709721bda853c4d509d21f0440d80fd0626429a85bd0b70e6544061f485f6a1ff1b0c360851ea1fb00f487dc0ef002e026287cc4370d8218e287bc0e713dd43d63b8904f027143ce29885c2a1e31f2c3e450e7a12a1a0487386a2a1df0bb47b550298b32185c81450ed890a42bc27550eb81ce43a6265812aa1cf123c872c9ef00d627c2871c12b21c3412438e50df81fa40e409b50dd9fc60462035c4bf1fa61f0c408872900d5436e07e908080d7039c095406980d2001403550d989a61b7a86bc233067541562bc9054a1ab1ccc40d87690675434e26d80a50275434604b808b1b45433e22684eaa19b156435350cb81d21102864c63b2179431e32c86610a3d42ee34084e10cae197435d90baa18b136c1898136a187039c82dc42d20b5430635385330cd542fe39d82e30f961d92407c7c31022203c85ec6b10d9542ee37a90b98bca17a428f50b189b242c285bc81b0f81418e26c9062a16b138c19090b38216051a858c4eb0f82206c831c7331032418a832c4d120c941a623f842d20d142be19c90ad8f921f2c3b850ab82321c6c854c81b214f1ccc09b50a58922160c35350a3878a128a850c7c1213f206c40c509d817204a284dc4d90cf60c14374509989b219ec18e86e8a12f0c7c09b50658616419284ad05d13dd424e24284eaa1231ba4847c81910361da419c508d8bae1baa845c4dd20bd422611a833aa10f0df41d550859fde1b2a841c811101d420626d82fd026d204e4099073088141fe3d587cb102a1b2a83ec08b00ba337283dc39b20f31e9483bc8110f0d41d63658fef1fa541ce40087a6a0e310b423c84410ada3f4a837c4d90d5a40ec374906d901e41ae408881ca0d3110408c90678f4a204438e506589b21ab481d880f10221cd440e9063826e115c37450618f4a204439a505f891e411a82ec4cb085a18ec23f80e720b711043d388010e5604aa82cc5490de9415e36584eb1fdf3fbc40750558d0213842b7851f0d86179437a50538c761b2a828c6570cba147a827c7cb0e75413634286a2a0973fc4095504990221ca2823c4d309ed411623986a2a087015406650418e6640fe40d8768a07b138434086f6a0771ab43655039825640de399903590361c9a819c123028d40c616d848b023940be03a85fa8aab15542a98474a05b1a3437b502b900a1c8e3e58722a05314c42e241e582ca0792813c59d03cb01d40f250098a9a4022812c5510be9026e03d84ba812f025c003809aa047124423a50218b3a0782147c167051d407e2a681c30fcd401622f8461200940762a485f4851f03641478cf2a037050419450198d0a405e24885890d49405603c81e2a02716442dd501186a60f3c1b3477f8f7e1dfa807c03d01dd40361a9843b06c91fde0b3850d0a2a065c008826c8e171c2c3fb46a18d421184354500b8b32170a804c04d032d1bfe37f80028ff318142b247e38ff21f8a3a6c6d90da601da392c16100860a440c0470d90121d32371c70d0e491b7636e84ab0dc52e061ac836e8feb014c23a47e98a92163a382c7e90fe91c06069863102be1ddc3be87010e0a1d343fa8261059a194a3f3c04d032506960c78191001e06923ebc1611701172e0b085ca8e871c2c3f3454f90121d0a1f5c7df0b710e0e280870b0fad013e1ad804f07d6153c1c1426982c215043198181001209a2687c1bb02c2344c0be85030a0a343a689c005000e064c0d2c50d03c5062e1ac80450a860db2000c15f034a0a9c0c5800104c1343e0c9800f03c51cfe23182ba8b4f0584022854302f905ce3f187f90e7d00c6296803102e501f62d3807d03c933ce319826a97031504319826b001206023e9c21519e51c0e38187d30a01172e13282670012141c0c045c78b8e14142e54b7d8e1e02d640d8732816702cc00780b496f3343c5bc8b7d07fe2e025bcc41508122de2687c41b081e100c5d04ceb99d6343c689820519e1343e107820319d133ae68d8ceb0432343a803c07903cf16740f3500589ba13c437a84b507d91e2e3f8878aa00708dc1148a64a003137424784f69fff308461184749fb73f6c0a683ad824600820c5c54703150e9e1d6845f074d3ff62d0859f097515b63e1856b90221e9227ec56d09fa15aa7fdc4cb087e3fe60948ff78f4e3fd6400872a9fe7131409484e91fe31ca47f7c8110f853fb61d883d29fd7123426e841f1fd212a427943f389ba107c1be83f29fd30df426e841f07dd3f9e31b826a8bf7168c0f345f98bf614342fc4fe5823a3f8e399881b0e353f863748fdf8e761f2c4114fdd80f607927edc105024205327ecc5ef01613f5e299858a892b136c24a48bb84ba0aaa45cc8bb1172147a7eac48b059a1a6224ac3031f9d111e2168447092a11027e9c4d508f212fc2754fd19fa22bfc1608ac49fa30b441638aba9f9f040c09b4fcd89aa107424284ec9f97130426a841309cf1214273407780e601dc25d417182b605c27e4c03d0125) (q (ReplayFast.packedGroup 6 0x439a6a9c08b1aa527de39d8a6705ba476c39d8a6713ee298c269873b21ee296c02f82dd14c2132c07381150e3a20443948129011629724fbc2dd0916460c53591f313ee25a28f9c6bb098a13548168a47020227b438f88010f8a13a48f8c41314b947be0558138a3db13842f691eb8dea1be43468328a3d319d434e51e78f862044394812ca05b138c193902ca3031adc26c9180a3cb10b421f51e381ca132c3259068a3c313740a884f6a2e7136c8b951df88ae1a724a9d0490ed51d6639b88010eb2254a87ad0f5066947763cd870ea36f09248db51db8e762994124825914ba025c0458d82a3b3133c8bf51d78c762a5c82dc4cb20b5475616282470679474e32f8a3ca3a318ec54f91cf81da416a8e6c6810d45472e1b08392a39303b409550aba15610b4530470780061efc38351c7898a449626d91248bf705942fd51c58a62147a8e1c0fd0231470630b86dca37f022c54451bd8116292a7e7c4db063a3f3a8ddca5d012e022c2098d5293ef120c26d80fd05ba27da8a3c4db228d44161be9104a373412438847ab8f961eaa8dbc08b1b191c5e3ba87168e27445c389479b90361e6a8dac03700c146ce39d82451ed1345e39d806900b6345a8d8c077235b00d404841e789b219c48d6411f82ca079a08ac11f089a04528d7c31b12a546b62eb86130dda427c3f551ab8cf646a608091a7830a279c157915d0ed1469624d812aa34703b454b519f8232466e88b876c8f93113422582ae85b30b643e4518f885a11f4076864b09961102883c08b07fe032a4f3c22d06020cd23e4c4d522861f243e5877113cd1fbe3f887eea08b118c82250e58d0615bc34f50cb82024462855c63b219629824fbc9ed0e3e20043e2912e93eb18ec32f8a45153e039483449f3845a0c2419e49ef88fe453a3aac67b063606140808485055e1d5440d871b13db04640738a6093cf08b419f4953830a0aba39dc73b13e627b487289ef029e254c07e89e713ea13444f5910713ed27ae35889e98ce2463a4f3d0e513da27bc0a7895309b603f439d89f3091627ac1a189e905d645e44f389f705aa039418b90aaa3170bf416d919e93d743944f689e9231627dc4f5814f064645e44a989f501fa1344883d0c50e66206c406910693d727ac39d89f305b6466c4a991a185fa467e07e919d86724104840519b93d60bec8c589f713d20c9c7d9519985fa136c11980a521ea0cea8cbd0830ed5465626880e52272438408c518ba1ca27b439d89f30ce2462c0a78953232703f48c8c6b7231f0c5c7f0c4d91fc145f6245917ca31b133c0458ff58e3e3fd4094518b93d61cec4f9918989b21adc16d9174a30f122c268842d01ce19142209169a2d21a62848c4d9212145de21680e722ed46163239056a307120c26a84c509d61f0440d88190ce21adc8c0c3150dd145fe0458128a27f135426186ad227d45f608c902b0d310ad607684cb0c96416a159c2b308e60ad28bdc72f0f9620527f0cfe1026d45e63469152a20f1cec4f989e90d1a0c8c883915389c2454a883c9f50d62441a8bbc645088142ce26890b2a2eb19c417f9090a2e704dc8b5d041067927be4f5873b13e60b6c4f784cb01ce04ac8b58728a2e30fa4059516b90221dac8b5516fa07e0cea8b6c4d522861f243e5877105b645ae17d8338a16711f432290c2894b12b425290b2a2d315ac3fe506f8ce241ba82bc4d50906130c82b516785564596171875722c720443b15161885a0d8421e515f86c23fb28aec81b0ea9456e3fe8698a2b3427c3fd47af90361ebc22c51578d0e1a2c28f511fa15a0cf287bc4dd084a123427947738eea1dca4f8c8210f3f1fc43cf49e993d227b488f89f121ee254a8a4c64520d143de39d89f3059a122c08184db21ee45224f8c73b13e6053c4f884d502020b3487b9118a2ab022c09651538d761bda8a8c05d0239447e4f4873b13e627ac164911f13d5452608c91490e35453e073811893db27b48a6c0972297022c6ac511389b60c74889514990361ccc8a3c3191f9d45160458d54917719d416188baa287120c26284eaa283135433a86b7062244fe37490a109d5448617c8338a20f1b2c32289eea1cf09741715099890e157c34e509589b20c7c846505f8a9a163a39dd0e713ee136482f90952242441c4f8848f0d461a144f4814f12a60c747e7873b0f96208c35b9098a27b15e489b851ea273039409550a38732425e22a8116a0bf439c4fb84d9212a44e44a9909713e2137424784f720be1a8c4f784bd13ea1a1421680e708fe27b435689e9063a3f3c39987351036204439387a30f6e04a4851843ea12f44e44a980fd21ce27dc26c84c521261f0440d8733212d44ee02e8116a2734254271910713e2123c27b86a313de12f4073812b0e52204440e9138a23b136433d911ca273439c4fb84d90cde1a144f486b7223944de2de86bf0db5418e29b817aa06b1ab418b812b206a418a889c6ad22263f3a89ac481083213a2899c819103644c6393812aa25f1314849512d8d6e448a895c25b056d433e3b4877110361f2c39987c9219e04da894c30b09b2175c11a833b0ed2206c3998819026e115c37651278bae184a891c2ff09b2448a892d09301fa1f3409b873d8eea1cf2891c7c10f92206c3e5876110321dc417286eb040e0cea890c9eb21ce27dc84a910713e2123c35186852241) (ReplayFast.packedGroup 6 0xd641b64639886e18e27eec1651fb905ee0b0817a82fb05840be417982c205e20cac1630329065e0b1819683bf05940ef44f989ba13e227bc4dd09ed13d626e84f489e71374279419382c6064a0c8c1630321063e0b1818e877b0d741de436b86b20daa1f7c4df07dd13ee26e84fa83c305940f041e382ca078a1f8c4df07e10fb626f83ec87eb137c1fa46fd89c21bf237ac4e10de91be627086f884d7059c135426d82ce09b2132c16704c9099e0b382668297138c0a5414589c605120a3c4e3028d052627181488def138437b46fb89c21bea81ec6bb207947461919178a1f31a1c87c502782ca409a80fc163203d01f60b2807ca39f1564350513d8d461a84872867f2279470636186c10bd2415486386a092d3121419390a712d10536271814c86ff0dfc23a51b78b061a7a8d9c327094946ae08082aea0b31a2c82c50f58d7640b22dec5bd22ad418e18d913e9027458c39a47a585960404834443fa1ea10fc3d2836f20c51aa6327881286df124443d8583084a1aa4353847107460eac29f803b06dd453e2ac83a2a12713742e685d514be0df420f83ed095213d2831ca650462418c39d47a5a1ea10fc2488a61085a08c453484d10e76298c26a847901ce424c3e188110f4a110431d914f2197135416590caa353134485e47e38492184a3bdc5b90fc61dea21fca6121ea08c453484d1087e123c53180e709aa424c8d3c7c30e53204439491a389a204aa21fca6114b643d41188a6909a21cec073843e8f0f1e1c38e811708aa433620d8398887f10fc1b08a5c887f017c23d842d087e1e9440887870e3a045408b82cb08aa291c1cb86852199414632790508f331f2c3cc4813885a134440951778c761a8283bc3731fda0e5483b8792a29f413452348138d9603b4409512f8d461a9c32c9054a21f41e41c9510d89aa44ba831c2590492418a87aca67046229a48598a60a11b122c2689176a0c729945348a5d0b8e025c2d8808b1b0d415e3fd873390361ccc8a3505189a2473a275c4d509d53f963228f0b8d62415a68bc0fd13d5091618a913e826f136c07e813684631cec118824505ae09648d94a6f82c2418a4fac2fb067521f64f68a9e90e3122402f8fe485b340fc19b42cf8d7e1af428f424584621cec16b873b0462091423b82d90922123c8d482cf0d76118422e86f50bda40f417b84c510e240b4537805f13da2a2c4b88401214d21c616c824508ee08c4247873b092246a426282cf0d76118422e86f50bca17a44fa88711a2e21f439d847709221aec230845d0dea13142f285e913ea21c40c8871f0d4212444fa846108ba1bd422d861f20aa18e4144828720a2293c11681851e15414607389ed1bf606ac70b478990021e2268cc42d01ce04ac7fb843e9a2f0bb438f48718c76414486188868e3f470435042cf85ae453a122c23105b2091439d871f0d761a0427086f5059e1a8c32f86570cba21c443990b88e3f0b64122868123ee1c7a43ec8871a2e21f24fac88b1a2e21fa38fc2ed1f45091616c82310e7609142c190a305ae1c7c55389f514a21a148fc869f147e468c54b847f23ad27d617f91aa8e3f0b5c2c184c5221e12144fa8a5905f21c7a4fac68523f2443434f471f8b0604044fa869f0cde469a127c5bf21e90916118873b05ae453c84682310e760bfc8d4912309a608c439d82d905ae138c27983f700d209148fc82ed045a016c1278d18848b091402d83350eda1dbc40087f10e3e1c54067808b237a29b40808489023946a616b8a7300be27b454b51758e3e20043b68338a29f443c846510da3a22912537ca7114de25ac26580e709ae437a398c7750e61423653d8a9f1a2f017c4f6c4cb01ce279e871811485b308c439d82d71a2e428c8ba86bb05b22a8c846902d22190b668ba86bb05ae135416c848513ce47b44bb82fd13d9279e35d902d14aa279c080876d10021c7c8a78a9aa2eb428c16b9175154e39fc551517585ae45d455884e7890a139a8bac4c509aa450c73f87c310221ca409580e7153d448e26991e09a2f1cec11882d70e7608b41278d16a21b294417d867523514236851897305fa1aec270908d23d543d62de851e93db27b4399822d2219428e26990f6a11b136c2f68a8d045a02ac87a4e7f89b21adc8ba48199036136440c86e893ef137482349ed92ee47bc54849e794aa1d5616289e689cf131426a86b7224613aa118c73b0462299452e809704b246da128c81b10324472118c23114c6134c39d90f714b601a452e809700be022c672423193ee1cec26a84c5090a1d5453282310922298452d80e700be105c2b184e70f8a20043c4871f214508c639d89f70eaa29948468a6b0d7613944f68a47205a47e40aa825105da08c473f49ed890a131426a82cb020227b438f88010f8a1074273508d89aa44bc3e0881b10321e9e35b908c8eab1d5453584e10d761a0437a85ed14be1e9c2488a6114b6100485547a78d0221ec43c90bb0d451d563aa8a470f4e12445308a5b2156102c52e50ab81ce131451cc4d52096139a3d3c685090a13148fc8a3922720b4c07287290e562044400871d0f4e0454855805f0d3e160c52d51f98d0a47de32f86a28eab0b2c3aa51db90362064846c31509b2423288ec6b7223941ae33d91db0ec746048358762a3eb13148f9c6b7062e42c6858844d08963f828edc6b70622))) (q (q (ReplayFast.packedGroup 6 0x39c53184c514ca107451c469780ba1a5a92fc101059a27ba903c327028d47c60738a63098a1214534920723e2437c3e1856b24be1102903ca6901ce298c2628485087e299420e90df240e1f0c3e28a670ad61e2488b84410c76433c52d805d0736156492e52678d2a0e6a932c36f090a122c531908b14cd41ee1b084c720f647928b4d1690881498e18b8136a48f491c41049f187be27c4373523981fa029c08b9117247149862398146a4bf10fc31d864514ce480e2c286a0a35f46bc220439b87360e6421d90968f0f02940644577899203a4327844086df0dbc1fb85770f0e296c02e848902b221ee2118a5d14be022c267887a9b6f042c3468327056d21ee901907690f3115408e47878aee0dbc21281588aef29843c38a6709162974263808b01ce04a4395907323ca11041b0863b14b629741b78159083e297c1d880e70116025c263878714ce494c27783f70aee1aec36d85a9026304c42c0c3d70f2e1cb22bbca6514d6297c2ea8db7087e21e443d925f0b0215dc16785f30b321b6a92fcdb91b621a546ce5079a0f227ba3c3ca6114ba022c26780e70f0e49743958128a4bb11fc839917708811e1e073847f14ba022c532843f0ab2162452d805d249a1e1a92dc6ad19c719c4671525981fa04d60538134a4a316c4928525789120d84073880aa4ab18ec351525394ba29a453285b10b8e025c928c08b1b69492e3cf8738a14f110408b863b08aa429a34cc2d50232115c34c4ce38baa1b9a3ddc09d01910dbe0ac836f0f76428c5308a5d012e039c0458ce28f77299492587baa49f134c279524d899e4082925c15923f60dba833d067022918e634482630c7145f625086e6a29f039c265842d0916040416689ef0e361c7439187af0ad620141b891e523d20d7c8a747bb94b6106c3dd4dad816a3f3a6d5c2d50c9603a48be4ce394c2297452d805d081e0d846718d3f1b5600dc1b5436f82b229a46d68a5d0116025c5308daf081e296c1b7922714cd492628f83bb0bcf179c1f647b98b22148c2b385b90f721f6a923c79f07c5491635692438ce21b9a815cf7b205647a2920c03700c536b65328a5d082a36b291fd08d0f5a1cc48d14dad94ca29a452e80970b8e022c2d88daca47b005c07750798dc6209221ed079087948ee03c85faa4731cdc09a4697890a157c1cd839908aa114c08b843b0d2d48de35b92358ce21ba2919c5e30dd947a616691e8a4630404160811c9ef70404166811c8f670dcc1f045658aca1ecc3ed47bb84aa1eec7bd522f846e0332916c5390b85488691087a2a457039c31d905aa453123c27950c5a18a045a913c4d101ce3fe4846522581fa1dd2911c0e723c9488605a8774a43f04a490ed0370ee9486e85084eaa43327c41ef43d186c247941e887970f51485e3e184e8a21f131c1b0910f23c94856262812aa427041401052118d5a1ba2907c30f21a5483604e837307c919b626984f88ccf19b42838666a2b711fc32284c9088241a42b5845722b5482e24784faa4131adc1878fe0a40f12fc322856d89d215b422052058aa2065a901c36114c142a626780e713de0d8485452018e0e1ed28ffc137209e208c2eb86ec86f7173c1bd87b4a3fb1a3437b51fb89a6123427950c58e3602d486251ef8c020f7a8efd1170f26122c8ef89eea39f122c073908d235f419c08b51438c763f528a0c7c109d944d635d86f4a2330ec41ef5105837e0ae286fc4c523d541c62c490710755433e2c486a0a187175c18d86eca153419c8f250a7a39e0e6283ac4910b120ea4838c4710d4940d607e90c4a0434124098413589ae04d2808c4c320e9400e26890349ff7135488c4ff389aa42a27edc4db21bd344e26590c290371354867470184ea1c02408c4e31fb5202e2168ffa901313547f948018cf646ba3ffc485214d1fc625f90708fc3120c8a047dd89a244e23eac42122091f4626a91348f9f134481d47cb89aa450a0d2c16503491efe0b290208f7b14ac80847bb8466400a0adc1651a2500c60ad80308273136c09c44ed89aa13b2130c15f04c10d8e1a9836286cb0d4c1b2436786a60d9a221c42d088505be0ad816e87c3135c1f04441885a110221ec42d08791ba626c86e88eeb136c09a413b89b604ea375c4d90dd51b9e26c86e68ddf136437743e789ae0f9a1f2c4d707c90f7e26b83de87c7135c1f1416d82b605b23a9c7750ea51e3e3e5878e8e5f1f2c39747b390161eca3bcc80b0ef11ee640587e08f2f1fc43cb47498fe21d2238ac7f10e291c6640087188f2720043ff475190021d423c1c8110f05035640880d48f1b20443c9474790221d1a3b3c81b0f191d8640d87608e131d9c38447b78ece1f723c0c7670f010dee3df837a8a03202428046ff90121bfa280c7cf0a011ed63ea85008f671f4428044a38f7a128a3d8c7b909451e3e3dd84a28f1b1ed425147838f6e128a22cc7b308b11c663d8845887731e341dc47098f1e0ee21bdc78306f5035638c80d480071c2400151918ce246428f6c10321a547ae24284e989aa13a28ebc1e10a2a077c82cc01704d51bb626c86ec9fab19d47ea504789c24162819c4e3206540be2709046a013058c804501582ca40523f3c1630fcd401e0b2902e99e7059480347d782ce33ca146c28d0fad09a614682689fcf059c7f3418182c206020bfc16102fd0da61ac836886db) (ReplayFast.packedGroup 6 0x49dc2ff82450d0a165c190810b056e0aec9688fd301ce19cc22087ad0e621a4c32f9139147d1a4e35086a31c9e124406c85bb05d603ca339c0e70d0a132c31d86a10d4615642488a7308360174095872b0f12445c1cd45bb8a9a1b741a485310386163a2cbc36f048a01ac4b980e723a22a9c26583171fb50916122806b14a2039c20b8aa70ac7132c899911c882f0c9481e4245899601ac4b98a5101ce4aea050d27706de105c2b18597110a222454e8a9712e22a6c26884eb0f821f0c3e287cd0ec241248418793222e1c5c20e85bb0642042c78591a30d6204b4366863d0c86038c06f80830b5619cc050868d048a2a7a050c889110a0adc12d82e705c602841c1855b0d3a044c11b8219019902860018057014248ba339c4570d2619cc08e85d38706015c00145bb952e49dc54e84d109d61f1488b87930f86420c8248889110a293c08082cd1faa47a47bd81190c7a190c2ad802500ae037c358812d0d9a020c2d592008b2f4b4c96084cb085a0dbc26a8fd30f821f0c3e287c7213e41242b587930f12445c3f792cf113e228c557897901ce0c8422091e50c7e192420e86971012021c04583630efe16ec96186710d6e1b9c3b385970ba21ed22ddc7e50d1a174c35586b90dfa1ed42dd85cd0ab618322e9c7e50ece08dc2e986110b2616ea2e9c5970ba61ed2969c06b154a294455180e724f54b463e192c5a09243aa2b1c563153a2a5c268910d0ebf1f0c383d049025a022c53f4563a4ee4b142b18aa501ce132c8d186b10e5e205436685b11501158e15180e709961a4488687c30f8a41242b58789222e11048f2863b06a614bc963889f083a4b4408a811701f603fc89c8129010e022c04180030e0e1e043af836305be158c1cd52d180b6017439d901914f14b3e0738728a58b49dc96292cd954a4b2e528810101ce132c8d18d130e5618ec88b907313de045c8f282cb00aa01741af873b20ea29ca962c0e7099644343e187c50ad6445c220863b258e295c08090cb1ff6045c39d805d087e29e220bc417258a2a5c964c313238d4b1603592c1954a42cc551504ba096443293dc2cd22b5105e20b8a9d152e134488687c321061ac436685b114fd105e93b836f01ce4b0420b92c501ce471c88687c320920c7c96144178d0a03f407383230dee1bec36084171126223c55290c12346118c2488d130e560aec539863b222e1544350811724f615fc02f873a882f1a1419186f70d82132c96388a1114a43042488a79082e1ffa963c0e7257d4b165529003154d4b0e8d18ab2a583039c95e8a5114ae4afe8d18ff19fe2443295ec0e709964aee1878fdaa41f483c38d52b9a4960f9295bc2c120d14ad625484f2a5670bac32f834925574aac36e52b18d7642ec340903d0dea0d0c38f50a78f861f142b58789222e429a957c2c102314ab68ae871aa557189435052a980762e02953c35d097537761898ddca54b09341a4438987121a6a951c59d0b91225e05483e4912b1a0419186f70d8212448528895112e4302950c4bf09d14a7e2f683eca53b42dc7e9529b816a498a94ccf7b252f1ccc38d528581fa197633d92088caf1aec340903d0dea0d0c8e686a70dc2197432b85492509430634692932182473294ac237014a0332831c67b20c54a4e34291cd06461a9c37b86fb0cc2152487f4697883a1a5a815c05d0abe40aa948c6f70df6473435386c30d821524299851ea41f02d4907528fa2a60d1411b8f68a51b00fc0c0528b8ce24602944c5390cd14a1e29c92858b32147a941c7b50efe0d8a940c5890d4d49fe05380c8952b029c54a443f80aa044c21f9074855b1f1488b87c122ba040408c811d01ba015414e81d304b6060c156527d816a40d293dc32321fe1bda93cc17d000a064a93bc47f090a2a5a7bccf790876387a2f8c5f10bde147a939c6f50dee173417b927307c9487e053921e8f67029c3d952758d621d9a939c7a10e7a04e2938c727016a1e6c43dc87b0ee949be883860307ad49b62c38425075543c687884eaa4d701c4048526986fa0fb2933c2cf0db5499625083d6a4bb2054929d0f123d516f62df85bca49b0ec43b351f1814e04e28ddc3732231457e0268196a25f1a547495093811636721f5c50107d5355e2c9876694d71a043534a698d0244ba533c6bb14c31a0437a47098e12000a52fc57f0a3d296e2a18b8090f711541f044f586be41d221fc35f23c910862cc85c486df0dbc21084f5087e29a493284d32146296c27c805d07ee21ea52ec08b06c241da21fca6109a2039c5358a5b087e48fc533443f81ce13d4210836f087e161490583f70846497452e8a5f0f2a022c8af4a6b89ea10841b78a65891a109427d44f594ca13d420a8a5c89eb494c5328a6109ea296c93280e700ba0dbc210908b14ce157c83d8a5c89eb0dbc210925309a629942468a5d012e40bc27a808b14d6107c8498a638bf2355a210c42114c1291e23883f49473022c92649698c7646a2210ca6306de47c451c91bb24d2299c073842d098a121486f87c30f8a15ac3c491170882479492f8a470842296c02e926702291086262896914d60d7c86f87c5222e0dbc21f85870842045434a8eb2884310fc2c390df0f86131426a8055074e108452f8a5d07621adc3c149698d761a344b486f6a4d3039c262836f087e161492e87c521be46ee1fb91ba9473)) (q (ReplayFast.packedGroup 6 0x3e8a122ca9d09a2221c445848f0e421a0452786b1228e1cd484190530d4501be1b780a1087e1afc0a782450fca11f426984cb01ce0f14037844112da022c7fc406f906a20c4073867108fa18ec325896505d61b7436f85a9096a0dec07d80ff077201bc3f58345046e175c7b486950c1d1fae1a48223113e183c30a85cd0baa0fdc20d896f24d225aa037c4d90fd61fb4824806e913f1a54444c3151f4d0dee32486710c7e11f41bd47e58996039c23f873312ee123c44291f90c76259422087818f5a1cc489c473388fe039c26984cb01fa158c31d88850f02498c53b87e50e6d1afe12291d1029e17fc4bd85630e662ac43258a4505d6134c31d86df0d7e1b748e885ff237e025c2e28d9d0a621a546d847218d1a0c8c37b86c1091e430221fc36f014209140a78721087e03f48c880e7048a158c31d888520062aba442c48f2099158e07e847f01ce132c2b1472188fe0dbc3908979106620dc4bd9051216625944bb848f25251f9688b913a8e430dbc07e84db08fe039c26587e50ba22acc34683230dee1bec25586ab0b9a221453c841b00ba157c08b871b0e3a1c8405a90490fde1dd409480bb0c252216265842d091a13cc543841f01162a4c09483b111031d9c39347e581fa136c23f80e70546132c21687e5155e414435891a31a261c9c395872f0c9a1d9c88b9073102a045c08c91e50d9a01641e182de8fcb03f423f80e70996123c34286a30c76158e8d784410f461eb405a8731213a1dd2122c245029e17fc349877f12ce039c2b1477f88fe039c26984cb01fa1e143bf8a4900ba045c88b873724c51e1607384cb063a3f6a349c14f0d2620cc41b896712f6195c3f289768caf134c32b469381fa1e1434888810d7629649078692910303f423f80e709a6132c3f2877f149201748d7863b0c961b7c1758a368eff03f424684f3237a107c094877f14991f9607384cb21c6497a3dac2eb0dbd1e1607e847f01ce134c265873314aa1e0453b805d252e045a3c0c48d09e62a1420f808b243e2a423bfc0a724391cce07e847f01ce134c26592290e6646fc544812910160d843938a7b016a107c54a87748e6740f421082f70c76434c83084408caf123c32b411188fe039c2658110848b039c0a782450d2f1a5c399475d94ae497c7f18fce8e6725e493d89668d2f03f42e88a57241e497a2e8c0fd244e42348e780b9244109160a782450ba22abc4bb911314a91746156843f92f217fc2e3809724a225b2156c47f01ce132c07e82ad02521c9c39580b5222e41cc7e78119022e110402d805d0c761cec21f8a48855b022c8de9113150d091607384cb029e0ab412285bb92ee158695d8a54855b296496185bb12f50916247847f01ce132c0a781118222110431d91cc82231e8c3d680b50e62468c4bc914714ad02861b792770142044454b84c509d61f0484f8245149e47443d38a9e848b49dc54b84c5048a2a6c27587c50f2604041668fd50cea47a47fd863b0ab21584072873b147a0bac15683450b9f0c347d345bb8e661c9a122ca97098a49dc2ff84eb0f821f0c84f9049048a2a7c2e7868523ea44e44b891d3147a0c8408586a10d460bac15d84910b75173e54f911d149d0916210913923a504461b780a10b9e474412284cb24ee039c34b888d11222a8c55386710eba1e9c40e90490ad6110431f86490d2a0dec22a80fb01fe04441dc84d9099604a403780870f021e1486643b989b2132c8f2880b0f461eb4043873111110dee07383b90d6e10b408b805700ba0dec39390e886f7136484f87af0dce17542e8837a8ebb19c407384cb22d219c426c8891111a039c265863f0c920ee408c811501f603fc02c805d0e0604a444487810f464792381c6b723b61c9a1dcc6b709b2132c216871b0e3a427c3b390490dce0ee4094469786de49dc2e780a123a21b1c3ae84cb01ce3f4c3e1856b0882479429788810d2a1a5c7e987c70fde107438146978996039c7e987c30ad611048f2852f0f8e1fbc3e291170f121e4c824841d0d2e04a4043808b06c61dfc3f288850186045c07d80ff0f69221630a90130c2522067e987c30f8a445c82487c109aa039c7fd811523be115c07d80ff0052157c26587b500de04a404588808f6b0d4c45381290f03022c041800386c61e04001475d81ce49dc2658fd30f8615ac8f2835320920dbc12285cf0142474455887b50eba44e4521475d9132132c0738fd30f8615ac22091e50a5e1f1488b90490f821354151826f0252021c04582df022e115c07d80ff00dd0b7e02d805d05be0d8c3bc875c8f6b474455888991fa61f1488b87c320921f0426a80e71ff6045422b80fb01fe01644444709807e02421e2c0fd232101be1a9909f099610b435b81290ece1b9c017806f078a1c222e7c245014249dc2e787b48e0708dc89345cf86de01ac5288aa324be1c6c391909f100a47a42af8a730b9e447455345cf859a32ac08080e7099641a431d86751b5628fc175925f0e421fbc35d8325251e1be423085cd229e0fdc44243b98116020c2ea85d10b9e1c0c1dc4889a13e132c21686b702521d9c373808b01061c262ea85cf0e11221636e83490b52088c30847b580d625cc5288aa30d3b4a5c92f46939562497c52c46738cbe1a822cbca4505822962210d03d06861a8436e85310dba1aec34084210de909161b780a10996) (ReplayFast.packedGroup 6 0x123c89e4693829e2a7434e8a4f153a25c407e873315361a4c4f58a9e8d271a4c4b84733891e1a1485286a714fe025c538858501160174390c06919c91c1e95483a28d3b053c4b884d1228e1c1c39a469785824652326c7ed0f8517460728ffa8b772a5c26292770ebe13aa21fc6ad062a0b8a1b8c3fb0ffd098e07292ae82231ab418b91a920da1ba2050c36f0142053c037843f0222428c131837112d625b42b0c08b24ad0dc68518371078a1cca1b8c0fd23a211fc0738a7b00ba431216fd27d0e35098e851847f029e098c1b8877f05bd0dc685184d308fe053c265922907ee108c1b8896b12da25bc02e8a5c86e31dfc13142ada1c6045a131d0a309a611fc0a78263055a0b7e4b3897712d6040416690a912d90ab607384cb0ac618ec2b0864b0d3a296451b86bb0f69098e269814f091e48a413185630c76439435091cd0af2188c45488ab24cd04461b784cb02220ab41b882df12f225dc18fd08d0d5a191483f42df88fe344c07384cb05be191418f81370e6a4124094808b150d0b7e07e82a308fe039c2658aaf0c9a414493187350e6e41242b59117025247944f78117010e022c16f437188fe039c24788850d0a18ec85286a70ab2161439d856312da25ac02d840f20f50ab626c847f01ce132c21685bb091e0ab431d84410f46158c4b381010cf61e948d787af0e76015402e837124da25aa2ddc0e7099616ec3c089768b77158c2dd86450eb916ee52a9113155d0ab604b82ad12ce25b404586a10b0a160c39d80690596016c670411181ce132c08885d10b76221431d856312f620cc41b87208ba31744073923f12f1174608885d115661a4e34683230df617b405980a51bb916ee4bb859786263f6a088c6970b76123c08886930c76158c4bd8833106e29a2088c0e7099604444bc89670cba2592088c0e7099603f4088859715651a5e07386968f0325e43f289668b77039c26585ba8d2711fc24786a1239a16142c18a8912f6296439d8a7b01fa0b2c854443f81ce053c2658975087e498c39a90490252022c541443f829e25d421f8aab155a4744349443f8ac618ec2e88aa9091e22148e68a5322262ab21cbc68521490b7640c87c0848b1adc3b340f98e5e1d92050c0a124ee0dbc122843f106248ac03580f91546039c16e82eb147e03cc32582d51c650b7603580f91546039c2658a81072e0c84952808b0e760b7402d8ff502290e5e03580f9154619c48c9897281f3039c93b84cb0d0a429453980f90c76197c2208781147d03e635085590b0a1cec02f8a8106c247943d487ad0f161b8c84b839681e703e400480f28ea71eb43a98284911f27bc962871c9063039c265806b14a220c4551925f0e3a41248bf8a809063040441882c1059628fc39d88358cbe480a418c0e7099641a431d86a10b0629cc8548a809013104c04588088fdb412489c443fa4ee01bc55084cb25a213a42098a82870f016c4f34245814249dc037836f048a0e1c21f91d100d62a9a21fc0e7099601ac449888f14a22a8c5538101059a19d492f86bb20d21c6c31d864b22ba28fc17586dd0b7e16f48a986f505ee42e4155825b21f1108688b87c51fa50e1e1b7806f24ee0284122806b1126223c9588aa684c725ec41988372561091607384cb15422ab48e88a53048a2aa492f871d222e41242b587c523ca13a454183cb025109169158420814301bc1b7824524ee10fc1318aa50142295c1c38aaf0ce23f4c3f5c7c10bcf427c8c04387954a039c2658685214a29e402e87d10832429a050caa509b219ec1c380a1155d0e1e08080e709960e1c4f782cb0e76161491586a0870f10b438d871d222e1ebc2b587c506e24794274835f07ee0e1c53c83af8922160c1d1426381ce1fac35680e709b249dc265842d0fda1a1485292c71126223c53991a320a2344c393872b147e18ec05a87670f12445c35086a324c60ebc2ac85850ade15e422f846312e61cec190805f056e0e6c13183f70806147c2f38a8c8fdb01ac965465d8202193c95b443f81ce10fa2b6c6810dee470437d4245a4ee132c037836f0cba15b412287ed154a2acc26a868d06461bdc37d86ab0bda2a4c41884e907f62a1a418c4cb085a1f043b383b1150d1fb607387eba58e48fc551456d81ce49dc26586850fd642943f68aa5114222945598a7906461bdc37d86c10bda415454986a1080218ec2b647ed8d0a039c9638893111e2a9c19186f70d8241548bb905a8fd7132c5558aad112a29d48d1872b20e647941b08a828cbb49dc037865c8fcb040416691488d7f15340cb45978b2e4454522465d8cba4b4a122c24515511976073843f259a039c2658fd30f8615ac220863b258e295c86592030e7510fe5508aab234e3f4a122caa11fca2aaa050c101059a039c8ad8ffb154901be1b780a1029e01bc4b88245087e293c8e88a9f0cba2a6c338831f23fd19768e88a9f110a474c07283171fb6133c53f460f829e25c4443888b0cae4a6454d443f89a6053c4b880fd087e2a6c33a860f24122a7a307c2cd0d760c3c8a38fa70e6e0d0c3c991430dbd10fe0a7897101fa221c44586570cba2a7a122c14f12e203f454e8245153e1ab421f89e9153510fe54e9113149e221431d926306f746a48418734848b053c4b8824515360dec527832307720d1c11b83131eed0ee61898fb286f70b341878fa70686)))) (q (q (q (ReplayFast.packedGroup 6 0x367a52bd13d0542036413647f78d76438c37c46fd9f0e083c35d86f923a21b743318541012e438c31a8e2084d3454c34386bb0df242e413482528b47168c37e8d7703e2358a37ec1f31cc5168e6d08ef503de3d0a134d1530d0e083c35d86f922ae166437086dd09a612b485c85f11f0e11c4239846123a2109c2d18269038e07245bc45a38696025c2d185990fee1bf413680171fb246ba37ec3310df91fde198801104da1bf6710806e8bdf3e1c107915308e2118435d86f923a2295c2f285ef0b32452437086fd0fee134c0258349084e070c5bcc3ab16f23e4252bd15322ae1aec8a986f923a2449c107868b0d0e064437e801114ae09b489e4a57841e0d2c8a98473207a295c52e84ad235f05340a95191800a004407851498d1606427c3c6bb0df23e1c10790e31eb9026600d800d013144f60bb8663053541fe09284ba947728dc51d830d20fd3e1e1078fb29ebb0b847a24f078e2e1f3277fc08b019d3b266d181ef1e893b162a0817a901303b44044e6383f63b226e5c03f02f1295e107903d14ad083e81e82eb1dfe3c1c7ae820f04523e1a107c20f1e0e3bfc175903d1b960b045214dcb9eba398c1a391d105d618d48a986bb0df2438c6e580972279372e04b8d7303ea07e47628dcb1e6544f60f681eb2292372c6c94f079dfe0b34107cf5d1dfe474417586350d761be47d38203041d372e2cc853d227a0602107d0e31e5a0aa47839127041e372a6cbcfa520c2365a7aece63068e474417586350d761be47ae90e323213d768e882eb1cc60d1c77f86351eee0a947ae518f80ee3f2277fc2eb23a218d473183471dfe463c8d3cf5d1ed209d413982711f06387c2238edea3233d547b082e11e45463e731822922ff0cc40375165a092485a77fd1d105d628dc73183470d761be487181d9156a03cc11480e71c0d35a66b48eff03f23b728afcedf1ad607e4780515b9dbe080c7674e639cc61aec37c90e322b3076473d51559e7e09c4767514f80fa168c7e0cfdd097536a67a58f7703d207b40f58efb1f8241846d450e38b460782731ce6323a2454c23089f705d640cc5288a371fe313147f89138a0670b3474b4e63a29e0bac81e91d11cc629547c3c25d1485398e81e82eb23a2454c239914f1f0e398a7cdc12d2372032a7c3cf87206609748714f87957640cc0ef81d91cda09c413a82731ca239e42238de29cc7474481e82eb229e454c23089f71e261aec4cc8f9b1d22398c55d8273098a3f6a731ce911f0e0a9c1398e630dfa003c8714f9b862626627c5c1c702f13e1e26292ba9333262412e89989e272b9412e8b289dcf3d7477481f71f3538867108ee703e207bc6c94ee79dca07cc6af4e219e663b140fd8d729ba337447108f5903d23b92710c1ed03e23b426e8cf331e4207dc76242199f0e084c10c8f13224e37426fcce211f163b9c1408df89f1709fc13e8e289c433e2c71082831dc145268a48d5f03d236028a7d1d105d618d4746514983de07ac7684873811221ca8a1c53d02f544f6005800d22ad44ce267808f025d449e2a8915ea22b120c27550a7a14e13aa871ca4303be0c34871510387c643a624c84e8a1cb08a473450e383b239c2260c4c109d14376020926aa19b022c862d10d0f864124262812c8c5718bc1f4862aa183144428b85f68dfb065c34585510df942a688690a784a21f0282bd0571fa9127624e83e0947328e439a509d89160462815c48b205518de25083de8c6b099c31b86350ded425e0028092a0ff022c6d44e678416399a836c5e306e60ec490c86ee875b04140a5814902120eb2834d1570df5418601f8780a0a701c4058501381ce456a3dbc5670f6e1d027fcd29d23d93fd60fb8eca8fe3039c3f84ff38a2a19a26eed11d13a904160908105028d36ae00b81e299c309741868e24901311e44044753a31e03b412e8752995707d40fd8e1a955f1f0c8864a9582021742546c3b107c51ff68c7856b0ffa1eb437180ed0c961a6624586989063039471e47e1898a1f823adc8310eb6451a540c2371eed29e625a86f894eb133c8aa4a5d89a6295e8a986bb0d0e1b7c94486e093d7042490943d1881a0ec48f783d093d309741879165106125e63338e4e917722ec27b896788c2118c88148bb895a12ac192926111530c9437b48a781ca37ca452c0e71be5228e2d886b10d992286245805d1ef520c608188308cbb03a432e489f8a2a17123add04f0eb5225695c813a90630c3c45d478f8f1e2052403c3b116311fee18681d91e951fb623f90508fcb1e6c1f147b588c613da3d4c6470c8a2b6234dc30f1319111e02184438a820602210c00724790e3618a8ea48713108408c411b885a0e243d187ad0ad61ebc37187fd02360e3434d438b81fa437409b4389885a111c221838b02361c6c37187af100e0e221c5c38b07221ebc3fd869a8f4b017491c478788fe122c2428bd485bb0b7427447818a7a0602197c4e309c20cba3bfc10102311d7e1b091e48ebb001c0f1465d89921972399c42309f11a7624684f68d27456488e460f9576191455e45bb89a204b2050c30302063fcc19c406f86de01bc0508a990b76053c4b886930c1e293c1b791d1153e2a648518a7100ba498c53f87390116103c38a87868c1f428c538805d0912134c0a7897101fa221c445860f153e3f3c39b911704c63dec51e8a9b0cbe) (ReplayFast.packedGroup 6 0x1cc43cb8817243142fe1fc91baa10342fc84052ef89064baa976c81b2111488635892210d954bae26184eaa5d30c1c09c52e7a2f604b2938c0a7076249c409652e5899e022c125812d12a60cfa971c33105de3a82970c08b0b0229d296dc7170f591ea696d87a915cd0dfe347837ea5bf1aec96ec3290ded4b6e13787a90c962f5a331c6630cb6147a8e5c40d23954b662da8d54a4a3123420f84f2a10f092c19f4fed87fe3fb2821c05525ad0fce1f99087013a410a3d9c40f07621eca8b4d16924a22bb296bc48d06fa107c1d252d5881e033a969c70f01994b463d0873d0ee91c1e20f837d091a1c1c843453b8a7614c41d152cd8eda0cf2965c415011a16d41eb52c596fa032a802c5ed08461ccc80284f2a43b136c90e52c3889e1e0a960d0b90de94aee34686f4a43b0ec405383ff243a1dd422787830e69162e298858aa5731914365511987621e6c3b3844f223145a6928864b17b91b1628d851706ba1b1252dc5090a22162a344c47d22d10dae15d82b30d1209aa0c5c04514b500ee1b58369031600ec29a81d4a56f186437a52b180ba3412957c0691a091c4e16a82cd1579185638980cc85d316d430a415d82ba057c17452a180861e0294fc07101594a7606c826aa523157c94852998b6a4a5e121808d1b0d227e283889e87b301f425d43d587aa12641ec5291846e079a947c2cd157d4a262e38eb6a4ff16dc556527d88c2118c15b4def9bde072c75751fd864647f293dce931bdf37bc0898d0085630ac4136410785660aec083826aa497074492581d4a4f309c471352778d1a1bea22ec45d097549b626d9274951b02a454647e5876202a43f243fb87f61302933c7371f9d499616686750f26446c7ea82ab0c76096c14e46e18d761b820c6c18d0041498602e8b0a85bb0c5416e473f88c21cfa3ddc317246d10ae02a87ba87e30fc41fa837d08554946322864715b5492e02581969fe714147f9523d83b20b9291cc177054148be16682d51571184e11a82fb0bb20cdc30987ef0edd48ae11a86710bae0c247c85221a32e0cea90fc005000e02b2843c48d083e421a90ec3b1014e1dd492583e0a2e70bf48b952198d9a485e24d9264a4270c2c8b9520f861604da16cc2ff05b247027f1c2fd01fa04dc7f19030a4134824323864515814826563864b16c5481e0f1850503013eae1ad843508e93cbe7788f691f563cbc6ce4d339a8234cc0fb8d369edb10ec7b6499d85fa267221ec42d098e1e0a1c9c43d072520f615082990c6609b241dc83b107a008242fc85f10c200823dac149029612b43da51ff8ce21adc2ea89f0a3e316c42db89748ebf131c3af499d85f20bfc4ce4e6382c6398a0b7c1ad02dd367e0fd8d9e9147133445142638202098a83dc47b20f5430e33d90c2a3d3122c8f44f7b89163dea06ac43301a9476e17591da9f1700e47c551ef80f2077a45dc48f23991f5608592068aef11fc2bb47bd89c21f52017c02f0f79111e0a788ba852f0a5c22351ed89a648a28e0c6b705fe48d232bc657211518de2ea86370dd51a2e171876522c6413c40e91c08d0f1a2c34390ff21721be28efc05d245d476e32f86dca3a7121423f892a8d8b1b1425d51cf9bf238cc1388dfe9e83071c0be4b7996f23d028e0c3170dd2115c86951af849a16140e95153a2923cec0fb8f22a29307a40f88f64a27b0c5c8f8510f9b0636640f68d74a2030d741ad929e875f0d641ad83ae8c9b193486f50cb82160aea858c22b1e4d427648b890706c224ea7ffc2db2139166e80585c10b361bd21e8c373099e12241b080e723ca443c3d1879b07a1344e044808b12d9297e2ba8a5e8b3f11fc68945498a92167c28f4b81891e1a049484611848616cc308469389161a4c8f44041808214ec5c044df86263ffa05bc4df09c6001400380b6a07f15340dd853724f13ffe27084e3061a0c544ce4fd9809601827c8c33d207e1bb27c7c07503bd32d601f817c88d711ac236846f08ba32d47ff4f87991207e46514f438a9a0642797c1ad03ea1cea0e5c53703963c5601c817c996b07ec65a4ef5809a063a731c54d1cc53bce02581929dc7012c764c54d0325398e0c980150a3d1ede17e86b7098642c2302c2fd238d149e0e0804b0aa2064a0b7c5270c0a15143db816e9c4311e495041718aa21f9a013c02702e1367e2968d9f02e705cc2dc4da18b32154430c91009b3f00b40b84d8f8bc61baa6b1c90f1216008252ec03524d5295e13e82731da117ae2f5827d04e63b922f5ceed04ee3e221cfcdf31cba09f474b43818bd60e041f6436d873e14d401d836c94770ffc93f487588823fdc8ec48098a6214e434f47f7890213b237ec44908aa17be27490b721a5171626290af09d508662ce853d0b89083e8a98687041e17bc10c801f1f0e47441368f928c6b039c86545ef82ca083c0b381611f0e09a46b18f8f23a20c3443a4269801600640484219841e0d242f782690dfa025c31a9153041e1a1c8e887f71b1e295c10786bb1f0e1be481e91d114ba28ec4048d95237a0b0c10c8f2c90132a1455188091535363e2f782690c6a454c34391d104ce454c107868723a2295e33186dd0a7a295c12946358d76083c7c386f923a2186c36e866321c618d47978f8f04263c5237ec269012e1bf26b1cee31e5e07bc6c746fd841e1bf429e87f71d923bda5bccef303de)) (q (ReplayFast.packedGroup 6 0x1a2632582d50d1125b64b880e70ce2460c4b984d30d3a25ac8c0881d0ad61d7c4b64fc180fa16747e050afa15e443234cc0e50c8e1a629cec2711f31004e009801901614e569cb9394a73710dc1355399a72e26229cad39513154e5e9cb89e30c9e27429cbc6470c96274a9cac645130948269048e529d8707cc76152099cd207bc6a55169a4122dcc5b0864f15892fc68b48bf115d6193c5ed539386161ab484884572339408e2d290e30de916362c7858d0d0a408a9b4c08926d14e467d18ef7033a3c72992c1c914dd22561b98403014e22528e4c4cb23910d962049324804b0094292839108760d94993d3270ad1491e2f180a9248e1b9a95bc4d3256d4e3e2de92c0a71b1a1415b532b89a24caa9c5c0f31c790b3e24784d305d6476c32f9283059d3fbe35892fe8ec70c543b1937689833fbc26052bf81ca4afa9c4c4d126b1413e189923d209e1d929c3c5bd0c3644d29bbc6b1247944fe35882e2857f0afc19c45dd86121ab4261848526ee13ac89f87c10f861f3433c8677213e420c3b986eb0d9a1b2c19c85dd0a520b44979d2f30ca54dce17d912a8e170cc4345c1512115034635882fd20ca400c268868b2536034413d93730c6220343a793370e1614a432952b7a56e47b2164c2c922414e16356908ea4570b6c91553838f4e20943b9921aa703014c0c9537f864e2e0295bc6bb0d024adc85d86daa6fb123c535537b843a0b929bcd1a926db18ec45d50f189861214878936ca43708d44fa454b8906486c8e042cf8dbe1a84351854b059d046608082cd0231423e163908ea6ef19c416d9090a2af455c89a52838cc23a0e29886a09ccf0d4c9414e618d021bea50fc54d0fcd0e7602d8a1e86d30e741b44dc39d320b847374dc18e1a4dca6dfcdbf1d06399c6e14dbf9b7e08441108e609b7f37041068dbe80e70244039814480cb003c0038064a6eb3a1c6e280bb1ab14dce3188260a1bb437452e83a4a6e33a8475283411d0d4dbe25c814ca6db0b1c890477f858e1dfa8a8c48922a14abe02e92aea6d70c94107536981f204ba833d0670ebd4d9e9b3827d04ee3e329b3ce3504e238aa746cdf304ee3a321ddc3bb07e94d96008801701614d8e8938551016643042fc85f7205a141487f4f079e0e032a748c6710cea2afa744ce911cda0b847445361887203da8b2c4cd011645942dd444d8092018c00380b08733113422a8398a2571f043b0912b05c52066356830b200a0cec22b8818a6bf0c841a5535d8bda299a9adc28726aa09ac00b920680cf012c0de80669bf737ec13d8eeea1b31aec86c45a58b4a07829acc0e51fb521ee3cd80b510f547768b791c0a20f0ec41ff80a907c6477488353579c9e3ec413e8f0481af035c07751df8836477a937c2fb0b890f7622783dd0f0545f61f283e308a645f27c8c5e3061208cc7c8478d87620ffc05384cf01161dd496887350e721e3438a926ea6ab002400381e30a2a09aa9a9c0230a460f3c1c88362a187208c861514181ce0e2a7f1c2fd09063f8c09b9173016a031c8a050b7a28e42dc9775351898a13aa9a7c09722894d3608682b6a697039c7ed5349865240f22bec57d0ae643fa992c79b016a4c9298fc739263e1e7c22483e4a68f130c8f551a785a246823afc47b0ebd046e244811a873712241cd4875899621d2874c26f234d41b61fc906c8d2f040434b507787f241da1e8c3fd07a1291e52386fa8dfb0c5c0538407227a1bf4874534588a61bba407c4c3101e4baa9a1c58907514d06319866aa67f0c0c1858b24a43301e490c52d1814e4b441f147f788321fda09cc0ab02714cf616882c116014cee2c286a6903320643b4533980c6074a50fc05d143d4cde35686cc858b0b1419e46eda5e6194231bc6ed08a618da999c0ab2665028616380a0a66b015483a4ffd9ffa17d2400c2cb1001047602d811ca09f413c09b4823a4a6208a08ec2cb02394cce183813aa66308bc066532f81fa4012953c435254d089e113833a8cd3142428d8668a65b1ac4995c5b30d994ca6125823f14a5161e2c383a287670ecc90053278ef21f6a992c0a726490ba612182e8a64b04d422a83e4a1d31ce405a879f0f8243a41f041398dea1bdc2e682f7263e04e2990c0b50f364c82991c68d06461bea990c3b110f7029c43d531f8e7202d43cf87c122054c7687c90b8a637039c22051e381fa478a90ac0e72429478e16a91e28b2f132c2cb531981ce2b0298bc00b003a03ba2cbc0e70b2d1a1e34386f6a62b0024283826a893f0dcc24f8458a34b469419c5313808603da7ebd0470b17162c7eb86daa623090419d530f83f63a028b9c2db22e5206e40d833aa1e343c43b8530d808605e215ec16702c60af28d2c76b20924692985c2f722f14c2625586f68eb317542fc8eb88633040c18c8759228d4c1e189838aa60b468c87091c2a60712ac96e52ff89a24bfa980d0b316b94bfe2db92c522f745ec36652fd8e6a40d2936c3b124d94bee18791249fbb16747ee52f98b52443c0f981f91e45449626191249027204c17252f786764bd64a9812ca2e703f48b952f38a021fca962c4cf011e04b2840d2c50271034e91e8a9681a303440699080a5db0bf4976527f8b6249fa978c0890259486602680aca1ab08d4802d0d521a50fb680285ed084612a425583ed08e21bd28ddc5b109a2022c20a812d0e5a) (ReplayFast.packedGroup 6 0x14dc73a86090d2a13f43ed8779006603cc6f1403380664032022c701052200cc6f1402f80460e146808e510a8601142d38181033209bc736802f19fa072c73281bd1cea39a472f85230c12151c2b38e6f0fb22c7c143854f0e1a39e47358631000100be73683631a0239442a181c680473404728802f19fa39b40118e730a860d8c0e3c7251cdd008e2b48d011ca2071c0e48e75005e148c7378cfd072200a41af870100ca010c01190fb1a911c0614882931bc639e4380900c838f340472881c7008605e41488e6e8e030a4c73c843b050e39ac3808e6c8ad3340472885a916322c4401f8e6f038e0a4487d41c7805e01962b48cfc805f16a45938d011ca2072c73a8523007216a47c58e65038e15042a18e791ce601946a78d49050e0a44017406580ca02426a6c1c320bd34060f88e7a99bb0a5c2a08443251a00e466e8d0124f607cc2b44cdd9a6233740898d4c9a9f3a746a74e9b88763aaa017cde31cd639b421d8701005d340668081f319f9399601c8f409bd737ac0898e8e80470a5c39282910a4214f401145699cda0d8e0898de280474c9401180431d3605e40cc81bb1d1607cc7578ea71d3e39942a385690fb61de404683629d1739dc73a8e731cbe4d4c1c88547264d370e6e18e8a9d3f3abc1c88ea69d37010c7cd8eb51d3a14f40be81c91d1e3a6c34a8e9e9d6b1c9429b853d1d693e6e0f98f9b1cf21c9429b8e750d2a39b275aceb5225e3aba74ece9d1f3707cc7374b339d763acc34a8e9696632cc46a481e91a8d2cc60fa81eb1ca12cbe04b8d591d0e07ac73d4b279632025c5884b1f8526110a58ccb1903f207cc7344b199cee07ac7404b119a9635540f68d4895730c0416390ae867b0bec119833d0ed6412455c433d85b60cf2584c76d0f12445c1ccc39922a12bf617d90d68ba30b442e8481b898a206a55cd0eb17611b7e26280890dbd1df639e88250e721e7c05385d522f91dde9318fdf21291c16246841f256a49a2328c4910d0a4a022e9d01f0d41016602c85d285b30b6c16c44ffa5361c3c94a435386e6100c1f240d586a614bc1b187770efa1c1432884ff0c62035437f4865830a219235ec6bd0c711fae3f591148f5b1eb43af4aaf8cbe22ea53cc30b238d294e18a923c948f0b6c9374a3b89964c6a3d6c7ad0e6243aa001c0030b3e2c7a506ca79148d21d6073847f10e927b604593210e1e28ea1b3c0830dfe1ddc1b34997898a1932469c1591d411b2601a8063017b003c04940038006265c07e80bd0d92234c59384c521be1f043e180b520921dd405c812c91a71b2402e8b0900aa02f400189971622022c58f80e708fe202c22a835f0e4e4b5c9908b188d93000c4cb86c9163d1b7e8f390de8d9303f4073847f022e1b2438e40bd8006265c07e86df163e039c23f81170e361c7405a90490eea02f422a46df81fa031405f87750e6a412458f84558996039c09440038c762c7c00183f708aa015402e805b018a2c2450686df16621914597849120e11b7e58483f70dbe47ec59346df81ce2abc265902088ab000c1fb8b1f08aa2bf436f8b3127622c9c269814f09f11b7e1fb8645165e16849d88b268b43123c0a784fa88ab2c7c23f863b08aa2cc43228b2f0b422c9c97586df0f85234634090168b4311fc07388bb16661b7c38e85a1022d1b7e07386c9a0924ebc09345a188ae20742d0445580060fdc58f80e7099604ac4f6904905b61f0c59791ed221a2c9a001c6c9163e4edc593800308aa2bf404e86de8e53464492046df89963e6a22ac09d0c76053c2238b3308aa2c243948b3109a639fc8458463165e192c55c86b705d61b7c25c814705ee23449d780c891a31c3c3b0923d14a51ca6073863b0c8a2cbc350855920cd1156073848d1cfe2c44598808b01921ca43884003a76e2c9c58f863b00ba016c5848a0d091a000c57e8e7f166219147f64003a76e2c9c58f86c9013a43ac02e8b0900ae016402a847f01ce132c31d88d311a21c9c395879b222e41cc7ff91e508aa03ec1af852f25ae2c641f083b1076e000a7ffc05b141a017458480e71ffe3fb68678b2e9cff053c4fb4807899e022c7f646c9a7722c7c21684cb01ce201c25484d316622c4404581270e4e1cac39690730f2e1d7c5848fe91632135c1ff83b107ae1b243b34807a7722c7c9dd8afd0c76201c597848f01ce13cc1fb8e7f05ae1a8450685590b122c2402e9067a0f62c4273fc48f01ce39fc59993bf161201748338b10a77f123c279841f16222c641d893bd89b2132c21690eb0d6e220273fc6810d3e27b402e805b161216245064807a7722c7c9dd8afd08fe039c265863b0c8a0b6c59890eb13da39fc395805500ba2ccc8398b090d76479424686db06be13cc58885a925ae0fdc40392e0a77718ec0a793bb20022cbc322864b16622ae44fb82eb08c61b7c25c8144a777053c31d84ad09a605145988645208a2cba9dccb2727624ede8558b1ea76b0c2c0968727016a427c9d9d0d308ae48429d8c41316214ebe0448a52a75b1adc8c093ab862a20748b1923c9f37294c99480891f3549c604583ff24e14ea69908726a74f40d481b85baa42703f416d92128b430c2490843bd8b420ef2966d11725994e9626582fd269548ce18a9232875712441d553a387d217e29d0c681261240029cfc16702c60aca8c1c6ad22de48d2113c2fb044d))) (q (q (ReplayFast.packedGroup 6 0x1746a992af1d66341417581cd069d0d56081831d0cf63f8435a86b30936096417a8c5b18ae27dc23b92670e320dd41aa8dad0f461c6c845805d1ef648c444c852f15351e2e43e91351d6645c44b580a51b89162e4fb84612116134c39980971ab246f42c591bf226a02cc87187b48b174a144b6432b86de162c19546bd956229648158aac86570cac4ce8ea48b1740bc0e3c46125bd04f617a813d0d7a1aec95d88050b1617a42f284d3205a13742b4896510661e2c32d8663038d259617a813d0d7a47444b288048b17474435d902d0b1625968c5836e90fb1aec7eb458b92ea054434884d304b213e42af858b1d651e2e17a813d0d7a1aec816880512e21ff44b246bd8d7a0dbc40282db0f16428c53d805d10f91e2e35e836f0466201416d88028d7b2014269878b12f61af407e80a507ee1dd439a873920921c5404b8a89011647646ce811301912016402896f1562123c34286a30c76167c54f496fa3a245e41b782f713ea25dc4b7932e93eb47443454805a1ea2ac4845848f0d0a47e40a78a4506de08c416889f50466200e12a8f688f17122c0a787db148a0ad454f4723891e47e21ccc05d0abe106c84c8803100a1e2c39183988d13039426586888d7b3aac27c465b8cb61af2376c0a91a5d0dfe2eb837e827b0bd409e8ed68a5f28ec911852f0dd925be11682350e7625bc4bb8543153525be2478aa923f225d452080fd05a2467209ec13d14c604f42698259211625bc1198eeb07ee13e24b7c13d22120b6c338833109a6088c12a92130e663e444b74ed785ea04f4037825921163b5a775c977014a4a6c02e92d29daf25b407e83c51536039c94d871b1d4d354e27e8ef492db25b44bb413d827a0dbc0a783210fb613f407983151c811f6e175935e827b04f41988d5304aa08cc3ed848f23f243ba6a9c23305b20cc41188afd0ed21dac84f9049230243ac33789f515352aa62478a778d0a4cea3edd18915511ed626984f91cf6371410e82051d721884743413d827a1ed49c1836e8f6b053c19087b486ff0c2435b8758827b175c2ff810b0dca134c26e87db07ee47b46a9836f061208d4915841b04b229dc0a0813d091a09546458f7306fe3ff23edc5d70bfe1b946a9836f061208d43ed814104aa3f0c9d18f6e9aa7134c0a784f927463ae2552c14f26bd0bd654e82f51549344e0038180953b443454e87c295670c8c3468cfd0ded2aae1198efe89ff106c27f49f5891e4cea17acaab05ea27d40a84aab85ea053c75549f595560dbc11989f50ed62a7682490eb15392aae0a782f48c6f427c3cd85d5081218da531c33102a127b61ff89ec93e31ab433883fd0762496c2ea8a6313e12a4e2ea8a8724851e3e3c788a2950f47fc531d2c31039096612c8ed68fb70954743478d85b63a5a3acd16f0dd5096634e878d0eb2134c12c82f5a29a2a1a12cc36f0bfe134c2e38eb71d4216c417a8a7f01ce1f6c1258df3150a3a1c14a90cf04b11f6e16d90128f1b29943c647599dae1f6c3ac878da29a2a0a3acc7db0f1a1d645558447091a27dc5598097011610546a9841f152617545314aab8eb216c424689f70fb64a223acc7db0f1a111c5448aab150a168420f875914f92aae2238a89091a27dc5438aab0bae4912555c48d13ee2a1c40e856b211a29fa3edc3310fb51e367758d13012e03f43c6848d1ab2022c5448a7f0ac618ec32291cd15091e3624689f706622a1c27d87db083e2aac3c68a929dd73bac689c0971a26356277ac0f31be53bae24689f725361c9c77580e714ea29fa775d29b0e4e400c8ec8a869daf45345364ec581fa1e3275fd09f0ddd3ad633d831b20d93abe9d491d89d5745fc0a843ab891e10942c190a50d4211c41d54ea7891244ea5bec32724ed04ee07e80a516fa04ea2c5c6bb208e134c4fb869d08c244d430e858a92d725d44bb855f12d5116621684588a7f050405943ab87460eac29f92a88cff11c433f9248872711ec1b083f906e60e4a74fc0e700ba1d7c96d8efe9cd702947354e9da06e434a745c2931d8918b6341867f0c5918be3178f631e2e066c775462f8c5e3b5c0cf8ebe8c5f06740d48f0c8c5b18bc943862c9ce7438408b480182022002539d15114e52a561608a948d1f197c739450f8a1e1a3c73cc26b056d2df65be91de9ceb0c5c9ac4e73a5560d3a3a9c64b05861d4a737c2c70202223a736d0e113dd39ae11b808b2101397e00a801f021e3eaa728c3230575353e0808d49858e3406966915099fb1a04248857d0d4d33761899388964f0d8483b47db80de29923bcc47f22811c06080811c8c2b052c0a48473097222a21d6c1911dea063c2888005075915a600d801f024a4a9a2b3d1431d8a1b7227ec0e509f908be242805b045e101c05480cd0e1e1c543cd87c72205150e265934a8a77133c93844fd81ce28f21b1c0fd2329072629d862e838f1b6c2df938e808b112c8b3404380ba454411980a90c2900fe8ba91508067178c883402f8a62185c2e140258b32186c916402383b239b40178e730a56008c1c28d011ca20094737804502f2010c01c8de3022633f2012ce6f033200bc739852b00460e146808e510b5201140198cdd264a3e2c0dd8e791cea33f472f86950a8e3a2c0128d491bc600fc87d40339a0239440178e730a56008c1c28045033216a458c8e69162200fc58f8e79251a) (ReplayFast.packedGroup 6 0x20948d093a5238e0b1c068893b12561adc26e848f0cd21f8472f40d1a3420b1c9d2869101a224ea374c8270fd61ba449d86b71066139c49546e98d220d4423f90eb01ce1cac82491170f861dfc88688290d6e1ba2414c94511b6042c45746e989ae43ac39384cb085a1d9c1da90490ed61cac839909f0ec211fc17f86eb02ba1ba419c85df0cee20a2413c7eb0d220d4441388630d6e0bfc42b847f0996167c87593bd0e4e1cac82483b50ec2427c839876b05c61bac19c86310bbe20a6168852e8fd71fac42b86b106a220cc49588290bba24ea419c48f12ca24ec84788cc8fd71ac4264847f085a135c87580e70e4e1cac824909f0ece445c3e183b10efe443442587eb128a0bfc6c747eb8d6219a42478899118d19a6337868511b60bfc374431d863a19a43f587c3221a21643e888568fd7412487588568cd30bf48d386690fd64e948e3892a8fd71a04270848f1cbe4e943f0c93723f222ca334d0db0e6a420c9bc82fd224a436c39a904921d624aa18ec0f70cd21f843f5883321d6039c2659049063a1f0c1938fd3207a250a419c7eb0fc203dc33488330eca132434080e7063a042c19382b704b60bec89f48338e5e43aa3f5c0f71cde19a23f0c0f70cd21f469b6859e8cd31a04334848f12f6226446682c722421dac84187d126f224da3e8d03d027e422a334c92b23a619a449b86bb207a40b417b88cd058e1712334c92b23a61a0487892eb119a1f040858899205a0c9c3cd8491097249dc47f814d0b9a1004906431da096233a07bc0f711c61f843348923063a247c247868112de213c44c88c9058e44843e8876a863b0c744278669124603dc4718833110e24843f588fb89160b248cd877e910f03dc47182db2026246a18ec48b01ee238c16d831d124220cc982431d826619a449187e109ba0c72334c8870e4e19a2457c68512f5221e3f080f711c6427c443884f0d6e0bfc8e0911d0dd2247c464866f091e2262443c0b501ee483c47146a988fe1aa23f0c91d0fc244323f5d0f511911f863e187d1a09219a6875891a863b134c08d40f781ee248418e891f0cd2232433a82cd230e246a07bc7d1123a137426980f712460a76223811b8d7615a207bc31d123e1f4448e848b0cd2232408082cd09a603dc45782eb0cea007c28d826d001a136418888330716213c0a7869d123603c447d811b0c760a723e8c66911920c7448f87d10fc2248a3e8c66911924dac107884f05ee3fe448d4669863a247c334891d098a1f4449091d1124619c43f547d18cd2247418e891f1fca246a334c0f7115e0c7448f891b0cd2248417591d112460f14552884e8cd320cc18e923f123d192e33885e681ef03dc48d43899bf2473c13982771ddd03de00f851b04de09ac18e826f0cd2247c325800d003e142407b80ed1c5238cc13881811bfd0c7618e88c90712221c42791d112461f44457891b133b132c73a497b89ba123c7d54887863a23243e8851b003e0c84085826b27190e2618e88c912361f4445789210a12146c3358885123a11e4828431d92360e2448e84cb091e0a8c3e888af08fe197413189210e3639fc05a884f110e0c749ac43898fa222bc48d847901d2040416083888fa31f44427896f8b2e246a3e8c91b001a146c00f85090fa22324136896b124203c407381010b3e468c31d872b0d420a7c88b817d1d4e162447d496d84a21c9a4b5c01f0a3609b400682eb0cbe03c414e47d19236132c00680150d0a0c8444c848f0922039c48e88fb00c6017420c87d11a561f0c21490492566468c49049658d0a2266271810b1f55221e8e89147119121f60528d2e9067039c48d48059472434a18ec923063a23223dac7b503ea07bc79247b59b0a07a46bc436389160b541b1478ba3723bfa394c48f0d3d0356143920680af015c06a47198e4e29d2376c071212e414a371cd831ac207a46ba46bf8d6e48d485091148b171f0c82485ba893f17ac71841cf839e1afc0ea432b846a1d6212ac79f217d04f609e832b05ea162c12a849f0dc60b1c1b746e384b2111c1668ab11536447408080e7103e445c753449f8b16095424f844720662ac454d911d020241e224fc49f06dd162e0a7836f058e127e890876b209229d4890876b209243ac53f43558466353a12ad1ed093e107c845814f21460dbc04b858b0dc6092c1aa91bf011640f40a082551b9e02a453e46e3955a2a3c541903d01160504376458b858e448408082c70eda445c4f78a8b0c6e2a6224fd08b029e0dbc163858b1ed2422c8f6814f06de0b1c08087191116221c538824b0912454454c871b0dc64adc211909f153e2a2c26c867b093e426a38cc1012116053c1b786bd858e223a2c5d08b029e088c080836f058e025c2c582f91a91162e8498a6c827b04f417a86bd06de1c6452a91ed0b1629243c58a4900ba122452780e709961ca49948423149646f45938a4c8e53387c3948d1c8f17088c1fb8a4b1d3e293a2c5c36f21464ca48de858a8e330dbc16d91bd012e367235ec13d05ea134c8bf869d04b2422c52a86bd146e0bac957805d1a0a0d3c0e6824d1d66157c00146bd94aa0b5474b46b5882a39aa359c2c7234118de12583050c6e442a2c5c09706ab09546c6432b9d560caa0e3c4d3038e4782195c2f5027a0cac4fb846109a613e412c83852116162c3c586bd12da0d540018a550abe)) (q (ReplayFast.packedGroup 6 0x256193902d02164dba014c0f7001a145c00d801501a2025434080f5023a101c01488f7098647ac3e68717021e078c05880a90ffe210c09780cd044604e4328832700c633aa09cd1eb0f9a1c5c09780cd046e23cc2888015032e04e2097c05d025e124446e41398b0a47ac3e68717001a00540668223214a4ce2097c35906b6015402e934311b9043e07b840723d61f3438b886900b602a499840298052025408e812f021e04e4340800d002a018c07b84070a2e14440ca8197235e10a42fb86fb1f6e0d0c75641958d02146c00f832326460adc860826b254a0a2c90141398d02003400a806301ee006c0ca80b10a2200540c985170036078c28d801f1ca209b40548ce919de339c67682a7042e08bc433410f801a00540978063012a03dc08e84070d02145c00d85110a12118c08786a70272163c30e81e30162064c0ca8d0b0fa634520cac05d00b621aa09cc0950d02043c23186a70a2e14442c285f6825f025434084e109223eac097810f803e005499186fb064a043a097c0950d024294860411d812a1a0401480d101ee003428d801f002a23c408e8325115212e4097826d027212440ca928100c1065624888cf06b20d6c288801507521624437819500b6343469482a91a4104e601480950d02034447880f7023a0c9445484b9025e233c006801b002a018c480805d016202a41868cf0825f006c00a810b0162053208ec68109c20034288801510b2029c07e87750e6e445c09785cd26461bec4678e5f05ee11dc2488197023a018c480813b10de46bc49e412f90b203f405387750e721fbc3cf812f06a6240424883970ca21a9c49e886f0ab210243f1412f90b203f44678e5f061e04ba07ac0950d02138401480d101ee40f453382f70b9a03d447891d1082e233c42c8e5f020204be2488895120103d604a80d101ee03d42038a670b9a3f2c3f287c081eb238407b84070d761a0427091d1082e397c23b81391095025607b80d100521ed40978407090a13b43e0909f223a4a6c18e80f508b2003400f86df106e138c1ee865f05d602544b580f1208a0a843d886a10d0a0c840df82ba87bb003400f801511b22594248893701e2018c1ee80e719f50c7607b812f080e00a43da84c323e60c7436f8836863b04bc26180f700521ed4203831d087e1b7c43b443f825e03dc20380290f6a1164190810b271a096c26191eb0f821d8421f4459825e034424280f7080e00a43da88eb097e388437e87c11086427c88e845911850f7602e8904812b003428b801b0a12476c32f82eb012a480c350868f03c605f43118b7900dd04be01480f70f6a04bc1ee80d100521f843628965119d1f86006801f00360054248892b01e2018c48080e700ba33dc03780910112336a362c02901ee1ed42fec51b003e0a8c13680f70a2e006c28880150152178c2fe80b1032e1b121eec02901ee003400d8015015e2164053913d07ba233c0bf893d072e018c419890082ff029c35b8409105103d600f851b04d603dc01487b5001a14243f088b7125611fc07480f520d6416c467863b0d0a0e2482286a1220a05fa3f0c0f7005204bc20387e123d61f0c82487eb10e611523f5c4070c991f8632688b28f6b251420384c521be1f0c824812b01ce24ea3d8c43506b6144428490450b1a1a821c4c3891bf209d413c8dfa88b3259424888dd08021162377c7c107f5116685588ea87bb19ec07e83170d6e135c93187350e7a209437783dd23a6116449546c59ba6375c1538dc8887b1ed476a8ecb03d6359218ec823223904be26284cb12550496410879f112d00a624780d101ee003400d8029024a10f40978857088e053c73f87e10fd504be07b80d1024a10f41d8800d003e03c426e84d7003610b4263812f029e024c07383ff0116476469f872709de1d9c3558568825f10f4263842d01ee00a41d8848f09ae003400f801b002a27dc097885f0d62128c3988a74825f03dc0688125087a003400f80f1091e27dc22387e1098e10b41d884d70a2e142407384a30f621cc4839875f063a170407384c708fe488c09783cf1c950c7618e91a3120910f648780f700520344092800d003e03c4006801b1096024c0a780e71a620224441412591c223ac07384cb003e0034078801b0762024c1ff808b0ac2476469f8d3111ba1cb427790f70f2e23cc965806e8053034407b8029024a134c09984dd0ad21aac2678056876f131c02b4125876e0ec426e812501fa04cc24784dd0d0210f472f84ab264613cc2e683f725a1049600d801f0266049421a87e10d8a12f402b443d891e137434091fd1cbd0f4649d894b07a2241a1dbc8f709ae0ec497e86b1087a23aa02bc0fd243900a607b8029001a007c00d8015122a03f409a8735259e358a014c4d30d8e04cc26e869101ee135c006801f003600546b180fd085a11fc09a85690e6a1cdc35584cb0ac6039c824856b222e44e43c192230f4a045c1db802900ad20ce02e8cf490531cf441287390f3e175418b934507c9209e34093028fd7135c1d884cf14ea022c049872718261d9a3f0c6b70d622542334c2ff0cd1010e20180428d7b1af400146eb91fe39bc46246e98dd6040416386e88dd723342b088c68dd3003400f801b002a223c6b18a75075f43848a8431d884a0eba068c31d01a203da334c6b70baa1baa068c6e902660bf486d91a70e7a) (ReplayFast.packedGroup 6 0x8846e3411d82160daa081d10d0f9a1dcc1138a4e808b0974187810305824d641c5849b0089046e39391c881ef132c04380eb025103d6230913481970224065409f8cea04043d74099858e18da049c481217e1e6c37740638466441a030c0e71c8900a607b8029013e018408d8099128e024c42e8063127e10149b5894f0baa1adc363882b06a212147e687c10f861e6c84f856b0dce114c33c867707be12641da864d0a5e24ca031c0f70052018404c8947013e046c049885d26d6253c2ea85170a2217cc73f814f091a296c4818359001a00547548eb10722018c68140938236027c01480610132251c07b80f5127e131420291eb23ea1f044a780b523a2024a07ac11b013e00a40308099128e03dc09c894f01df05fc93140998236018404f802901ee0264077894f0d6e498c39c80b50f3e1f0408e893f214603d4489411d890a0fec48940ef82720344489893f097a0dc204cc061005221740308029013e046c9b5894f0d6e03dc26b800d0a2e146c00f85110a12047446a812f0fb603bc45c80e5113a026448983b1099e44cc047872718221d9a097c14f127e101c36f889c823b00a4030809f02364dac2fe894e823700a4030822e821f412490a4093a28e2352030c0f7013e024c03040d189c20342057c6b719c501860978061015e027c07b800d0a2e007c288810f129204e449880f10be6252c07385e31c99043e8598930815f03dc04f80af00c2145c288810f0be624ec33885d523263ae40a78856821f043c04f80af027224da087c0f7015e043c08d87352106228c487411b813e111c42b925901ed043e26884d7127627c448740afa166003400f80f100c2027c08780e701ee006c00a811b088e218405780a71b79046e07b85170a2217cc4a885d51c99043e006801f01e2018404f802901ee145c28881390be6046c08e848d1cfe043c425411d94b6039c7238e4d0abe1754483411b8272132c1d883fd023a046c1e8413989a6137414e411b89a613742468e7f0ad2046c35583b6825f145c030893d013e03dc006801f0a2204e409785f3128a19c42ea80f11256039c34488b705d638e208ec4d70d6e2a4a030c061023a244408e8061013e03dc26b83b1099e022c11f8943025e251449586b7085a220422a423f87fe133c1d892e10b6e224a09cc943216624aa097d36b041e474442c82f7119e0b343bc892a823b027c07b809381261314241840709d21f1488b87c30ad61f0405a86df24b20474455800d003e006c00a936b23a2215c92f883a823b2a74846888a8237046c43140d1a6d6046a049c4c501ee101c08e406180c2003400a80630036024c097809f01ee04e411f814f015e211c02e808b01a108fe006801500c6007c078823f20fa23fa11fc0e7011634c209cc84b11f2053c958412f89ba03dc0998061025e15a425e84d324e208fa097c6ab02721aec097823f922a42cc4874139821e04be1db88ff00ba27b2087c3c5122d03d61db87b311fd027e11f809f021e04e407a812f01ea0aa4030892a85530b6c44790b30202236485188ce825f1f2c3e187cd20921dcc16490eb119903d68b680f500c224ac9d290b3025e2162030c359001a0d6c00a806081eb0d64006835b002a0aa4030c48d01ea109403042a9a312251209cc23f013e043c154813905ba0b6449e42dd891a0b6416e93a52312216c4a5868d11310b7600181010d790b6616d90eb12a6421a09cc23f021e03dc006851700361424498824b05b224ec48784cf011604e497b893705ee0be48bc88cc82731344363808b0b6204e404985c1184d0aa611f916d021d08fe014823f127e01ac499423f813e123401480f7021e24cc23f823f2146251c87580e7274a1c9c395885d213e445c3bf88d511321a34334894e847f00a4117c0f71266253426486b1085a135c87587270ece0ec448941398d62135c1d8878e813f043c01480f7027208bc26b800d00360054049809f047e244c1d884cf05ba022c53a894d0e4e1ac43b3806300ba2fda11fc09f001a006c049823f05ba133c1d884d7011629d4393872d05521e5c49b8361100d0b7626e82dc847f137411f891505bb134c35d856921ea1ba211fc00d003e006c00a86b109a22bf43b590830d9619146b1409f847e027c16e8a750e4e1cb484f879723824274403409f801a006c049837309ae0d641a880151056244c4a783b107f2133c0458a750d6e1c9c3cd876722320f842188433184e30942ef85db00c6027c295805917ed0e961d8833d899e4b8218ec6c702790b768c48916847f16a428b85090b921b1c09e82dd047e244a16ec3b107f2133c962808f0b0108fe8c4833c845f043c01480f7120608bc48382ff23ba08fc43f422f89ae003400d88f901260ec42678a75011649c43938847055208bc48242a98d6230a43b3422fa1ea1baa09cc10f005203dc117890112061f2c3e080b5055204e442342a99202240c262854b120e1f2c3e687730592231434690f502160c9c48286b126e508be07b810f045e100424084ed0f9a1dcc57e426d9e8a3dac0f68fba845f03dc1b9810f080602a457e87690ec21e6c1f084a105f648f444941958f421cf409cc0ab25d104be87a894280c301841d2411d8ce21adc24182dc821f003400d88e10126022c006801f11d603c40738d4481eb0d641ad848d084a161a068c0a919b1))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc7d9807906620c9c0a8417582ea3ef46ed82211e3905d62aa832e82df1a0424788bb02db14cc353415fa34603e489f415b8c8e193c59041578d760cc417782d11f4500c63618333023e3ef4103821100623d1208fc6f31f6501fe7af82fb1f3e3a3c19a85870ed201fc6ea40bb840e084479c90151ba901fe3b0937a80f31aec971403b8ec21da2018c1e300f2376a016c21705c900ae21c939a80430c2c9d9401b84ba3e12000c02d19061efc08f829904de006c000802b006201fc0b687410e86334c05d852d044609bc6668cd702de00841c2803b1989047e00d80310e7502ee66b8cd30a5a180c2c880210b7233141e6853506d2331a03fc00118e100c60fa8001005a320c2ed829918de33cc0db4001996200c40168c83052601fc00087bf01763322000c07f08b600c414984670d4a00b4641801b0532119400085a71456047c29e832d02fa056c2ab411f988a334421d8cbe800301fc1498437005a320c9ad8031053209bc08f8cc9188a333c64a8cd1194218c429281570fb2153c386800118f606f40898c08823f00b43df8c828177334434a8ca080ff062c0fc85a908b600c414984670d4a10dc0168c8326b6006c14c807f023e0f3c05d8cc1197a324c6618c9d0b221514291815f0c621a5444d8564823f1cec22d84670d4a05a453f8a85031a047c66a8ccb1986180c2a287b9072230340de820d0dc5047e34a83ca80ff116c23386a5188601fc6248c3d0d2a2a12018c031031632c414981cb023e07e40ba80c317f905d60ba8c05022632720bac3cf14fe10ec0c681131819047e6228c090226328205dc3cf0c063302018c537005a320c19680310ae205f4003811e806300b410c8c828037006c0cd819f18c6006c0d181a1033e30040e58c9e8037006c63f40218c0616441e785b88037066414c802d190600840ba81ad143e15340da85db056206a40d584351942006c05d8c3680370db4137852d0062180c2c887410e8616e41e7801b19760e84034443588d2302a158c199143e31bc0dbc211185906d60b28437086a0ac20d6c175036a06a40d68c9e836b31a40da8c6282eb06dc0ba802d190606dc19681990966147c6048c0d03f2169c35e8c048a3f12cc0168c83036e0cb401081990366169c6538ca1193a07e436544b38526300c0d98c9a88d308445fd432d82ca10dc21a859d0a7a147a0dbc54d065a06cc0db8c9e879710ec65e432d8a9a0cb460381b518010cb60cc85031e29008614c802d1906059421a8439188e0cb4234854d188606dc5fe80390096008403c83ca88d30cb414c8c47033205d45fe81b71886287c1e5c21118550cb60cc8c3b035a310c50f80bb18550ac62ce91c4853300b4641923b017630e20bbc5510326003c2fd407f988a0f3c620402d80fe08041018cb902ee31fa015c02d005630ea00dc3cb003501fe03f8c98831b329c21d8c9c82ef10dc21c82b082af15140da86950ff101fe170807f02d2096c14c8177040e119c234820502ae0adc375415798b2081461c807f02d2096c14c83430962050419683430282129c22d852f02ad05de12d846708d20ae410082050dcd01fe6388177040e01fc3744175837a3bca03fc16105c2075c04084b3095e10d421c82050d8a1854377807f186e154437e817503191bf66158ef302262fea377c25b08ce11a415b84b10dde31541a1814106591bbe0b881bd1896044c6074615995e30cc0b881bd0c291b1637586c5195e449c61946eb986a449c65b46c59872449c3628c548dd30b8412d846708d20ae4100820518ee1b9e63c8c2f18a21b161a1901a82ef1b14631816303d610dc21a8207040a30f464d8ca518620a4c2a88171194e05dc0de851f18021664365818b19391b8e63b8c7d05263172365c43b14fe044c1e78ca08d7b302435e8bfc8d8b080463a46bd88760f3c53f468f81ce2b6a334c64f0c8e2a6a326ca430c8a28f231bc6290d4d188e01e93608c2b30fc0898c0288bb116c22e45fd83da35dc3928d348be74be488781eb1e7517c697c8f648bdf17bc0fa81f903d63b322f7c5df1ace07a46bd45df83da07dc6ad45db83ea07e463545c184fe4e722c7c5d70eb102b628185050be9006e1e68cbe802b005400d80ac8b0f05041a2815088f711ec8b045819642451c4e8432d86524aec196454b968a0d845b142d985b22bac5678e6b131114be8b884f28a37134c805451781b203c2288c6e30a223b4c0f58ec68a2307d40f78f228a132cc490444ed8be2299a065c2430195126e0b193628903104c8b241198916046222cc4d1266d0e4e263839288a712243d2443f864a1852219c47f244510a6346902281ab0ff406a44178d021ca2017c599005d101623f8a3a80cf00e403343fd850e4d521fdd10100510f7e119822906dd0f76080926487a3135c88c43b785224c4a1d4d03714e90cbe197819700a21fd21b8c50d032d0d4626285ee867b133c19e84a122f629d206dc28b01b61f5a16ec1f703f2351a16ccacf082a2baa154cf791f050a7677681f91ac105fe1a0817e847f05ec0bc85050eb905fe8f7817e827347bc09c422f9a76350c13a8d38804f14b40134139827205fe0a4812303bd04e61a091ef21c636fa097c12f03ee07ec6b68d89044234b2097c12f1e1e3df41108dcc825f07d46b7820d1b6504a60948ec1041a3c0a094cebd1db6) (q (ReplayFast.packedGroup 6 0x1cac3b090730aee232c072816502c609748738e030426382205dc6bb01ee056c1798011064a3984310824d0d0217b4079806100ce111c05d80e505820b4c71b90a5140a282c2008a0682b703dc00883251cc21b042f680292172415403085e900ce111c00d84d102b61f7439590730aee062c5048a95144d056e90185412495018607b8011064a39842f680290d0200c436086c30972056c82a90b903460d2430d81e106960184350806f029a150437685a2817703dc36181e100220c94360806704ce02ec7cf82e11e71056e07b8011064a019c35d88ad061a0bcc0b192a510ca3c6a008c1a30d820044133801b01e6056c0728e2304ba33740d0415b82b6006c268819f06263f6c09b873522c64ddc27e415b8022006c079815a83471aec17941a18fda264a0cfc4b5002a1b0441c898520aa4174350415b8d7612ac333815b033e25f44c28989059a19140738e32833f067c55d92bd15b9067e8598ab5216e451c56c873721ee445c4508ac882b71b0413386bb021a03941b180451642056c2cf410d8cce4e5c0728e291c660b544cc401181ee4c8c2f483230d1a1b04008810d033e064c083419f81ee0c8c35d819e802303dc191868d0d8239e434680f706461b0408393230bd21aec0088193033f0bcc952418d931242cc4c2418b81ca0b4c1c341759de209cc774416d8822130445140f7806205b407b416fa57e006a0b6c0e50d760bbc9c5415784ba03940798e2281ef03dc561806b158103de01880f70d02123c56092550b3d04fe3ee872b222e1e4c34c40f78d76006c018813f01e6039407b413f958a42cc560401586b600a400a85ed07e9046e179834a821f1b0435d888502de19aa05dc6bb05e63e1203cc3230d1a04fa033d3230bda0c8c34684b9021604fc0a693651fcd0186231816d2089006e03c801b00c2039403386bb02ae02ec4ec804516560c8c730810f17d502ee0ba80670036018407280bb1cc20d0c9c540bba646039435d86ab0316122c16a80bb031a03f48e1871b016a1dd404e8a0d026a046a0c6c6bb13361d4c4e940bb8d860d141a18fa101763d7a0c5c0e513c6011459a417580ce4c8c00d80610d7612ac80084f701e6199c23084770df60bdc0ba82d505822cd20bac0e507164e5c71941578036018407280310d7612ac5b589ad02a240045b9810f89160b54983401b80ce018401886bb021e0bbc5be86bb0d82099c580933d0035043e223806100ce3fc419286bb1cc2043a09fc10b056d046e5e88b1b13d2272a033c0790d76019c030813f17ae1aec4a089430de21bcc36084b908fe472408d859f0e5602d431d9117206a098c4ec8b2b0216053435081070a9215fc0b8413f8d7601e40338061021f2fac24582b517ad01fe26783d10e4e44e2033c0f300fe018407286f10de600c436086bb0956019c09f900109ee03dc4b3810e827f12ac35d86c100c21bcc378807f00ce03cc0728031027e23d447b8b8101ed04fe27886f10de61aec223810f027e24dc49a8b80827f111c35d84e108fe47242cf872b0c761e2488b8885082e098c72f88d70ab215f458592610735043e07285cd0d761aac087813f083e055c5e389d31d5e2eba0abc4cb08fe0ad48e48bd117760f44393413f971e1ff45cc410f8912043c4e982b513c5043e07280fd05be3a9a033c0f301ca13cc246848f0cce38bc72182d5058209fc5cc8b351bfa017408380671a5501fe03c86bb09560fdc03f810f027e13cc246840908062e5a07bc66701ed04fe35d840917cd043e03f80790d76043c5f386bb1282250c0188b6b00c22f5c23f87fd17d64724395911704c62cac559841b1725043e1fb806101ca00c435d84ab09e6123c079866708be11dc24680f707ee039435d84b5088e043c1f7809d027e277c20d89b8827f03f43ba87350e6e412488b8127018a045a087cbcf08362e1203fc07900c2039437980310d7617b403f8b5b179a111c4e580b3014a03cc1898dba80ff100c03f40f785de45a471d407f80f20184018807f07fe043a03fc0f707ee1aec255844721ee48a403f8b9923c62e3a087c6bb176903de35d84ab168a43dc5b5407f8d7612ac4ec90f7080626e203ccff100c300c435d84b90d5622f456388c1117e01fc03c898b088e2b9c262810f0216053404e813f0b9a055c5658ab315de018456a840721be1f043e1879b07a241242b583e507c60de41da8adf01ee1014219863f0c92399a030c6bb00622b1c03f80791316043c25c844715ce042c0a6813f02ae2b2c25a87bd07d22bb40798adf083a01820abc6bb08321b7c17a413fa646043e35d8abd061a1aec2238ae7117e230409f8aef19fa2b2c3fb87c3021e2b7a09fc7131f4d04ee189813a823f0c4c35a4079862601e203fc6bb00622b1c17b8325131601e635d854315bd00c635d833105de0bec03f803102b23a62018c6bb02ae00c403c9199131501e60ab86bb00620cc41778327157a01e41638e8e80f301fc19881588063055c03f803121e20b1c080888f15b100c60ab807905f601fc35d833105de2adc018910c80ff1aec19882ef00fe0b6c7d1407f80f2055c35d833105de1b0c355811f15763f441808f9f0de63e8405d807e823f01e435d833105de12ac8008a6309564004247868105f612c42708fb3023e04fc0a08174806342b419c8031067501e617d86bb0662) (ReplayFast.packedGroup 6 0xd452e83ca83af10d436986d9068e075c22885110352117679581ef1b1911462288459991e32447e04451835207d460f8c1d1f81075e36986d50db201dc35b834706860bac21c8955062e10f40eb807d1fba0f94172845d13f2458c826881d0f76280221cc14f13fe1b7c20989fa886f07ec6c64435862a0d1c1a18435012e0d4221ac3eb03f63dc21a8c3511b090fd67b881f11e4901de03b83dd85d603ca03ac0751f910f666b58edf03d63b3a1c5c6d3231d0de61a38ca91de23da465681e907ba3cfc1b6c6d90da63f020cdc27f03523e0a048cfa707ea3f1203bc34700ee0db439d80911de23da4797819b03563c647718d2286db01dc20b86d5068e0db40728cab1c0100ae015837886db34cc8af827d07ba360a06dc01708690246169873a80ef0bac20b86d70da201dc1a380910e760d6c0d481b318e231cc8d88d0681230bac20b86d70da21b5403b834701b609c413e838b06da01d404880090fae38aa1c5c1d703d20e2a06dc2eb082e1b5c36886d500ee0d1c638835b1c023c04639827303da3b9c76780db07b101de7789367195232b43eb8077086b0024048441983f23bb220bd357082e09fc1408e00882f38d41418ef087eb09fc77d43ef8a0a141c82c81e287d707d40fc8ef887cb204c8a34395872a3d821f1c3471dbd0f767d781f71de10f2e0858810878f0f1c77c81e91e8d0f1e0f68ff4876b150494643a9800e01dc22185ee87433fcc0f0409b8136077a1cdc2971c190e567ba82751ead0e460df8a6e871f41149c6426784ce099428a8daa87170e1c13e8e0703e2386a1c3d1491e450de606d84ba86db383c70381f71be90da670b8e3103da382a1adce1f21d209f41408edf051a3e0a1a8cda503ee35921a5c22322be07dc0fa8db483cb0d2c72c81e903ea39dc0f28d548697008c0f282dc86673adc1a38f7e81eb03d44fb432f81fa12141a8432d883a3c1c7e642d98566154416c40ad8bf202b438342ef8bb2441a16fc8150e5e049a16cc19103261a349a642c1820a042c0a5811d0a1e1f9a15fc01123f90ad634080110ded0ac629483ea80430c2c90886770cf2114435684d909a2419440c8021276a1cd4841878308b2164c29481f9078e0faa036c3a91f9d01ae035895d00da255a14cc4c31146104492e428585f2439c01d82be80db130c242810100da257c142906312c50a16242868112b6039c90a859f0e56412431d911720e61f0c351811723ca13a4248838f12b101b608084c30d6220b4417867525de3c2c16687c10f861f1431e86431ff645743b0904921061e4c88b80df01c616ec36691e91ef60c3417282af00da165412ec0470a8e4802035c25d141601ac504425d861e4bec2a18a268433125405a87692435085e073918d13dd06de85d80f6836b1abc6ab86cc823317bc76c8f2703de361a06ed11707ba037408c41ad84660c248c141a3a0921dac57e41a1a5ea0cd20c6c27104ea3c120b7c341041d055e07985170535046e1a1820e821f2c64588410d821a043c7ad82711db9043e13f82751da104367b38ed304f23d5207bc4910d0246da03ccff70ebd019e2448789222e21e41ca40618046355473b81ef1cb100c629e8724803740ac4d8401181ee004400d8323273d006e00880f7003622b41868031116a44343e19049242a22c2018c4471072150c458401b80224c5c0b0850b02ce1b0435d866b07110046008816f00c10046030801b19ba03dc01880f300c21aec0728011088e043c9cb89788023018407280f700620c8c008801b09a212e403387ed139a24ac03c810b04b6053489c809d0e561cb43a887150236477c5ea8ab31711019e3f68bd2806303cc030803101ee006c0c686c104ce03cc07b801b0d76111c08681a100ce055a0c6c18d139a19744ca418d81ca1b0413386ab064a063412e87ed163906367128e15061a2c742bb82030f461d841734067895640041a180668237191c16a828480c303dc030811b088e00c4079818d15b2039c11b8e1e831b018408d801b09a244343e19049210648540c6411b81ee111c008801b09a22b8c88687c320921a3c09540618062004407b80610236068c4c3411b823601820d1c2371d0e0d0c7b5411b8036004417b811b09a2150c09b8735210606369968a3c823713443478fda80c300c408d818d0346004435d8a8100c1068e0d180f6831b046c018831301ee06340d1c10f02c906360c6801a8237046c0cfc30d062625f208dc0310022046c0a980671f4e0b64540922e823703dc35d811a82cb054c1a640318d760bcc018410785c24552018c0f700620bdc1a2822326e203da05dc4d125ce46a2033c48f09c21a045c0810f1cbd01865f88066806300c4008825280631b0c0f086c10062099c030403181761b0c0f0801100621b0435d868d020e06ec2e380970b4601ba05dc6c303c21b0405d868d020e07046e1929d1bd633fa05dc6c303c21b041338dc280cf167c56d40619f663d747c9401182ca02ec07b801100ce0184223801b01ca1f7439590730aee067c54a8b20833f3c4c594830d02bd059605d80f70022019c223801b0d5646143fe848b0d2e2c7205dc0f70022019c0308325003603cc05d8abb061a2b740738e40817742cc05d8ab482b71b0436190b920d102ee16685ce80c303dc008801b0d821aac033826700c202ec98b87dd0e4e))) (q (q (ReplayFast.packedGroup 6 0x4dac13283ad00e6070c18a86a100461b54751403585d6010401a806502720d34190811b07d6069408481ce80cb00d417580f303b20104032407381e62b840738de71bc60b846f64035808200d409c804b069a0c841b881e0806b010427182eb069a06a40ec8c8300e641140a186d70da21b549538e6909c60ea42f7803513d614640f2407380820bac0d48145006a297403941458082142208cc5ef0231046e0ef91ef00f60512089c6712759041e07988a4808305a408383110236041c17580f3066201bc0b48041068e0d0c0898e2d0716039c35b83e505ca26143b2814f0e5e05ac56c411382360bac0798169054601042e58343059a06040ce811301ce2b740d48d09054e347a0d4c0390396110c350419d9c4a0a9c702418185d60d0c0798181022639020c0c2eb00820fbc1a18d288237041c8358168820f046c0b482a305d60cc4037810701ca03cc02085cb06863382083cae1020e06a42a1898c82d345fc15982eb0082046c1a8816901ca2c943fe91c9166e1cac839905d0d4229bc2c48b0d0ebe2c520b4c2eb00820e441fe8181068606741a3811b01ca05a426986d906d20b545f68bbd0826265a0b4c11b05d601041c8828d07fa03940c0825b068606740b481d91c160b545f191c90e4e1cb43b0874905ce1aac36d85a9011207fa1c8c041068e0bac1ca83dd07221b541da80e507350e461a380e5072207ac70a8e1d04ea385a1f7c039037a05e21cac2eb00820fac1ca83b501e610d21cac2eb00820fac1a383ef052e00c41fa83e3072a09d4799843983f23c821f7c347086a1b5407283ee886b10d47058f3d04f63cb221ac4351c2209cc79a4435850209d4704435186a20aca1fac3eb1ae60f8c13a839487df383c70381f91a690e567948d7d03f23d3a1c8c041068e0bac1ca81ed07de38c47138d4104ea0ed41c843ef8daa4184117439b873607ac0f98e1a873734dc0f68d40872338746a181ed20c239221c5cf6103da07ac6cb4351862a01041a3834305d60fac1f7839b06a20e2c1c88fa7086a09cc1da8d9087df0fac1a38343051a0ff421a843907de0fd221cc4391f4d10d61f58fa7086a10e67a482811c1910d61f7839087fb1c94283929c87eb07ac0f98e1900623dc21f7c3ef03d63d841408f7487df3e9c1408f751b4e07b48308fbe87373e9c798827504e60e6c7a443eb83c2077c2828d1283030fbc1fe818087c717cc2f843959c2e385469b8275076a38721c5c29700620e540f6838a8723386469e81ed20c238fa1c5cf951f4a09d47df435183d607cc1ca86d51ee10ace8bf835104520aca1a8c11b05d60c541fa42b3868e0d0c7bb419d833a0e44159828d00ed067634286a10d4e0a34231938c81030c5c2a140778d0a411415d4041866201bc03b804106a206740fa808086a30d1c1a182eb1f1e36a2040c041068e0d0c21e8c2106a2308c1b6404180ee020402080911f1e3d440fb8ece812307a40f68f008083020403b809104061efc36a86d902360bac6418c851ea60e2c70980411e9a10ec18a8ae0810301dc1a580810f7e07a40fa8d7e80ef01dc1758343068e0fac6d4407780ee0d1c21a81d5068e0f8c1f58c8f1922114421c4435868e0f8c1f5811b086a3cac10d8f8088b30c5457844518e9a46b221cc45d1dbd10d62cc861720390fae1f186d30db20d1c22c43e3868e3dfc1a383eb086e0f8a08cc119086a07ec76144359aba07c46b843eb9f1e0faa1fac313035226321f5c3471dbe3cac0f8833286b70fd476a41d7a2a60faa083cabf03521a6a048c3470686075c0488f3f086a3e9a048c439020e0d1c0488f83051e0d6a048c439020e075c1a1845104fa02441018e13051e3d4a048ce41051e0242228c1d706863b3c1018efa8873075c1a383430c76024421c827f22b510e61a383430c7602440eb8f3f086b080c7b443eb9d8e07b4776410783ae0d1c1a190e9020e3e5c1018f36820f041c77d810704e23e9a0ebc2eb03be078400b851504d610840ba41ab8356075c60d43d983ee17ac93c849e82eb4d9c0ba8e00879707dc6c982711b31075e0eb81f7192e09c465141d7991209c464341ab9f0e06ac63681f918c106ae13881fb192d05ae26292f081030d1c1ec834b18e231cc1b6407782360bac040816b00ee291411d8a02833718ec826416b81020d1c08d82eb0356066c0b5808903ae036c80783790fae28bc0768df71c2e09fc70e437986f20f2c70b82771ea90f2e13e82711c290de67698a571bed05ae1a3816b03371cec76f90e91ed20d6c147819a82d705ac1698ed283af35746c1827104fe09f46c08d8b051e34da0d5c08105d6046c52281a9131a0d1c0d584d31406016c5228089012e2b4466f89ed00d2494456b41ab85d6020408d8ae9221a1f0c824921515c106a60a78ae90dbe104c568419d8686319c63283471aca10f41b683ea81030d0c04083151df50206198806f00ee1adc1a3834305d610d436c86d503ae067421c8955062e02040f48c8b1eea32341c58e1913fa01047b6408185d6020417287650e5e04b426589fc833b10d40eb90270da61b640ce81a903d206ac6408c83236234420cec43503ae01dc1bc8347033a06bc64886d30daa1b641a3834305d611441e58c8b2362346a1e5c311062e0f2a228c6d905d6188c1c543cb80820aa47888d1d1166261455a88b10096) (ReplayFast.packedGroup 6 0x2d2c26890870ed6420c0fb84ef0d621b342d7890d12120fdc0338b7b24a22e743b78715209215640678bad0ab6134412586b1025616ec85e86cd01c6037c041863d0b56016490080a30199033e0218baf028e2d2c0d68bb109a207dc278868121921a7a033d0870ede1c543b69117049601740f29151022a033c033855d01f603fc071836683ef04945d581471696092c0fb84f3091e12345d68b7b05b6157c20d81e483ef051c5a580a5137a010c5d781ad176212ac8168b0f058e3ea40a38b4b014a26f40218baf035a2ec4255902d161e0b1c0ff8101024a2eac843876d222e45445bd84a908122e747f4814103ed07fe0928bab09f63ab4246841b16f5051e0928bab014a26f4223814f1762051c2d084fb09f22eb424684ad16f642d42af8693161d051e1fb81251756010c5d780a5137a111c5d885d70f4e20843f7861114fd04d60a384730c6e0d32092c0a5137a04940218baf029e2d2c0d68bb107da2e7410c8b7b080604d411980a91b9e377c3108b7d03fd086609a80a5137a04940218baf029e2d2c0d68bb107da2e7487b84ab205a07fe5a58b0f058e02a46ec4135814a26f40928043175e053c5a581ad1762050409a8b7b21ee12ac8168b0f058e07de1808fa6826b049405289bd0282010c5d7814f169606b45d883ed070a017422682fb1a5104965328b7b00ba34143648d59011229fa052c043175e134405292250e6a026682482188087243c4858099137a07dc5a581251756428c5bd8043175a47b41678423159a2e740728452808702644de8043078a2ec2092c099137a010c5d8812516f6017427f4125813226f407e80431762134c2469251249e2e741fb877d026902660218bb109a604945d6848f1cfe2d2c0ff8b0f060a0a9c5d5809904962e746a7925116f50a9e0218bb1024a2eb42478e7f169607fc587867b02020b1c8f684d92146108c5bd8b9d091245441b9871b0e3a1ebc824849704334bc453f412580862ec415382191756428c5bd8125169607fc587830506a9049615382191756428c5bd8043176219c4269814f0cda1ccc1fb8b9d06e648cc2f18124854f0b6c16682d516962c3c566814f0fb508660218bb10ce20e645bd848d1cfe48ac5a54043921e242c02184470cae47444de8bad161e415c3ad863b159a0bac86c40438d76134c5a58219137a40b40218b0f17560b1c08091210eda1dbc88b871522a22dec2469251249e2e741fb80a9019629fa021c6bb205a2c3c080936b16960b1c1f690a3173a010c5bd421983ee2ea410c91f5176108660fb8ba904322eac1838235103508660fb8ba9121e242c7f18485175a436c05a87c125d62ebc0db8b7b03ee2ea47f18bad01fa299c9ae85cd173a02ac200931f266507de48781f71756462c5d6890b04322ec495b8baf091e134417d935914d22b3210cc1f7121224341858219175e091609b8fdf004108668c58bad091e04cc198912283ef07dc10c8bb083ef0acc0ff81f7175d086610c8b0f054e09145d742b3a50a2c3a153c6c722f21aec17b92bb0b9a436c39a873922c61e7c1538bab07da428c5ce8b7b01560dcc1f384a1247a04f2153d0db016a1da411a9173175a1c8c56682d1066d091618380fd27122b3412290d517550916487890b23162eb4104c48f14d107fe8c48bad0e462b3407980e505a238d20fbc235103106b6356908f161e0c2411981ad0eb20cec5d685cd0bae178c3b48bab173a427c5548705242228945bd845705ae34020f2c05d16120cfa0ebcbb117ca3fbc54f41cf89a242f440a872f14e902be05783b1150d06a6334864c834b0b1c876419da63a455a0cbc197031a07dc2e0419784e209d46b4418183023e34774827f1f3906366af8ed103f23b920c0c18d1de209e47d840bd800a02f20bfc17f1e3e080c784417f840208247a54169840a3d120b1c4c708f505267368454828b0c4c18a89da8287135c1d8824482730a0472d412f9e5607dc7a841299d9e024476f404581ca0112082c1d70209048e8e891ef03c21efc8718f8f03be0fac286800f032e04bc094411d9eaa3b840fb8f888213008c7494105870e3b4a06bc3c706b501ce206836107a900d6011803d006a3a0201ec0231ced00d60f48e588057010417581d9005605bc01e80351cf61b64039403d85d60104015816f03b2299c87180f31cd2008c6f1822b044a39dc073868f0daa480c4fe403583b200ac17580410d7639ec3df83a10db500ae0ec802b00820bac01a803d068239c43df83eb1f1e3a8c72b81fb1aa100f602082eb007a1efc039c3eb1f1e019603282dd1cb207d46aa40659ca64c3c6a5403d83b2010473d403586260c544c6402b808200d41a081d9005639fc231811b21c900ae175936b005600d4190803d15e22b948548aba807b0bac9b5803506423a449d6936b00820bac8198abe806b01041a682eb008200ac082936b007a05240a581230216077c01a8ea4807b00ac8f782eb008204149b580231d4a00d403990b502160dac06b83b7007a407c032806080e747bc020810526d60bac01a810b05820dac80f81c124f6019636a8b3308b100d61328e89062a4a3c578402b80820bac01a817f068204149b5802b023a09941c68072805700d41a084e300820bac03290b5094a042c16084b709724e340e1802b0d4101960b1804105d600d40bf8341020a)) (q (ReplayFast.packedGroup 6 0x6b617f824b0b1d04ee00d804301ba133c04581a3025903765af91bb16c5034617e80c181fa435205dc41108162e2a059c2291ae1029604785b503b208ac0fe87450e961d843cc9217035901fe1ce872080af107c27d401b803602940a7914d0085006e05d80430036022c05290a300ae01fc4d880b3138d01fe02b801b0086022c05290a300fe030494d87188183010c5e48b910167108c207805d1b5e1b24695407f87da02cc04b887c80af006c021808b014a428c1ed83b107fe00a429d88531362075c020805700fe04ec4e8407f93aa1adc338924680af00a495b80dc8037029402b801b091e422c020807f01820344429885702770b3c07988311309034635b8043099e464c94d92630cde1c9c39e91f72272209484a8ada80ff134c068807f10a6195a060c0a52116010449d8939059e03cc4188ae080ff03f424784d30086083c068868105ee195c8fb880501ca22c200dc0a509a6006c060925100fe273c18a833e80ff0f1409d8bda8037006c02189d5023e2f7a00dc0a509a6010c10782f700fe494400d81d717161ad44d8401b841e0bdc8e8804106aa1ad400d407f938e1ad45e140578086133c1ed83ff00520acc16e81cf0d6e015c42989cf059e175403f898485bb00a432b8a670a2614642fb42b380860ffc1d883db0116133c15981cf01ba02cc020816f012e4dd2159c3ff0762135c35b8057139e2a4c4e841cf93aa3b145ef40dd89a6133c8e886e121b216a431d83d70f221e5405a87930b023f5406e40c1978a0f144e340bb814a02ec0a781cf14ca03040eb8b8e818302ec0e780c1014a053c53286ad0086075c97f8a708183029406080ba83af010c045805d1ab21b2468241cf814a02ec0a78043039e075c0a79001095a42d402180c104a3022c2dd91bb0e4e094400141cf814a02ec0a78043039e075e5ee808b0b8e025c96c813c839f029405d80c1008646ec53a8bdb0c961c9a060c44703ad02ee05280430182123c0e782b3017624dc49a89d3164603f41878805250a03945f28a6915bd02ee021808b01761b942dd8727213e4a6c16e40bb8086022c05d85bb0c761c9c05a8147117602920fbc6811012166a0e7c0a50182010c0e7839715520e74034808b012e33920e7c1f7039e2f744e986b70eed073e05281cf018107de05280c1091e07dc49b893517ca4a4c15f41f7814a073e442863b039e010a060c04301820d4404586e503ee16ea089c3310d624bfc03740c18182434402140c18086029415980c117ca274c1f6853b178d0306021808b012e35641a3804301160294198809700de36342db8113067a1cd41ff80c1244a27541f689c686a3274c1e28be08567010c1598bdd023e274a159c08b23764e9c4e741a587e2109a0cfc2431b0d051e4ea91471649044e82492c481bb264c92c8b16814b044c06e8043221a3fc43e19049258a051c0cf8a3d26d644343e19049258a0e1c19080a4833f0d44021910d0f86412496282f4828f0d44021910d0f8641249628ff105ea051c0d2898523a2067c8e34147a21a1f0c82492c50f8e1fbc3e080b5090a197c8ed82eb0d4216a42ac83a1028e299c2e6871f0566104430643a1814a0bdc8e3897086a312141d641138742010c26783c7139a4dac5ec8113139a03740518321008202941a843c787aa2c748a3873520920f1a1ead1d117b24a6c39383c7a58a2a5a1d0c3a117ad0ee68dd8042876f1c04956880081bb010c86680dc870f293c8548a9e81bb0edc5eb80dd01e62b641c380e5008238f2089cb1d223a207482492f1152d03765ea811305d64dac10791d1139a0bdc06e8b1c876f0e843c383ad8902010a1d4ca750bce1c9a1d0c6b100864bfc54b439989a24da49bb43958e4e1d845294391814e0dcc2019272871b02246ac41f783ee1c9a1c5c3210691044e0898bd886ab111c4e78bdb1f460b341aa8002870f03cc4538ad882b7056c343401b9326006c4e843459ed60d147d943718ec206b21b5d0e306d316945304367902a1cbc978411397aa044c54b435b8d6e4eac3d3435586460ee209dc13b17190d46079883115b103768a380dd0e6d0cfe4e889b10677106c9484337862a3eca180c0f310610b766ee899281f703ec3ea42c18242486a01dca9b00762f820fbd09f016a40d40fb403d83b200f20d2c1a523ea2612159c003228e273a0a3c147132647d459242a7a21a1f343b987c1213e0a9c90d87a716c90a9e5ef84e716bd086635b86b117c907fe88684c503ca07fc2e2912d05b62f8a0ffcb650d7e2d820fbc9d5251627420f2c2fb062a2d9201dd3770076089a0d6c30d2479040e0818af8834b3fc45704147898a13ac3e080b5213e451c6ee412583e23dfa090d2530ee1045659287b7164503fe8948be481f712e481640a585d6197c82280a4819f0c140d240999326098c4c2404380862ea42628098814b1a148fc92b30cbe476c3508349057612449418d4c8147042c190868505764e3485a812102961f6c1a687d70ba5026688680990f8501662b682b4808701640a38b4b00861e345d6404380b2010c5d78147169602944de848f09ee06b45d891b3161e019e1638e9680b3051c5a580a5137a010c5d7890f121606b45d8805905b60b1c5d6937f161d01660fb84ef028e2d2c0928bab07ee2424486806716f649445ce861300862ebc0928bab028e) (ReplayFast.packedGroup 6 0x17fc09b87350e7a420c412802117b243240a54063834e00fc03180430c0a01fc4e94063834e00fc4e68bd305fa03f48028241152d013e1988103009e018c02184c509aa0cc434092dd0d56027c24a8735016a1cf482487c1025a4d448f584450782128a04fd0f113a501fe14c89ce80c7018c08a899280c7028406789d4809f27343598b1c807f069c01f80af23da0fdc269804f21ea1c8c03190f71552010c1ce84cf011604b4069872c80c708cc03182c101e61a14247818b01ca0b4432886a71c2e2e440e6805d19f1018e56d837f15c1013e8f6804f084601fc021802914ce4adc2e680631231013e027903d05ee2abc04f823301ca0b4419a876b03474124093808b0085027e55a8233013d01fe021808b099e134c87b81a300fe0bfc35b812d0e4e1cac3b09117035a2ad458380e5053d06b687382c702024544564407f8086022c26990f7106a01fa0d1cb2517220b1c08083af0259062e5708a2f031606862678042809f0684888800305fe013c84441a197be2c9412582f9013d01fe04b807e815f069c01f81a304660bec0578043099e022c0d082c705ae2c8c5548a2c815f0bec1198bdd013e2c8c0578be5043206b204fc2c7013d068e0d380430116068c2dd41d789120eda069c7151555016602d805d14462aa4586403f834e00fc02c82ff0d6e2bf43b4876101a500fe0d3803f03ae010c8668bd883af0cc481e832702060cc40ac8066807f069c01f804317b22f9404584130b164d1a01fc1a7007e01668668042807f069c198803f020601645eb8bd323760aca01fc1a705f20b1c08081d7092200fc5c441d7834e2f5c35881a7124a24a4493892b03ae0a145e98a6915b10b0607282d106124694848833908ae112c8cf42bd8822430a049d35d14ce17344588ad3036e024c5644215842a3d12159c1a70085075e0d381d681f348f407c92c4855f0fe431742ab89ae4932071c0b501c5071e24a9041038d0a9e047925685470c1497b429f80ba0b444f3407980f2049a130c0e71c79097e0cd859e84570ae4113c4750aaa4e02101c08905be4caa0ffd06b15cd07f62eb83090d5a0caa0edc64f17d5074e87182870231071e11c82c4834f068c87541898386061e34683272195060e005814a82cf0d7400a414b8d4215bc2bc905521fe18e202cc68102160c9c15e8b7d00b217b4014413ba10a4baa005c167001600740b080f1053d038e3b48754819b01ac4b040af891e02a6340810b064e259415e8b8080770d94898402d805a00ec05489d121b602d43b48227153502b605a879b21b6271c85f89b0807700b4023801b01520bec01d878717aa07fc05690f51572040a056cbd517c243c497586b10206042c193868d225500ee01d90a3171a08cc02e813a80770bec01d40a9805a08cc16d82fb013f0cd4027c76b209229d4021402d808e006c5b0802d0036269481a80b50f82027c5b2804f01522d747e5804281531aec00d89a507da428c0e38b57167a1a341c8404f8036027c5b289a5206a02d43e0873722361cd48b190490626136c47488e516c613441b192ef0d6216ec8d1913f05ca2d7407180df03ba076c1f68b570156013c15180430e721e7c39a90830e7a0ec4251844f08620f841f38261079a17843a780ad0d9d013e4d280fd11d2239447588e706522be40ad867504be1484027409f80360f144d2402d803600b4057404f859a0c34157818703124802016c14b00362d84023802d07da2d5c87a90a315f22cf4054809e805b006c0a5804707da2d5c2718b6116c6134435880a9005a2be408583270d1a2df481685cd0bca12ac25884b921ee1f540a68b3d009e4054226805d08060d4c23a87a109e21c5c68a8d2704060332016c3ed16ae040433a82cd061a010c1ff8a750e4e45743b083d1005a0aba04fc4d70916228420183730e361e6c24e809e8297006c5b0848b029607fc5ae414b80362d84023801b0296006c8518b3d00ba0dbc11480d10085052e5b2867116c61d8c1b7413b8086103c77f91b914e90346962840f0f1502b63218382810b10441604047815a03445ed804723122f7a023c22b015a03445ed813b02961aec81680030cea040435d82db125e24b426986c705f223ec16480e501c6037c3b4876b0eda45743a38793222e0abc1558fd523d240c40c1804704be18ec2ac8525034e015436d8655145216a43f981d3027a1bfc11181db010a07f2115c0ad01a22f6c8c589ce83cf054434e41e5a17e010a068c0d1015a006c163823510050346056813b03ca2c8406889d121ea4e0c5f141e5815a0b6c9728042829702b43c3814b17b6291c5e9414b815a010c0a590cd17a9052e16d92e4815b052c00d80ad15f22d7c5b0813b0036010c8158b3d0036134c9288b57046e0bba0a5c01b015f2d74021910d0f864124962836e815b006c5b0813b0296006c5af822b16ca010c2678415015e2d5c3d381e5046e208419d81e70e2a2cf42ac80ad07e502be35b84d9015d08ae00d86c70d7645e481682f7134a04dc39a904900864b1409e414b80362d74153801b16ba010c5af822b02160c9c0ac82370116052c04e832c8457006c5ae910d0f8202d481a89a483af040416384d10d620be489082850ed21dac8ae8761210644fc17291a90d9a097c2ca85af0ca61fcc280867d03120aba081c1031639073e5b183b916bd)))) (q (q (q (ReplayFast.packedGroup 6 0x3daa09fc8d31e3a082c7a28223041a48ec7de821f027d08366ed822121c63ef2105cf1d0446084c09f416982d23daa071c20b041a038c6ed424ba00e091e0618da2818f031c7db42458c5614fa120c01516cd08e6028858c846b14dc3f4418f8fce487c281817c800b06440c78503000a05f2119c5a50de908c62d286f883a307442a8924a82e700e47ec40278a5a05cc013422d83723e8a0e6d01f039908668f78dda83ff07fc7a24205824205c40d6c1ad1ed507fe1008f1c83fb140c0c941e5835a3d1202dc05b03c9015e246805683cb017451041dd8b0e376a0e6c21d1bb5071e2669336836f3e8c77b9391035e149c69241ad840e3ef20d3cbbb078a270a0d1c5b30b6e2ee20a3c015099e13445a9411782021c0408b8ea7143a015483a8b4681cb02b40a380e5015a005407993191c79039618080ad815a0394179802b05d9039607282ed05e6010477a41a183ea10620aac02b05e504fe1a28ea0819709c46c040a7814e032c387871110f6412424c92f081ff010484540ad815a03fc09f8a3f02aa06845214155827a444c51b801502aa0dba0d0c13f147e345c09e413f802a04fc1b740ff802a0dbc5538a4501fe04f20cac3170a86006a0c5d039244905ae859801a82ab22140a5c63b0b3e006a09fc99d0035041e3d68b44815f14ec5ac40ad815e0c7451f80af063a25cc05780c1063a2a9c0568321066e01040518aa305aa041a056c0af063a02b2090c2051bb5040e02e805b1421034e02d8a1c815f030406980af147d033e073801a815f030406980cf020627645f780af0d0a0c8408582b704b6039435b8121062a0b8c8b1881d0f4e2f9c720828f240504860578a3105a6041e1908888820703fc06040e3a4763ef2067c0c101a6038c5f580cf17dd038e09f810317d9034e07180d3020e262c09089872376260a090c983075604820a3c01b01e60982090c981022b158400d410781c6034c07f89e501ca123c08a89df020e270c0458415024e1c9c09089cb083e0df47f590dd1b5d04863cd84150baa2a32083c0e5020d045607283ab020f270c4dc87ad0035040e35686a9003503fe3f6801a81c7034c071898913162634268831f0035033e067801a81c7039406980f30cce00fc72740d3829e041c00d40cf8ce21a22060c01506dd02b60568aa68177134483740af83fe2caa056ca5120d628fa050c7c3209205aa04fc6b903ba0b9204cc4cb0341024e331824f0db500560d38015005900fe01f9398810b07e42ef404f8996013a03fc4cb08650056348801480cf0e1495740638d0619fa027c47f1a3100fe348939480434e1c31383fa802b069c01f802100c6123c198868b002a013c3428a7707561a8c31d80670616024a033c9d312b61f3c16b919713e5013e00a83310d1601fc027863b20ca2c8c0368042809f0214591867b058e0c649018a2c802b123c04c80a114ee0054517830721b608b416b916a802b123c19891e10956027c0508685013212a4027801514c21bdc17b80ad0b9a0fb402183ab00cd02b62f485e507da123c53b80430cc2196486383ab14d6398c0b0891910da23f430e861f055d028602180a1028e1cd482492c5153d0286198848f104e478204fc48f209a480c45d8147164a038c51740998662123c8f084ab0086215c42989d50d020fb453086f7138e17342f285e905ee0ec48e690c7130a0b4407281a30ed6026419a8a77045a256a04cc993130a0b443b5871d0f3a1d5c19a80990f92112410583e6812741945168b8f01fa04dc16b8870810b4e4c359920305ae282203fc993270a274a033c13726b21ce4564825515a5018e01f80210e16069c01f802100ce018c183807f01fe2f7203fc0c1125e24b41228bde80c7019c183936d00c603045ee4063860e018a033c9cf13a6019c0fe89d480cf134417d823526da4882031c37b026d013e25e91e080430084031803f034e021403f80670126013c53c8ae08127010c262903d26ba0bdc014935901250216033809e80ff019c56c89cd00fe2f6418581a126b101fe9ae807f032a2f0203fc9271256299c9ae81b70b9a2f040f28b8880cf0cc441a823100ce47e40218477099e4b143939049016a1f0c27590db1399019e19888350462019c021934900fe4b1439380b5092a040a03fc043011e13144c9895b04720a8c4ea4067939a2c745138303038d018e010803f034e021403f8067098a4bb4031408580fe010c2628085139d027e1988155013d019e057807f00ce181405689cf13aa256c17f80a0815f01fc03380ad098a010c32f9019017647ac3e687730f8202d486d89cf13aa0bfc9888970815b196c262865f0662299c8e685cd0d4211dc2488043001602ec27487c10f86412496280ad015e15fc11840ad815a010a057c4c509da215c97689308143443412382d7223d019e03f806701424cfc8e340a1808613144c989cf057a2752033c33102aa40f417b807f098a010c03391c71326273c4ad841102424752033c043207a0bdc32f88d101760cbc033899280ff01fc5e989cd22522f6203fd03d05ee2f4c06089cc804300fc010807e813f03cc453898480ff0cc40aa92e280c72b6c027c0fd0ba1008601f81a700c60084027807f0c0a274a03fc60510ae21444298855221a17743e189d5210625a40a54021809e27345eb82fd09a2249449489271256) (ReplayFast.packedGroup 6 0x6c5de8a85010202244e0814f1ab104866f98e9b1d7500fe00780e10036026409080f3007e010404b813d005602240768d30807f006c04c8bbb15de039c23f808b024e1eb43958b99222e41cc131840523ca2cd41af8163007e053c19084a50d39058e07387ad173214ec0d8904317a10486216800f05d62fd45dd8121027a4b140a786b70ac21c9c5cc82ab00ae2f42088ca65084626ec29d8b8681c3003c07081110d8e0bac0798097027a006c046802b05aa03a469d411181c2022c016800f21661394072813d012e039c6a28d59052a0a441a38db91ad636746c6869503d20d2c6d88d7f0a624a8a070c00f09ca06b402180e121662efa070c04301c204cc33881a70c8a0442070c0990086003c07080eba166270a070c14f063e025c1c6813c80e7157c243808b099e0d843d691cb02c601cc1e980eb01c20dd41bb86490c7e16b41d9400f802a003c5ba86b716a229d4393872b0e5a1cc4839871503262d0c2b0802c83271364016808b099e10b403f84a305560d7c1df8b591fd610ac96b400f802a0dbc007819316aa4b1439687ef005a0dbc5aa808d012e158443a8b47091a428c6ce924f16e21a541fb82e8832719c400a93ad06dd003e00a8193001e2dda0c9c1930ce20ea20c9c01503262d4a0e3c05d25a9071600a8b72838300544d641bf846e4dc20dec14b209906ee55782ec8373139405641b78202030a0d8c0fd02d106b617580ac83332df404a849b030d064e859802c831f04040be402593a626e44e189cb08fa0234012400f8d621a44016800f102a1eac846417d88fe039c739812682ef039c5b2417395ea0b2c509416988fe43ac0738e728283005446f413f802a269209bc015133d048604089e2822f0c3c58a40bf901a205405a872f026e04ac07380bf16c9038e285851d0cca002a063c703234503160a3847f01ce167c095863b0e4e1cac84f911720e601fc1af80c5223a2c041288af4818b045c58140c388fe039c73991a2817f0c5c4d240b9816226b205bc96d25e102c607e888e80e319d48d5405385120ada026c5b1038d00962638b26801f132495c40059a4a003c02680b1004a189c1268fb700e21cec05b8cf3000a3d1477b81ef00a502de05f8dda80e302c400780250c4a3ee41168d24804b02c412980b104460134692800f016e33cc7a280251f7a06c47504025801e16646d091270172031c7db91d10d1a031401285c30dee368c00880711f9248e205bcddb1a4a025c0ee40b19ed634940618053812e368a026c04d00a6003c679820b1e89014e0268f1d1ed6003c1008cf31e89013678e8ddb001e1efc10a400583761f9c286853d0b9206ec00287e70aa614f40be80b7000e169c80f804d00a6094c313818f01620e9c0858381092612bc11340c78b3215442fa8323224d02e62cc902480a740fc339856680a300545b7404b8b7a44d2013c5391d05003e071800f004e343c7b5804b037a3494125802701c6003c6878f6b1f7a01441a783490422084c6ed4051804e038c0078d0f07be3daa025c0e3001e05dc0718027001e3ef40258ddb0fce143480a404b9a1e08447b54027801e438c013800f1ed63ef41088218804f3bdc013800f0096401c6d180e30382349491d80b91bb5012e07181c31f723eec7de85910c0201440c9402781c6003c0bb8ef71f763ef42c8804b00a63ee43008097004d014604b805080a7038c7dd813f0e7601460fd8da2804f368c0458d9e801f3eec6598cb101c6003c2ff802700a23dac3048fb9037e07f2028c027001e17fc7a28fbb01c606ec02881731f7901460dd85ff196632c430081fd1f71009e00785ff1e8a00547dd80e31dee07c40138f6b0c161824301836f1f6e3ee47de834902d2376c80483232745009e00785ff1f76038c01381c303823ee469286010c0e3ef47db80971b4602e46ed83e90935009e7a28fbb1dee07c4013873a80973bdc02980e2804f009c0db8fbc804f3d147dd800f01c618040e68fb8801f038c028800f004e06ec0de8f6b1a4a0d3c1a481691bb605041234027801e01447dd8f450b2a038c77b81f103263dac0638aa1098a081c7de802703aa012c1a4920507160c8c4ba91f31559009e7a281991f7607c42ca81c5069e0d246928169004e376c04581411b45031e0718fbb1e8a1654028800f1dee07c40c98f6b035a031c1a78349048a0482063c1c50c3a031c69241938332070469290d1004d003e0078f4501c608147b541738aa2064c0dc817283bb02e46d141b983e602f46d1400f81c63eec7a2800f03b905ce39d8cb319623e8c0fe8fb9037205cc69241fd8a6e07961068f42801f16542d3903f03fe003c7da8fb91a4a368c9a9852b03e60f3c3bd41dd9e8a3bdc7dd81f101c6014c39d41b184360d12029cfa3035e06c40294051802a038c028821f037609b41b740519e8a038c0288f6b03ba05c409041dd80a207947b540539f723b8c6924051843e038c0ee85510a4e05c40c981911bb6014c0288fa31a4a00546598cb1044228640fe821c8443349431080bf1f6d07760ee8f44843b06e47dc41dd9f7a3a8410d821d03ba3eca10fcfbb1e8a005477b81f106dd05060268141253d084e0a09218841b15347648053047107fe0dd8e650a063bca0fec5370b19003e3848cb5001e07f209fc1c3017a3b22071cf1d027e3dac071813f03fe)) (q (ReplayFast.packedGroup 6 0x22ec05a9259174501e600083ed005227044248208804301b400d90b3004101b601086c705e1012e00083ed00520822010c02105d6000422389c30b2e006a010c01516a6010c82e801500020fb401481410d76134c36d91370b7e00842de804b2052067496090e3050e196c0ec81d11e5608945094063a4a2268a01dd30b15e900964dc89e300ba009200ec00120024df490584ab0c3a298200cc4dd09a61aec2b483ed23c200ec22d84610032007489a83bd20fd01660c28f0e80ab0b64991404da1c608c201fd0f709560004212848d07da00a41a3834301c61bdc0ad84710af6072201dc6bb09a64784230913525be17a42f2865b0125003e24780a9000300fc000801b0ac2003c000801b007601e424789c5037a045c2a1403f809a096402a803b001e482c01f80790222171c9a781a30b6a2fca02ac00f009a482c1fb803b00f227145bf80bd00ae2ee40538ba6809b0154000833100de006c0449257009a015602a8001068e00ec01f8079001e0cc4247809700de006c02c85c700c64b1439380b5253206f48a3800280c727948f8929713c101661d589bb0a8606c4187805880ab00041a3803b007e2dfc05e8bb9177e2a2404b85c70112068c0cf4049899e023c069403b80aa00ec08a80008077020401d803f00f2003c000848f0092022c046806d037a133c0318b0a811b26d48dd89b881030004040811500a902060008055011600ec03c800f091e006c23f80e7024e1cac88b9073080a18ec82692030102263c380895880ab0124000801b009b00fc03c800f091e01740d889c30362030c2cf81010c7641344c84049807601e44d7800f0002123c00d87850ac6066c582403f800203fc007403b8002003c024801b01ce015c01d84cf017a136403c848f0116049c395873120e6205c202863b209a00fc026806313920ec405b403f8002003c024801b00ae422c01d84cf017a025c2e3803f02790126000803b017a003c247808b015a49447f5870506fa107c04e808d21ba006c07381270e561cb4839871500fe0d7c96b83a300aa01242c480c9236a0f246a040ad807602b48dd803b015a00041a38041017a025c2e39299027902b601d808b0002010426780bd00f2003c24780ad018a06f403140c580f202f401d8001008202b404584cf09b227241d8801b016f10b4073812724ea1c9a056cbcf0a76277a046c0270a3500ee03c8001017a003c046908b00ae026400d80e700760e1424780ad04b100ee5db8ba51386175401d408d80f20004020808d24a23fac25e809d003602dc073818b1385023604680b78002003c00d80bd00f20cc4247806f015b039c3568089024e1cac83984050c76413410189bf0f0a000a046c001008202f403c8bb7174a03bc4e14079801e000404680ad016e053c2478e7f00f2025c2e3927f228901e6000814f015a003c80084ad003616842478135012e0d0403c40b7829e400425690b5097a006c2478e7f16720404073847f01161eb4093814917361cac1659073146a11042c49176815b0234000814f012e0e34544408d8002053c04b914b0002003c0a7808d200212b485a80971ab202248de8a83063606fa046c0b7001e000404b814f018a400425690b500361684247813505ee0d0405680798116039c03c808d04b102b607380d100ba02b40db8a4a815b022405640d1873229b205bc00f0002025c0a780c5200212b485a84bd0036123c73f813d01a2171c05b80e7228a1eb42da8b96816f04f405b8b1281a3000409e8089001e025c0a79001095a123c2d08135068202b2062c001029e0e1404b838d04b100fe044842d01ce451409385b5007e1c9a046c08d015b08a46a5400189ca02b400a80d116aa003c000808b099e1c8c32f817716062d943d6810108fe202c5a380c50559034e2da813081a3003c00084e501a602b400a836f0e46022408991ed07ee0054081810716be2cf4121805d01a1041e00a80e700f22d040528af282071c8c0898015106a040c0838b3d15f2075c50b410781ce01e40834113802a010c59d8af500ba063a069c00f000206e42699251214647b41fb80150e46197c1b780990112034c0898b5f16ae16d41d24113885a0054073847f024e1c9c395911720e601fc1af814315ee0404380817d266a2852069c015169e2d2457a85d50d6e0c44978867b1d7e1c9a000c01500022d9400a8001001e05dc5aa848f0116097c3d681270b3e2c0c5a3872b0c760404839817d00fe031602a84f501a5000627280010159018e09687270e6202d440b8fcf00c500ce00a87ad15e5000601980150002073a05fca1b05962c02031c04d000500060008015018a003a019c001001e02f400a848f017e010c5b18af9167a1ab40eb8a170b0a480c33086a70066108c75a8b568067161400a88e711d6018c3168b57044600ca05fd05d2406005408180e7017e1eb4083c01515e6022c0c740dd802a041a05fc0e7028e00540b989e6817b0eac0074001801e0004342848f0d4618ec2cf800f027e00545b18685091e1a8c31d8147017e40ea000c00f0d0a123c35182950516005400080bd002a097c06e40bd84be010a000c68502160ae424786a709ba0e5c554806904563b2425380bd09e618a40818bf900022ffa070c63b072500fe0a18bce801f003c070809702c6022c6ac803f001e03840898163812e) (ReplayFast.packedGroup 6 0x18ec0af86a104b643e482a400ba0ba002a009c36b0d0222a419284b91cc217b4014856d02c2004c134843f029a0d1c03784630232185c535400385e200ec00d800d09c2000c1918063264647f402c802f096210a402a8289051601dc0f2853500e600f400081528007015c178800d0006006c000801f165628c400c89d8803f006c01680010d62011c00d800100d600b42d9823d20ba00ec00d802d239a1a84248801f005e08d4129804c803f156401d8e6114c20da400f86c321e501360008f651db20b2c0d781b1132900b6000805d14a1000e02b82f100761a04006800111520c94361804d00be0d1c037807905160a4c9168dd101ae041415282e1000600b45954079868e0c9473091cd0d4212440178235012e0462039c06f0241017e19282530699007607e801d00be05a2038d2bd141d01b6000899b0c6a033202cc18716fa05c404a40438476347200cc2cb0161003e242910d0f86412490a804302da2d7a006c00100321a34178803b064639849cf86f70d561b043618063005e297c02c800d1126003c827885880c70c8c34686a10d4e0a2c93e405980321a34178832300761bdc36186c1273e39840178a5f001a003c355801b000201b431d805900c6413c430406d80ee070c0b2400f831203ec04a926b001e01ba021d215008500b62d990b0803f0d0c00f810900460a446f7401f86860d0401a40198002015c016803b0d02006c00c82f516560c342a189d911520c940364019803e18ec00d84c9217a20543d58018803f006c8e6920300161a8482285750afe007c358800100e226548278a5080e31ac4264800100ba01c4406932d008d01c6358837080bb000495e8972805b000402b802d0c76167c5ae402d80ae00045ae802d16d21a0480b8b3f15f6040402e816880db16943fd40638d56404202cc01b097e11e409d82f480af0094178401f80361a044548967064a12e487f8347029a007c006835923de4024078817f055100b600a8691007600b4000930116d500b634884c5090613ac3e19049242a00b2028d1e91ef60b3412e8070809f0d5c2179274809700545b54049a1c6046c2398232808f413c4eb403b80760bd4000816b004a2a8a01fc4cb003500ee04480971ab2025c1a3834303b20134059403381124312012d10d0f86412490a801a8033101400d400fa646074c6db40018002006400787d100350086191939f2525007695e8b0a8033000400784dd0032134c35d804102de0c7427b80f508b6453c5974019801e006c00e85970ac2007400780970032171c00d8001088e00840128259011e4b62012c0190002003c223801b0042007404b85c7002a0d1c94c806e8043277485989de803b003c00d8001088e165c07589c0801f007400781bb0001007600786c7027a000435d801d003200545b78b51004210544d5902d014a2bfa010c01516de047c5a8400f803a0064000800f026605440108043008e4e8407e8a7505ee3a72010c13302a20094010813302a2023402b803a804b00545a880218a860bdc9d0400f804a00cc01f800f0042005459e808b0b761cb438a8237038d003e0108025006600fc2d88019002a0004246804726fa07dc2c48573027e285c12b800f04922be40c88058807f00545b1403b802a15845a14033804200948dd8025003a005400081c1038a4df400780e7160203740808589017e085a012c01d002a00045a887d10085008600e8019002a000402887d116bd007600c8691008e007409980010042134c0f3802501ce02c42a182cd05ee45e40194025802a02c42a182cd0075008600e8001004a42cc09980150172039c2a182cd01ba0bdc58081e70d1a4c2200ec6910032011c2658019002a00744d489a1108220fc20a80210d8e134c09e92f10e561cb43c490730f2e01cc96581370762018a010c015134246ec0e0401d8042000487a84d3003a00fc9288080807f008400090f5003a1b1c09e80190102123492783f7258a1cac88b801501ce497c0018af707620122010c03f002a00740008021205a12ac928804f2166152a01fc01d003200040cc8020803b0054000859f0c8a2d4c87a813d15ea022403640198032005401f806f003900fe00c803f0002111c1f6804b15222a1429d8976809700fc00d8019216604f201fc0190181009600a90b316a5008600a859f0c8a01e45804019800200640108025091e0ad41a189f705e5009600c8025011e0bcc000801900420104336802b02de03d430c8097003603cc87180ed073634d2012c03f00020084012802b041e0bdc04c9358807f000400c8011004247f422389c1130626441618025008219b40b780f50c32025c09183e2804b0064179402185da00660128019003610b41758021099e00041f680e70096167c2b091330c761c9c45d803f173249b45c1404b8032006c000844700420fb4049848f26fa012c8e685590b062114070884c8127009400c801b0002111c010803f054e26da012c01900360bac01080010d2200fc26783ed01ce00942b090b3031602ac5c24025888e0fb4348808f244e009201fc2eb007e299200cc0210002005400c82f121462abc5a182a716c1023600a80ae80331a44010800105e2428c00c90f5005a020600a856115e601e608082cd042d01b608082cd02910086000806d088e006c010807907da167c31d90eb0e4e))) (q (q (ReplayFast.packedGroup 6 0xb200dc097000605ec0bc9315003500be00180f28037001401580031d160fac8a1930d086a00dc00d81f301d208ba013c6d5004d003e007802f04fa04e2017ce9505063952007c00f1be1008e0018001005d00461a3803300090026008800307d600ec00280230011003601f804304e600347034043887235ca01fc39b03da07cc1398d8080730f8c01f8273007100de01b80431f1209ec7d64043806e0a041398f98807f3d646c981eb1e65002601d80091d6d00ee020801c80730e6c70740379c92389c13a8e3080230044018c03b0009004601880110006036c3eb90fd082d00c60048026802300240028031006e004408c4037800643f40ba40318b4a01f401c803f000a002402191ef21c6011c0228347006200040ef81e100f6007436b84bb08ca0eec0d2803718a50116237846d056e0112023c07526cd0116004800509be11aa01fc07d000247bc87183f1034a00dc77e4039806200240028341003a1b5c3688043008a00e47c78005031a00fc7004039800a0d04021807d00ea06ac01c809a808b01f462f8c610135010e0218075008a011c0fd80cb1b05011e7ac82711ec901160fa83ca80870f641bc403f84e60a7201ccc5f0bb63062018c389000610840ef4013821a004c08e81a11b3609e46b040098f7e171c002802b0daa227c001803104d64a740048781082d00c62e3800500561b540ec84350062060201bc039006e0ffc2038bb28073102420a841d173d00de5e58413174100ce73d8e5d03de3562014c0151585009e002801f068e00da00fc01f00090086001803280230d1c0304005802a0dbc0268025002a0dbc0238043112600440018005004e0c8c99180210692149c39f40278022000c00a836f008e010c002803920ba000c3508027039600a40ab803e8023010c023801506de1a040088a3f057e22a4528804512e5010e0008042808f0124023801505ea01bc33381a91d7501260248047002a0dbc363813d154628fc02691d100962942026c049008e0392025c7530071012600a802506dd011e0018043802a01bc750403980360302007c00f1bd100d60328075006900de72e8eb703f63562017c7a915ca076c5ea4029805e03640144033804a0392013c039006e00ba007c27f1bc1002e7f880471fe2010c0058325056a4dac007801b221a1f1488b87f1258e183c92f8aee801f010c15f800b9fe213140218485001600cc51b90a71489002e7f880430016003c88687c320921314013910d0f82427c050928b1485009e9788a44801f042c190868501460aec00d80410fe20e2c31d92ab0dba1a84826802709223532005c00b001d011e021910d0f864124262812b002a4c62021c003004a1394469400d83f2003201fc003107900ee0018154805f000c150402980060a6a00ec00305e5006600182ec8027088c0cb400d8bfa0212001c001001a000c175801506de004c00c8b4d258a1c9c39580b5222e40d44d390f515f62d742cf82a724be18ec59f80f716d10066000800d00060bac00a836f16da1adc18a80f91699004e00182eb00020564000800d00060bac00a836f03b200645ae90eb0e4e02d481a8013134d0066000800305d60034120801506de0d6c5b6400d802a0032009c0491cf5003600182eb00660dba001c00100260034025800d0002000c0098bef0d6e0bd452987650e5e00fc97840138032003400180250025006600684c505ea1adc00e400d802a00a40018001005e2db40148001000600bc006816b17d900360148003000200bc2688aa7001a4bc40a587270e56480c3508761222e28cc2c18b9509121c0400c8b2c805300a4017800d0bfe0004137803b111a2244551867109a21ab418a91810176207440f863d0c8641248b190830f26445c88d8a750b7604ac89f809f0d9a16e4041808701be1f7c0288dc080771344356801c80530054017800d0bfe0004014803b16ba000400a88ed11de134426c842d0b3e190487587270e561cc484f927520e6205c03f9337036a0f0c1588679230100ee0ca803a80530bc4017802902660004001801b028a150a01dc00112e600ec528814b223a040490186a1103e1cec2c19117059629ca014c02f001a0004178802902a6052c90186a100ce160c4d94029807600040a592030d4200a42c18347068601a40218311223a3e9c7bb8d29103a06cc82490eb144d010e0348a0b00b6010a014d045005100ee000810b06421a141cb938d00a6006c145920300d2039c02d8cfa805f0054001802f00164b1c5b2402f890a203c26192eb0f86420c99b85290f82427c3b086b109aa09bc02792c7062a460404f923702ba19dc33c92f2805b077c03040298236456200fd15f069610dc19940198d6207649bb82e705ee096c1c7400d8002003400c82f517ce000c1ad8bee803300640018001001a13445f48aa7265a000c000800d06ce2a9a00cc001001a0064120801f103a1e9a00fc015000241248758b5c80331ab4006800100322a84268801d872a4bc200cc0cf018d004e00a8b76801b0034007c03305e9003600a800f0017130c88687c32092033c0954003802a0034178803b0006004c0b3800b03060c8c145805480170bc401d80030026003400c803b0d02429400d8001001628c400e89d8803300ec34090a50036002c036801d00e1002e0b3801b001615b417b859f01ce) (ReplayFast.packedGroup 4 0xc0048417001a05d2009c005000e002c001803d20c20e7a000c007000600040ac802f00260014830803c80270e7c005400f800e3d4c7e381ed1f0500260038129025e001c09480910249001e002800700320024126800e800f00643df80131f1e001c00f40138026003c90180088027000c0f091d707d63fcc009401180060044350401380160e2400190fd0025003e007801c802b009401140118a6e4a32006c5392681001e00e800d163e001c00183b500160a5c36a828d03be00e2006c0150b52004400183b500160a5c2a0828d0019005658f800701aa004400183b5052e002c00b81f90029005e874800a802b36541398d448023004436a801c80232c7c00381df00060ed41f1400b8006000400580310051002e964800b0062000c00a897e801f000c020800f0022005c007804100060014010801b189e313404b806506da1422010c00504ce099406d85088037003c02080050056008473e827904ee3a146f286d500350086002802b001e01040fa8e8d0082001400d86d30db2025c2848c17182a3f0200dc0350009005e00182bf0041004600291431b9608fc087400f801e006c04b80050056009c0c0400f802e18cc28a801b012e0104002802b0006003c21081e30021005e00d809700820014015800304d64a7400b800f0daa)) (q (ReplayFast.packedGroup 1 0x2c001801d000a00f401986d525423a5c75d82811be5000600180db201e004c0018001000a036c8078347008200241da90610022005400740098016) (ReplayFast.packedGroup 0 0x50112025c6d1800100760062000c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27347 : (runProg 6 (evenMask 217) (s27347,get4 s27347 0) p27347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h102 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s27347 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z1149 23),Z5349,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2054,(R Z5990 u92 92),Z2054,Z2054⟩,⟨Z2841,(R (R Z7201 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z247,(R (R Z4337 u86 86) u102 102),Z247,Z247⟩,⟨Z1323,(R (R Z5483 u86 86) u102 102),Z1323,Z1323⟩,⟨(R u43 Z2247 43),(R Z6412 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),(R Z7339 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4604,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u23 Z1577 23),Z5670,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u49 Z2505 49),(R Z6775 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3318,(R (R Z7485 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z934 u86 86),Z5238,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u107 Z1827 107),Z5798,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2670,Z6971,Z2670,Z2670⟩,⟨Z3641,(R (R Z7686 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1167 23),Z5385,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2081,Z6070,Z2081,Z2081⟩,⟨Z2876,(R Z7238 u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),(R Z4362 u86 86),(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R Z1359 u92 92),(R Z5499 u86 86),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2309 45),(R Z6554 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4668,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1604,(R Z5695 u106 106),Z1604,Z1604⟩,⟨Z2522,(R (R Z6838 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3436,Z7567,Z3436,Z3436⟩⟩,⟨⟨Z995,(R Z5269 u102 102),Z995,Z995⟩,⟨Z1882,(R Z5819 u102 102),Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R Z7005 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3688,(R (R Z7738 u30 30) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1216,(R Z5439 u86 86),Z1216,Z1216⟩,⟨Z2178,Z6206,Z2178,Z2178⟩,⟨Z2952,(R (R Z7271 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z363 8),Z4464,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u12 Z1416 12),(R Z5611 u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2331 45),Z6642,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),(R (R Z7410 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨Z1653,Z5757,Z1653,Z1653⟩,⟨(R u113 Z2557 113),Z6913,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7599 u30 30),Z3496,Z3496⟩⟩,⟨⟨Z1021,(R Z5289 u102 102),Z1021,Z1021⟩,⟨Z1947,(R Z5838 u106 106),Z1947,Z1947⟩,⟨(R Z2781 u102 102),(R Z7056 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3758,(R (R Z7814 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4248,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1278,(R (R Z5467 u86 86) u106 106),Z1278,Z1278⟩,⟨(R u107 Z2229 107),Z6304,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2987,(R Z7308 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u14 Z466 14),(R Z4560 u102 102),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1477 29),(R Z5642 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6721 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3208 u128 128),(R Z7434 u92 92),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5206,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,(R Z5776 u106 106),Z1742,Z1742⟩,⟨Z2646,(R Z6936 u92 92),Z2646,Z2646⟩,⟨Z3589,(R Z7644 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z5309,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2018,(R Z5860 u106 106),Z2018,Z2018⟩,⟨(R u23 Z2806 23),(R Z7173 u16 16),(R u23 Z2806 23),(R u23 Z2806 23)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1153 23),(R Z5357 u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u8 Z2059 8),Z6014,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,Z7216,Z2853,Z2853⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R (R Z4347 u86 86) u106 106),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1339,(R (R Z5487 u86 86) u102 102),Z1339,Z1339⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6456 u92 92),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3041 107),(R (R Z7343 u16 16) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4625 u102 102) u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1581 23),Z5676,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2509 113),Z6798,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,(R (R Z7500 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u23 Z954 23),Z5244,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1840,(R Z5802 u106 106),Z1840,Z1840⟩,⟨Z2674,Z6979,Z2674,Z2674⟩,⟨Z3654,(R Z7693 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3950 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R Z5404 u106 106),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R Z2100 u72 72),(R (R Z6097 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2885,Z7246,Z2885,Z2885⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4366 u86 86),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1371,(R Z5503 u86 86),Z1371,Z1371⟩,⟨(R u109 Z2315 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7380 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4675 u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5699,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,Z7576,Z3452,Z3452⟩⟩,⟨⟨Z1000,Z5273,Z1000,Z1000⟩,⟨Z1887,(R (R Z5823 u102 102) u106 106),Z1887,Z1887⟩,⟨Z2734,(R (R Z7015 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3712,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4222 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1220 8),(R Z5445 u86 86),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2212 43),Z6226,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,Z7288,Z2960,Z2960⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4488,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1420,(R Z5619 u106 106),Z1420,Z1420⟩,⟨(R u45 Z2335 45),Z6674,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3163,(R Z7414 u30 30),Z3163,Z3163⟩⟩,⟨⟨Z774,Z4716,Z774,Z774⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5761 u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R Z6919 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3531,Z7610,Z3531,Z3531⟩⟩,⟨⟨Z1028,Z5294,Z1028,Z1028⟩,⟨Z1955,(R Z5842 u106 106),Z1955,Z1955⟩,⟨(R (R Z2785 u86 86) u102 102),Z7092,(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4276,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1304,(R Z5471 u86 86),Z1304,Z1304⟩,⟨(R u107 Z2234 107),Z6330,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2996 u106 106),(R Z7320 u16 16),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4567 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5646,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R Z2457 u16 16),Z6735,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z883,(R Z5212 u86 86),Z883,Z883⟩,⟨(R (R Z1778 u102 102) u106 106),Z5780,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2652,Z6944,Z2652,Z2652⟩,⟨Z3614,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z1096,(R Z5315 u86 86),Z1096,Z1096⟩,⟨Z2032,Z5865,Z2032,Z2032⟩,⟨Z2818,(R (R Z7178 u16 16) u92 92),Z2818,Z2818⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1158 23),Z5373,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2063,Z6033,Z2063,Z2063⟩,⟨(R Z2864 u64 64),Z7225,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4351 u86 86),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1350,(R Z5491 u86 86),Z1350,Z1350⟩,⟨(R u107 Z2276 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3052,(R (R Z7354 u16 16) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z573 12),(R Z4632 u102 102),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1585 29),(R Z5683 u102 102),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2513 113),(R Z6808 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3393,(R (R Z7511 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨(R Z984 u87 87),(R Z5250 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,(R Z5806 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6984,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3671,(R Z7699 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4193 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1208 23),Z5410,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6130 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7253 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4446 u106 106),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1397,(R Z5507 u86 86),Z1397,Z1397⟩,⟨(R u109 Z2323 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7389 u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4680 u106 106),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1625,Z5703,Z1625,Z1625⟩,⟨(R u113 Z2549 113),(R Z6901 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,Z7580,Z3458,Z3458⟩⟩,⟨⟨Z1004,(R Z5279 u106 106),Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R (R Z5827 u102 102) u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2748,(R (R Z7030 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3719,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4229 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5449 u86 86),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2217 43),(R Z6238 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2968,(R Z7294 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z408 1),Z4497,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1425 12),(R Z5631 u102 102),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6694,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3191,Z7423,Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z4732,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨Z1678,(R Z5765 u102 102),Z1678,Z1678⟩,⟨(R u113 Z2614 113),(R Z6924 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3566,(R (R Z7629 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z1037 u92 92),(R Z5300 u106 106),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1964,Z5850,Z1964,Z1964⟩,⟨Z2792,(R Z7118 u92 92),Z2792,Z2792⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4318 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,(R (R Z5475 u86 86) u106 106),Z1309,Z1309⟩,⟨(R u107 Z2238 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),(R Z7324 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4572,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5651,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨Z2479,Z6740,Z2479,Z2479⟩,⟨Z3248,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z906,(R (R Z5216 u86 86) u106 106),Z906,Z906⟩,⟨Z1784,Z5785,Z1784,Z1784⟩,⟨Z2661,Z6959,Z2661,Z2661⟩,⟨Z3618,Z7663,Z3618,Z3618⟩⟩,⟨⟨Z1102,(R Z5322 u86 86),Z1102,Z1102⟩,⟨Z2046,Z5869,Z2046,Z2046⟩,⟨Z2830,(R Z7186 u16 16),Z2830,Z2830⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1162 23),Z5378,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u8 Z2067 8),Z6042,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2869,Z7230,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4357 u86 86),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R Z1354 u92 92),(R (R Z5495 u86 86) u106 106),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),(R (R Z7362 u16 16) u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4650 u106 106),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u23 Z1589 23),Z5689,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2517 113),(R Z6820 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3403,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3403,Z3403⟩⟩,⟨⟨Z989,Z5255,Z989,Z989⟩,⟨Z1862,Z5814,Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R Z6997 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3677,Z7728,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4202,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,(R Z5433 u86 86),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6166 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R Z7262 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z354 8),Z4458,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1410 u92 92),Z5594,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4690 u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5707,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),Z6906,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R (R Z7588 u30 30) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z1009,Z5283,Z1009,Z1009⟩,⟨Z1913,(R Z5834 u102 102),Z1913,Z1913⟩,⟨Z2757,(R (R Z7036 u64 64) u128 128),Z2757,Z2757⟩,⟨Z3737,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4236,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5453 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u43 Z2225 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2976,(R Z7303 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),Z4508,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,(R Z5638 u106 106),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6713,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3204,Z7430,Z3204,Z3204⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z5199,(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5771,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2628,Z2628⟩,⟨Z3575,Z7639,Z3575,Z3575⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5305,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1969,(R Z5856 u106 106),Z1969,Z1969⟩,⟨(R u23 Z2797 23),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4330 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R Z5479 u86 86),Z1316,Z1316⟩,⟨(R u43 Z2243 43),Z6370,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3016 43),(R Z7330 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4592 u102 102),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1573 29),(R Z5666 u106 106),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R Z2485 u128 128),(R Z6754 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3261 u128 128),Z7464,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z930 u86 86),(R Z5220 u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u43 Z1801 43),(R Z5789 u102 102),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2665,Z6963,Z2665,Z2665⟩,⟨Z3633,(R (R Z7672 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨Z1111,Z5340,Z1111,Z1111⟩,⟨Z2050,Z5954,Z2050,Z2050⟩,⟨(R Z2837 u87 87),Z7191,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1150 23),Z5351,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u8 Z2056 8),(R Z5994 u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2844,Z7204,Z2844,Z2844⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R (R Z4340 u86 86) u102 102),(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1327,(R (R Z5484 u86 86) u102 102),Z1327,Z1327⟩,⟨(R u43 Z2248 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),(R Z7340 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4612,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,Z5671,Z1578,Z1578⟩,⟨(R u113 Z2506 113),(R Z6776 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3322,(R (R Z7487 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z936,(R Z5239 u102 102),Z936,Z936⟩,⟨Z1833,Z5799,Z1833,Z1833⟩,⟨Z2671,(R Z6972 u92 92),Z2671,Z2671⟩,⟨Z3649,(R (R Z7687 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,Z5389,Z1201,Z1201⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨Z2878,(R Z7239 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z307 8),(R Z4363 u86 86),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1360,(R Z5500 u86 86),Z1360,Z1360⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6556 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7373 u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4672,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1605,(R Z5696 u106 106),Z1605,Z1605⟩,⟨(R u49 Z2523 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3437,(R Z7568 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z996,Z5270,Z996,Z996⟩,⟨Z1884,(R Z5820 u102 102),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3707,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1217 8),(R Z5440 u86 86),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2179,Z6214,Z2179,Z2179⟩,⟨Z2957,Z7281,Z2957,Z2957⟩⟩,⟨⟨(R u8 Z365 8),Z4476,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1417,Z5612,Z1417,Z1417⟩,⟨(R u45 Z2332 45),Z6646,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),Z7411,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z762,Z4704,Z762,Z762⟩,⟨Z1654,Z5758,Z1654,Z1654⟩,⟨(R u113 Z2558 113),Z6915,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7601 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z1022,(R Z5290 u102 102),Z1022,Z1022⟩,⟨Z1949,(R Z5839 u106 106),Z1949,Z1949⟩,⟨(R Z2782 u86 86),(R Z7065 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3759,(R (R Z7816 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4252,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1284,(R Z5468 u86 86),Z1284,Z1284⟩,⟨(R u107 Z2230 107),(R Z6310 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2990,(R Z7312 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4564,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5643,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6725,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3210 u128 128),(R Z7435 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5207,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z5777 u106 106),Z1754,Z1754⟩,⟨Z2647,(R Z6937 u30 30),Z2647,Z2647⟩,⟨Z3591,(R Z7646 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z5310,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2020,(R Z5861 u106 106),Z2020,Z2020⟩,⟨(R u23 Z2807 23),(R Z7175 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1154 23),Z5358,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2060,Z6018,Z2060,Z2060⟩,⟨Z2856,(R Z7217 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R (R Z4348 u86 86) u106 106),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1340,(R (R Z5488 u86 86) u106 106),Z1340,Z1340⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6462,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3042 107),(R (R Z7344 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4626 u102 102) u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1582,Z5678,Z1582,Z1582⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R Z7502 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z960,Z5245,Z960,Z960⟩,⟨Z1841,(R Z5803 u106 106),Z1841,Z1841⟩,⟨Z2675,Z6980,Z2675,Z2675⟩,⟨Z3656,(R Z7695 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3962,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1205 23),(R Z5405 u106 106),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R (R Z2101 u72 72) u102 102),Z6102,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2888 u128 128),(R (R Z7247 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4368 u86 86),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1383,(R Z5504 u86 86),Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R (R (R Z6567 u64 64) u92 92) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3105,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4676 u106 106),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R Z1621 u93 93),Z5700,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2528 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3454,(R (R Z7577 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z1001,Z5274,Z1001,Z1001⟩,⟨Z1888,(R (R Z5824 u102 102) u106 106),Z1888,Z1888⟩,⟨Z2736,Z7016,Z2736,Z2736⟩,⟨Z3713,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4224 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),(R (R Z5446 u86 86) u102 102),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2213 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2962,(R (R Z7289 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4490 u106 106),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u12 Z1421 12),Z5623,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6682,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7415,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z775,Z4720,Z775,Z775⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5762 u102 102) u106 106),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6920 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3533,(R (R Z7611 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z1031,Z5296,Z1031,Z1031⟩,⟨Z1956,Z5843,Z1956,Z1956⟩,⟨(R (R Z2786 u86 86) u102 102),(R Z7097 u92 92),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4280,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1305 u93 93),(R Z5472 u86 86),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2235 107),Z6334,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2997 u106 106),(R Z7321 u16 16),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4568 u106 106),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1558,Z5647,Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),Z6736,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7447 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z894,(R Z5213 u86 86),Z894,Z894⟩,⟨(R (R Z1779 u102 102) u106 106),Z5781,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2653,(R (R Z6945 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3615,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z1098,(R Z5317 u86 86),Z1098,Z1098⟩,⟨Z2041,Z5866,Z2041,Z2041⟩,⟨Z2819,(R (R Z7179 u16 16) u30 30),Z2819,Z2819⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1159 23),(R Z5374 u102 102),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2064 8),(R Z6037 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2865 u64 64),(R (R Z7226 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4352 u86 86),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1351,(R Z5492 u86 86),Z1351,Z1351⟩,⟨(R (R Z2294 u76 76) u106 106),Z6506,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3056,(R (R Z7358 u16 16) u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u12 Z579 12),(R Z4640 u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z5685 u102 102),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2514 113),Z6810,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3394,(R Z7512 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R Z985 u87 87),(R Z5252 u106 106),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1858,Z5809,Z1858,Z1858⟩,⟨(R u49 Z2687 49),Z6988,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3672,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4194 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5411,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6134 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7255 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4448 u106 106),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1407 u92 92),(R Z5508 u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3117 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z724,(R Z4684 u106 106),Z724,Z724⟩,⟨Z1630,Z5704,Z1630,Z1630⟩,⟨(R u113 Z2550 113),Z6902,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,Z7584,Z3460,Z3460⟩⟩,⟨⟨Z1006,Z5280,Z1006,Z1006⟩,⟨(R u45 Z1899 45),(R Z5828 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2749,Z7031,Z2749,Z2749⟩,⟨Z3724,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4230 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5450 u86 86),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2222 43),(R Z6270 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2970,(R Z7295 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u1 Z414 1),Z4499,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1427 12),(R Z5632 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2358 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3193,(R Z7424 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R Z5193 u86 86),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5766 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6926 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3570,(R (R Z7632 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R Z1040 u92 92),(R Z5301 u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1965,(R Z5853 u106 106),Z1965,Z1965⟩,⟨(R u23 Z2794 23),Z7125,(R u23 Z2794 23),(R u23 Z2794 23)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4320 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1310,(R Z5476 u86 86),Z1310,Z1310⟩,⟨(R u107 Z2240 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3007 43),(R Z7325 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4576,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5663,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R Z2482 u128 128),Z6742,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3252,(R Z7455 u30 30),Z3252,Z3252⟩⟩,⟨⟨Z908,(R Z5217 u86 86),Z908,Z908⟩,⟨(R u43 Z1789 43),Z5786,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2662,Z6960,Z2662,Z2662⟩,⟨Z3619,Z7664,Z3619,Z3619⟩⟩,⟨⟨Z1105,(R Z5324 u86 86),Z1105,Z1105⟩,⟨Z2047,Z5871,Z2047,Z2047⟩,⟨Z2834,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2834,Z2834⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1163 23),Z5380,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u8 Z2068 8),Z6044,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2870,Z7234,Z2870,Z2870⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R Z4359 u86 86),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨(R Z1355 u92 92),(R (R Z5496 u86 86) u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2300 45),(R (R Z6534 u30 30) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3076,(R (R Z7365 u16 16) u30 30),Z3076,Z3076⟩⟩,⟨⟨(R u12 Z589 12),(R Z4652 u106 106),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u23 Z1590 23),Z5691,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2518 113),Z6821,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,(R Z7531 u30 30),Z3432,Z3432⟩⟩,⟨⟨Z990,Z5256,Z990,Z990⟩,⟨Z1863,Z5816,Z1863,Z1863⟩,⟨(R u113 Z2712 113),(R Z6999 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3680,(R (R Z7729 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1213 8),(R (R Z5435 u86 86) u102 102),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2175,Z6174,Z2175,Z2175⟩,⟨Z2946,(R Z7263 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z356 8),Z4460,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1411 u92 92),Z5595,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2328 109),Z6630,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4692 u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5753 u102 102),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6907 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,(R Z7593 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z1016,Z5284,Z1016,Z1016⟩,⟨(R u109 Z1930 109),(R Z5835 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2759,Z7045,Z2759,Z2759⟩,⟨Z3739,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4240,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1254,(R Z5464 u86 86),Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2979,(R Z7305 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1432 12),(R Z5639 u106 106),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6714,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3205 u128 128),Z7431,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5202 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5772,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2633,Z6933,Z2633,Z2633⟩,⟨Z3578,Z7641,Z3578,Z3578⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z5306,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1996,(R Z5857 u106 106),Z1996,Z1996⟩,⟨Z2801,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2801,Z2801⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4332 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,(R Z5480 u86 86),Z1317,Z1317⟩,⟨(R u43 Z2244 43),Z6386,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4596,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5667,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R Z2486 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3262 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z931 u86 86),(R Z5221 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1807,(R (R Z5790 u102 102) u106 106),Z1807,Z1807⟩,⟨Z2666,Z6967,Z2666,Z2666⟩,⟨Z3635,(R (R Z7677 u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z1114,(R Z5344 u102 102),Z1114,Z1114⟩,⟨Z2051,Z5958,Z2051,Z2051⟩,⟨(R Z2838 u87 87),(R Z7192 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1151 23),Z5354,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2057,Z6002,Z2057,Z2057⟩,⟨Z2847,Z7207,Z2847,Z2847⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4345 u86 86) u106 106),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1330 u30 30),(R (R Z5485 u86 86) u102 102),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6448 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u107 Z3035 107),(R Z7341 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4616,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R Z5672 u102 102),Z1579,Z1579⟩,⟨(R u113 Z2507 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3324,(R (R Z7488 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u23 Z941 23),(R Z5241 u106 106),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1837,Z5800,Z1837,Z1837⟩,⟨Z2672,Z6974,Z2672,Z2672⟩,⟨Z3652,(R (R Z7688 u30 30) u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1202 23),(R (R Z5391 u102 102) u106 106),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2092,Z6073,Z2092,Z2092⟩,⟨Z2879,Z7240,Z2879,Z2879⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R Z4364 u86 86),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1361,(R Z5501 u86 86),Z1361,Z1361⟩,⟨(R u109 Z2313 109),(R Z6558 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4673 u106 106),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1608,(R Z5697 u106 106),Z1608,Z1608⟩,⟨(R u49 Z2524 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,Z7570,Z3439,Z3439⟩⟩,⟨⟨Z998,(R Z5271 u106 106),Z998,Z998⟩,⟨Z1885,(R Z5821 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7012,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3708,(R Z7744 u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4218,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1218 8),(R Z5442 u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2210 43),Z6218,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2958,(R (R Z7282 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u8 Z366 8),Z4480,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1418,Z5614,Z1418,Z1418⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6650 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3153 u93 93),Z7412,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z772,Z4708,Z772,Z772⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨(R u49 Z2576 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3527,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z1025,(R Z5291 u102 102),Z1025,Z1025⟩,⟨Z1950,(R Z5840 u106 106),Z1950,Z1950⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3760,(R (R Z7817 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4262,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1301 u93 93),(R Z5469 u86 86),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2232 107),Z6318,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2993 u106 106),(R Z7316 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4565 u106 106),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5644,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨Z2435,(R (R Z6730 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3211,Z7440,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5209 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z5778 u106 106),Z1755,Z1755⟩,⟨Z2650,Z6938,Z2650,Z2650⟩,⟨Z3595,(R Z7648 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z5312,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2021,(R Z5862 u106 106),Z2021,Z2021⟩,⟨Z2815,(R Z7176 u16 16),Z2815,Z2815⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1155 23),Z5359,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2061,Z6022,Z2061,Z2061⟩,⟨(R Z2861 u64 64),Z7219,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4349 u86 86),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1342,(R Z5489 u86 86),Z1342,Z1342⟩,⟨(R u107 Z2273 107),Z6464,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3044 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4627 u102 102) u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5679,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2511 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7506,Z3339,Z3339⟩⟩,⟨⟨Z970,Z5246,Z970,Z970⟩,⟨Z1847,(R Z5804 u106 106),Z1847,Z1847⟩,⟨Z2676,(R (R Z6981 u64 64) u128 128),Z2676,Z2676⟩,⟨Z3665,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4189,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1206 23),(R Z5406 u106 106),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6110,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u128 128),(R Z7249 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4422,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1384,(R Z5505 u86 86),Z1384,Z1384⟩,⟨(R u109 Z2317 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4677 u106 106),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5701,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z6889,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,(R Z7578 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z1002,Z5275,Z1002,Z1002⟩,⟨Z1889,(R (R Z5825 u102 102) u106 106),Z1889,Z1889⟩,⟨Z2737,Z7023,Z2737,Z2737⟩,⟨Z3715,(R Z7764 u92 92),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4226,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,(R Z5447 u86 86),Z1245,Z1245⟩,⟨(R u43 Z2214 43),(R Z6234 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2963,(R (R Z7291 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4492 u106 106),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u12 Z1423 12),(R (R Z5626 u102 102) u106 106),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2337 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7419,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z776,Z4724,Z776,Z776⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5763 u102 102),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3553,(R (R Z7617 u64 64) u128 128),Z3553,Z3553⟩⟩,⟨⟨Z1034,(R Z5298 u106 106),Z1034,Z1034⟩,⟨Z1959,Z5845,Z1959,Z1959⟩,⟨Z2787,Z7114,Z2787,Z2787⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4290 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1306 u93 93),(R (R Z5473 u86 86) u102 102),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2236 107),Z6336,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2998 u106 106),(R (R Z7322 u16 16) u92 92),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z478 14),Z4569,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5648,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6737,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R Z7449 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z904,(R (R Z5214 u86 86) u102 102),Z904,Z904⟩,⟨(R Z1781 u106 106),Z5782,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2654,Z6947,Z2654,Z2654⟩,⟨Z3616,Z7660,Z3616,Z3616⟩⟩,⟨⟨Z1099,(R (R Z5319 u86 86) u102 102),Z1099,Z1099⟩,⟨Z2043,Z5867,Z2043,Z2043⟩,⟨Z2821,(R Z7180 u16 16),Z2821,Z2821⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1160 23),Z5375,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u8 Z2065 8),(R Z6038 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2866 u64 64),Z7227,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4354 u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1352,(R Z5493 u86 86),Z1352,Z1352⟩,⟨(R u45 Z2297 45),Z6518,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3067,(R (R Z7360 u16 16) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4644 u102 102),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z5686 u102 102),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2515 113),Z6812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,(R Z7513 u30 30),Z3395,Z3395⟩⟩,⟨⟨Z986,Z5253,Z986,Z986⟩,⟨Z1859,Z5810,Z1859,Z1859⟩,⟨(R u49 Z2688 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3674,Z7708,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4195 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1210 23),Z5417,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6138,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4450,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1408 u92 92),(R Z5592 u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3119 45),(R Z7393 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4686 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5705,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2551 113),Z6904,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,Z7586,Z3462,Z3462⟩⟩,⟨⟨Z1007,Z5281,Z1007,Z1007⟩,⟨(R u45 Z1904 45),(R Z5830 u102 102),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2750,(R (R Z7033 u64 64) u128 128),Z2750,Z2750⟩,⟨Z3733,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R Z4231 u106 106),Z141,Z141⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5451 u86 86),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2223 43),(R Z6282 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2971,(R (R Z7297 u16 16) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R Z429 u13 13),Z4504,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u12 Z1429 12),Z5636,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6702,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3202,Z7426,Z3202,Z3202⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5195,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5767 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6928 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3572,(R Z7633 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z1041 u92 92),(R Z5302 u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1966,(R Z5854 u106 106),Z1966,Z1966⟩,⟨Z2795,(R (R Z7128 u30 30) u92 92),Z2795,Z2795⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4322 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,(R Z5477 u86 86),Z1311,Z1311⟩,⟨(R u107 Z2241 107),(R Z6362 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3009 43),(R Z7327 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4582,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5664 u102 102),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨Z2483,(R (R Z6747 u64 64) u128 128),Z2483,Z2483⟩,⟨(R Z3258 u128 128),(R Z7457 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z923,(R Z5218 u86 86),Z923,Z923⟩,⟨(R u43 Z1792 43),Z5787,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2663,(R Z6961 u92 92),Z2663,Z2663⟩,⟨Z3620,Z7665,Z3620,Z3620⟩⟩,⟨⟨Z1107,(R Z5325 u86 86),Z1107,Z1107⟩,⟨Z2048,Z5872,Z2048,Z2048⟩,⟨(R Z2835 u87 87),Z7189,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1164 23),Z5381,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2069 8),(R Z6062 u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2872,Z7236,Z2872,Z2872⟩⟩,⟨⟨Z300,(R Z4360 u86 86),Z300,Z300⟩,⟨(R Z1356 u92 92),(R (R Z5497 u86 86) u106 106),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6542 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3077 u64 64),(R (R Z7366 u16 16) u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4656,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1591,(R Z5693 u106 106),Z1591,Z1591⟩,⟨(R u113 Z2519 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3433,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z991,Z5257,Z991,Z991⟩,⟨Z1875,(R (R Z5817 u102 102) u106 106),Z1875,Z1875⟩,⟨(R u113 Z2714 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3682,(R (R Z7732 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4208,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1214,(R (R Z5437 u86 86) u106 106),Z1214,Z1214⟩,⟨Z2176,(R Z6194 u92 92),Z2176,Z2176⟩,⟨Z2947,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u8 Z357 8),Z4461,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1412,Z5596,Z1412,Z1412⟩,⟨Z2329,Z6634,Z2329,Z2329⟩,⟨(R u109 Z3137 109),Z7399,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z752,Z4696,Z752,Z752⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5755 u106 106),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6909,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R Z7595 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z1018,(R (R Z5286 u102 102) u106 106),Z1018,Z1018⟩,⟨(R Z1939 u102 102),(R Z5836 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2762,(R (R Z7052 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3741,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4244,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1255 29),(R (R Z5465 u86 86) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2227 107),Z6294,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2983,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R u12 Z1433 12),(R Z5640 u106 106),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3206 u128 128),Z7432,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5203,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5774 u106 106),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2640,Z6934,Z2640,Z2640⟩,⟨Z3582,(R (R Z7642 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z5307,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2008,(R Z5858 u106 106),Z2008,Z2008⟩,⟨(R u23 Z2802 23),(R (R Z7151 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4334 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,(R (R Z5481 u86 86) u102 102),Z1321,Z1321⟩,⟨(R u43 Z2245 43),Z6394,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3019 43),(R Z7332 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4598 u106 106),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u29 Z1575 29),Z5668,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2490 49),(R Z6766 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,(R (R Z7478 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z932 u86 86),Z5235,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1815 107),(R Z5792 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,Z6969,Z2668,Z2668⟩,⟨Z3637,Z7682,Z3637,Z3637⟩⟩,⟨⟨(R Z1119 u30 30),(R Z5346 u106 106),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2052,Z5962,Z2052,Z2052⟩,⟨(R Z2839 u87 87),Z7196,(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1152 23),Z5356,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u8 Z2058 8),Z6010,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2852,Z7215,Z2852,Z2852⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),(R (R Z4346 u86 86) u106 106),(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1338,(R (R Z5486 u86 86) u102 102),Z1338,Z1338⟩,⟨(R u43 Z2250 43),Z6452,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4620,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1580 23),(R Z5674 u106 106),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2508 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,(R Z7491 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u23 Z953 23),Z5243,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1838,Z5801,Z1838,Z1838⟩,⟨Z2673,Z6978,Z2673,Z2673⟩,⟨Z3653,(R Z7689 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1203 23),(R Z5403 u106 106),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6085,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2882,Z7244,Z2882,Z2882⟩⟩,⟨⟨(R u8 Z309 8),(R Z4365 u86 86),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1362,(R Z5502 u86 86),Z1362,Z1362⟩,⟨(R u109 Z2314 109),(R Z6562 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7379 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4674 u106 106),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1617,Z5698,Z1617,Z1617⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,Z7574,Z3451,Z3451⟩⟩,⟨⟨Z999,Z5272,Z999,Z999⟩,⟨Z1886,(R Z5822 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z7014,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3710,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4220,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1219,(R Z5444 u86 86),Z1219,Z1219⟩,⟨(R u43 Z2211 43),Z6222,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2959,(R (R Z7286 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z372 8),(R Z4484 u102 102),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u12 Z1419 12),Z5615,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2334 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,(R Z7413 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z773,Z4712,Z773,Z773⟩,⟨Z1665,Z5760,Z1665,Z1665⟩,⟨(R u49 Z2579 49),(R Z6917 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3528,Z7608,Z3528,Z3528⟩⟩,⟨⟨Z1027,(R Z5292 u106 106),Z1027,Z1027⟩,⟨Z1953,(R Z5841 u106 106),Z1953,Z1953⟩,⟨(R (R Z2784 u86 86) u102 102),Z7070,(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,⟨Z3761,(R (R Z7851 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4268,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1302 u93 93),(R Z5470 u86 86),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2233 107),Z6320,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2995 u106 106),(R Z7317 u16 16),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4566 u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5645,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R Z2456 u64 64),Z6734,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3232 u64 64),Z7442,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5210 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨Z2651,Z6942,Z2651,Z2651⟩,⟨Z3613,(R Z7650 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5314 u86 86),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2022,Z5864,Z2022,Z2022⟩,⟨Z2816,(R Z7177 u16 16),Z2816,Z2816⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1156 23),Z5361,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u8 Z2062 8),(R (R Z6026 u64 64) u128 128),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2862 u64 64),Z7223,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4350 u86 86),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1343,(R Z5490 u86 86),Z1343,Z1343⟩,⟨(R u107 Z2274 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4628 u102 102) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1584 29),(R (R Z5681 u102 102) u106 106),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2512 113),Z6806,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3392,Z7508,Z3392,Z3392⟩⟩,⟨⟨(R Z983 u87 87),Z5249,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,(R Z5805 u106 106),Z1850,Z1850⟩,⟨Z2677,(R Z6983 u30 30),Z2677,Z2677⟩,⟨Z3670,(R Z7697 u30 30),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4191,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5407 u106 106),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6114,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2892 u128 128),(R Z7251 u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z348 u72 72),Z4444,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1385,(R Z5506 u86 86),Z1385,Z1385⟩,⟨(R u109 Z2322 109),(R Z6590 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3113 45),(R Z7388 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R Z4679 u106 106),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5702,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,(R Z7579 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z1003,(R Z5277 u102 102),Z1003,Z1003⟩,⟨Z1890,(R (R Z5826 u102 102) u106 106),Z1890,Z1890⟩,⟨Z2745,(R (R Z7026 u64 64) u128 128),Z2745,Z2745⟩,⟨Z3716,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4228,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z5448 u86 86) u106 106),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2216 43),(R Z6236 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2965,(R (R Z7292 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4496,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1424,(R Z5629 u102 102),Z1424,Z1424⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6690,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3183 u30 30),(R (R Z7422 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z813,Z4728,Z813,Z813⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5764 u102 102),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3561,Z7628,Z3561,Z3561⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5299 u106 106),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1962,Z5848,Z1962,Z1962⟩,⟨Z2789,(R (R Z7117 u64 64) u128 128),Z2789,Z2789⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4296,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,(R Z5474 u86 86),Z1307,Z1307⟩,⟨(R u107 Z2237 107),Z6338,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,(R (R Z7323 u16 16) u30 30),Z2999,Z2999⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4571,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5650,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2476,(R Z6738 u92 92),Z2476,Z2476⟩,⟨Z3237,(R Z7451 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z905,(R Z5215 u86 86),Z905,Z905⟩,⟨(R (R Z1782 u102 102) u106 106),Z5783,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2659,Z6955,Z2659,Z2659⟩,⟨Z3617,Z7661,Z3617,Z3617⟩⟩,⟨⟨Z1101,(R (R Z5321 u86 86) u106 106),Z1101,Z1101⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,⟨Z2827,(R Z7184 u16 16),Z2827,Z2827⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1161 23),(R Z5376 u106 106),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2066,(R Z6040 u16 16),Z2066,Z2066⟩,⟨Z2867,(R Z7228 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R Z4356 u86 86),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1353,(R (R Z5494 u86 86) u106 106),Z1353,Z1353⟩,⟨(R u45 Z2298 45),Z6520,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3073 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4648 u102 102),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1588 29),(R Z5687 u106 106),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2516 113),(R Z6819 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3399,(R Z7525 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R Z988 u87 87),Z5254,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1861,Z5812,Z1861,Z1861⟩,⟨(R u49 Z2693 49),(R Z6993 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3675,(R (R Z7711 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4196 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5431 u86 86),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6158,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7259 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4452,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1409 u92 92),Z5593,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),Z6618,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4688 u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5706,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2552 113),Z6905,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R (R Z7587 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z1008,Z5282,Z1008,Z1008⟩,⟨(R u45 Z1905 45),(R Z5833 u102 102),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2754,(R (R Z7035 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3735,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4232 u106 106),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5452 u86 86),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2224 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2973,(R Z7299 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z437 65),Z4506,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1430 12),Z5637,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6706 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3203,Z7428,Z3203,Z3203⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5196,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5768 u106 106),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2626,(R Z6929 u16 16),Z2626,Z2626⟩,⟨Z3574,Z7635,Z3574,Z3574⟩⟩,⟨⟨Z1042,Z5303,Z1042,Z1042⟩,⟨Z1967,(R Z5855 u106 106),Z1967,Z1967⟩,⟨(R u23 Z2796 23),(R Z7134 u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4324 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,(R Z5478 u86 86),Z1315,Z1315⟩,⟨Z2242,(R Z6366 u30 30),Z2242,Z2242⟩,⟨(R u43 Z3011 43),(R Z7328 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4584,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1572,Z5665,Z1572,Z1572⟩,⟨(R Z2484 u128 128),(R Z6748 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3260 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z924,(R Z5219 u86 86),Z924,Z924⟩,⟨(R u43 Z1793 43),Z5788,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2664,(R Z6962 u30 30),Z2664,Z2664⟩,⟨Z3632,(R (R Z7666 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z1108,(R Z5326 u86 86),Z1108,Z1108⟩,⟨Z2049,Z5953,Z2049,Z2049⟩,⟨(R Z2836 u87 87),Z7190,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1166 23),(R Z5384 u106 106),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2080,(R Z6064 u92 92),Z2080,Z2080⟩,⟨Z2873,(R (R Z7237 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z304 8),(R Z4361 u86 86),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1357 u92 92),(R (R Z5498 u86 86) u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2307 45),(R Z6550 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3099 u128 128),(R (R Z7368 u16 16) u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4664,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u23 Z1592 23),(R Z5694 u106 106),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2521 113),Z6831,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,(R (R Z7545 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z994,Z5268,Z994,Z994⟩,⟨Z1879,(R Z5818 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z7003 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3684,(R (R Z7733 u30 30) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4213,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1215 8),(R Z5438 u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2177,(R Z6198 u30 30),Z2177,Z2177⟩,⟨Z2949,Z7268,Z2949,Z2949⟩⟩,⟨⟨(R u8 Z360 8),Z4462,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1414,Z5597,Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z6638,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3139 109),Z7405,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z756,Z4700,Z756,Z756⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5756,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),Z6911,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z1019,(R Z5288 u102 102),Z1019,Z1019⟩,⟨Z1944,(R Z5837 u102 102),Z1944,Z1944⟩,⟨Z2771,(R Z7054 u16 16),Z2771,Z2771⟩,⟨Z3756,Z7813,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4246,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1267 29),(R Z5466 u86 86),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2228 107),Z6302,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2985,(R Z7307 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4558 u102 102),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1435,(R Z5641 u106 106),Z1435,Z1435⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6719,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3207 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5205,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,(R Z5775 u106 106),Z1731,Z1731⟩,⟨Z2645,Z6935,Z2645,Z2645⟩,⟨Z3586,(R (R Z7643 u30 30) u92 92),Z3586,Z3586⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z5308,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2017,(R Z5859 u106 106),Z2017,Z2017⟩,⟨Z2804,(R (R Z7162 u64 64) u128 128),Z2804,Z2804⟩,Z3810⟩⟩,⟨⟨⟨Z244,(R Z4336 u86 86),Z244,Z244⟩,⟨Z1322,(R (R (R Z5482 u86 86) u102 102) u106 106),Z1322,Z1322⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6398 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3028 107),(R (R Z7334 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4600 u106 106),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u29 Z1576 29),Z5669,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2503 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3317,Z7484,Z3317,Z3317⟩⟩,⟨⟨Z933,Z5237,Z933,Z933⟩,⟨(R u107 Z1818 107),(R Z5795 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,(R (R Z6970 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3639,(R (R Z7684 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R Z1120 u30 30),Z5347,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R u8 Z2053 8),Z5982,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2840,Z7200,Z2840,Z2840⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27347 ok27347)
