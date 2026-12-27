import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s26065 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1491011) (lf 90117) (lf 90117)) (node (lf 1044928033423917192) (lf 864777994974527518) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1826967) (lf 1540179) (lf 1826967) (lf 1826967)) (node (lf 16712106216) (lf 12617809956) (lf 16712106216) (lf 16712106216))) (node (node (lf 900812294652502148) (lf 711652306021744664) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702859460757) (lf 136347495530540) (lf 134702859460757) (lf 134702859460757)) (node (lf 1876131) (lf 738667308461096972) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 104466221613112) (lf 3522841) (lf 3522841))) (node (node (lf 12147957909) (lf 9371873814539030609944) (lf 12147957909) (lf 12147957909)) (node (lf 106115691323553) (lf 864790089602433076) (lf 106115691323553) (lf 106115691323553)) (node (lf 9150666052579048063144) (lf 1098966279941685268) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391835)) (node (node (lf 123158188531870) (lf 927847081589604380) (lf 123158188531870) (lf 123158188531870)) (node (lf 100949364644900102929432590) (lf 1135017065582264392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 103365905481776) (lf 132507192074449) (lf 132507192074449)) (lf 1008913529116033048))) (node (node (node (lf 1597587) (lf 1080971125033140276) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9298275992726942973982) (lf 26941055082509) (lf 26941055082509)) (node (lf 1007691) (lf 738678308946083848) (lf 1007691) (lf 1007691)) (node (lf 1711436586065690716) (lf 846773498377797674) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1946263557) (lf 92369177608216) (lf 1946263557) (lf 1946263557)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693605) (lf 846773496364531724) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 15973449838) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 900806791724777500) (lf 1253401) (lf 1253401)) (node (lf 11953940561512599404548) (lf 9150666023434607001652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15772246187) (lf 792714902036152340) (lf 15772246187) (lf 15772246187)) (lf 3309929)) (node (node (lf 1026919682362613922) (lf 1117005965339246620) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 62127843434573) (lf 8855446074954330406990) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867109) (lf 129754989854828) (lf 68727597867109) (lf 68727597867109)) (lf 123158389325852))) (node (node (node (lf 10000375941) (lf 1116999922857476160) (lf 10000375941) (lf 10000375941)) (node (lf 12886352040) (lf 1008906383364194344) (lf 12886352040) (lf 12886352040)) (node (lf 6510321693) (lf 855758700152291336) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 129753781469226) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 927828394254614662) (lf 123155503644696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1414197356559417370) (lf 138551351017536) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 16040927463) (lf 1062952875548573708) (lf 16040927463) (lf 16040927463)) (lf 3391803)) (node (node (lf 2080612379) (lf 360476) (lf 2080612379) (lf 2080612379)) (node (lf 99135754527527676485877768) (lf 1117005969500340302) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 138554573168868) (lf 104463537258516) (lf 138554573168868) (lf 138554573168868)) (lf 3449251)) (node (node (lf 26940786663461) (lf 100066161688606) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573321) (lf 1004407179904008204) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114357) (lf 91270471270436) (lf 16712114357) (lf 16712114357)) (lf 107212987531294))) (node (node (node (lf 11208417415) (lf 138551552344140) (lf 11208417415) (lf 11208417415)) (node (lf 29140480991253) (lf 15033172012) (lf 29140480991253) (lf 29140480991253)) (node (lf 12986944728738600517712) (lf 738678309214519308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 8707718983484380266544) (lf 3547567) (lf 3547567))) (node (node (lf 1225023082331226120) (lf 1080963976328511512) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 140200551833759) (lf 138553498501216) (lf 140200551833759) (lf 140200551833759)) (node (lf 108807751456828358694338600) (lf 846773496498749454) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408201)) (node (node (lf 105014166282395) (lf 16643981340) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302231115) (lf 1135012667535753280) (lf 5302231115) (lf 5302231115)) (node (lf 1144046262788374734) (lf 801732003874881574) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3473791)) (node (node (lf 31339370061833) (lf 7379508364282998194206) (lf 31339370061833) (lf 31339370061833)) (node (lf 16376168596) (lf 122606955462698) (lf 16376168596) (lf 16376168596)) (node (lf 17114783927) (lf 96768029491236) (lf 17114783927) (lf 17114783927)) (lf 12215148588)))) (node (node (node (node (lf 1138821) (lf 13423370312) (lf 1138821) (lf 1138821)) (node (lf 10994736873683535806474) (lf 9298023791147809767454) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 135254830006422) (lf 1062972121565462608) (lf 135254830006422) (lf 135254830006422)) (node (lf 1024123) (lf 114360215797796) (lf 1024123) (lf 1024123))) (node (node (lf 9597722763) (lf 100065758904344) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675319574676) (lf 1080987063388209196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990891) (lf 9002749775282748817420) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 1062953972912341048) (lf 3473693) (lf 3473693))) (node (node (lf 2080579607) (lf 9371954879332323426328) (lf 2080579607) (lf 2080579607)) (node (lf 106115624304800) (lf 900818886621462580) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449976939) (lf 6567779561946705330196) (lf 7449976939) (lf 7449976939)) (lf 3408225)) (node (node (lf 352291) (lf 1144019866924613660) (lf 352291) (lf 352291)) (node (lf 114912858267791) (lf 1008919572671742028) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789224625) (lf 11812470832) (lf 132506789224625) (lf 132506789224625)) (lf 1144021517937393688))) (node (node (node (lf 1409359877) (lf 109964250497096) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 12215189544) (lf 1450033) (lf 1450033)) (node (lf 1827037) (lf 87970057486344) (lf 1827037) (lf 1827037)) (node (lf 139105067180221) (lf 96768432144426) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 42334217805837) (lf 9371702677753190219800) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279119913) (lf 13825917006) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443580645) (lf 9002803818478277361676) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 129755123646526) (lf 3162411) (lf 3162411))) (node (node (lf 10330573011789929414664) (lf 1116979577059786780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 105565330702400) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 801722101290909716) (lf 68727060930637) (lf 68727060930637)) (lf 3285391)) (node (node (lf 1368103) (lf 1117024657037197340) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 9298276019115222040654) (lf 5436465225) (lf 5436465225)) (node (lf 13724936101522781798452) (lf 1062957274937262148) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 139651063988252))) (node (node (node (lf 13221666949) (lf 927851487487967304) (lf 13221666949) (lf 13221666949)) (node (lf 11289920812058490978322) (lf 1080956277062467624) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1843421) (lf 129751499767816) (lf 1843421) (lf 1843421)) (node (lf 140204578889919) (lf 9002812845468741419056) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1006739465) (lf 139648178307096) (lf 1006739465) (lf 1006739465)) (node (lf 138551351550132) (lf 138551887888456) (lf 138551351550132) (lf 138551351550132)) (node (lf 16040911047) (lf 104463000387596) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 10671579275) (lf 113254932512796) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035271) (lf 1117015865104990304) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574799) (lf 747687708834709540) (lf 69826572574799) (lf 69826572574799)) (lf 3219847)) (node (node (lf 31339370061863) (lf 1116979577059901470) (lf 31339370061863) (lf 31339370061863)) (node (lf 123159329751240) (lf 122606285078542) (lf 123159329751240) (lf 123159329751240)) (node (lf 9298276040563618513076) (lf 846770199440212004) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1080971123556745246))) (node (node (node (lf 1677795333) (lf 1080987068958376032) (lf 1677795333) (lf 1677795333)) (node (lf 64325255864357) (lf 17046683692) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709890896033) (lf 801728703997820940) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 129754184122416) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 864774696439644184) (lf 10403094675) (lf 10403094675)) (node (lf 139650863194270) (lf 139654083887216) (lf 139650863194270) (lf 139650863194270)) (node (lf 136904835915977) (lf 936852086116188174) (lf 136904835915977) (lf 136904835915977)) (lf 3244363)) (node (node (lf 8191075032088930599054) (lf 864790088797028380) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1053955576127045770) (lf 9298086860234290741312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946281) (lf 11141382182) (lf 62129856946281) (lf 62129856946281)) (lf 136352529055779)) (node (node (lf 97318121824421) (lf 9150395795362336374814) (lf 97318121824421) (lf 97318121824421)) (node (lf 974937) (lf 1004400585250062384) (lf 974937) (lf 974937)) (node (lf 66528440295481) (lf 8707664933691781955620) (lf 66528440295481) (lf 66528440295481)) (lf 13086851116)))) (node (node (node (node (lf 1138823) (lf 16107724912) (lf 1138823) (lf 1138823)) (node (lf 128654337392778) (lf 1134993975838081054) (lf 128654337392778) (lf 128654337392778)) (node (lf 8120901705) (lf 720652915320127496) (lf 8120901705) (lf 8120901705)) (node (lf 16980599019) (lf 792724797640802342) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403045515) (lf 1080947480969052184) (lf 10403045515) (lf 10403045515)) (node (lf 105015642742935) (lf 12215287860) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990819) (lf 765688906225369100) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 15838576696) (lf 3408159) (lf 3408159))) (node (node (lf 10268893319) (lf 9372062965723380514840) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 1116991671688069172) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 8707601874500905631764) (lf 16040960235) (lf 16040960235)) (lf 3514795)) (node (node (lf 1400995) (lf 1144024264971190300) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 1080987063388209228) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 12617777208) (lf 7852679219) (lf 7852679219)) (lf 1597468))) (node (node (node (lf 2483134469) (lf 123157517459552) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 138549740404776) (lf 62126769446957) (lf 62126769446957)) (node (lf 2056415) (lf 10738532360) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 1062942977796014122) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 9463480452) (lf 83567984345112) (lf 9463480452) (lf 9463480452)) (node (lf 66524816023577) (lf 16912924796) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676933) (lf 8707664920497642422284) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 88520954929301) (lf 810740295393411100) (lf 88520954929301) (lf 88520954929301)) (node (lf 15503843527) (lf 1135012671428460608) (lf 15503843527) (lf 15503843527)) (node (lf 110016382146554406048989228) (lf 97866467393556) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178869)) (node (node (lf 100616656707719) (lf 1144050653250650140) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750395977) (lf 9372081032898448162936) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641320629) (lf 1062977066146562152) (lf 136905641320629) (lf 136905641320629)) (lf 810737553727979550))) (node (node (node (lf 2617319431) (lf 1135017070347386952) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177462849698) (lf 9372026945722454507560) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 778319) (lf 720657313635139596) (lf 778319) (lf 778319)) (node (lf 1148555359906676926) (lf 1044931877552980016) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5435940873) (lf 810731500911099928) (lf 5435940873) (lf 5435940873)) (node (lf 1564735) (lf 16643981388) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (lf 3522881)) (node (node (lf 1279072873654468628) (lf 12080021532) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128106595131529) (lf 1135043457754038392) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192090831) (lf 90170691354660) (lf 132507192090831) (lf 132507192090831)) (lf 3441021)) (node (node (lf 57728185999399) (lf 10603823134) (lf 57728185999399) (lf 57728185999399)) (node (lf 131956429430984) (lf 122606553661476) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523800679) (lf 93469494558756) (lf 8523800679) (lf 8523800679)) (lf 1144021518340046878))) (node (node (node (lf 40134926082057) (lf 1117024659922944112) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915996995749) (lf 12214435884) (lf 103915996995749) (lf 103915996995749)) (node (lf 843877) (lf 882793497290637324) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 11945836594) (lf 3522833) (lf 3522833))) (node (node (lf 1220629) (lf 900803493458673688) (lf 1220629) (lf 1220629)) (node (lf 35738356228145) (lf 864791196093382708) (lf 35738356228145) (lf 35738356228145)) (node (lf 132506789388457) (lf 130851414065166) (lf 132506789388457) (lf 132506789388457)) (lf 3490125)) (node (node (lf 8191210140077751713934) (lf 1116991671687872540) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100344237589254090412032012) (lf 9298239982621621616704) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722695761) (lf 103365502828586) (lf 62129722695761) (lf 62129722695761)) (lf 10939990040)) (node (node (lf 128104984289447) (lf 900819991636017182) (lf 128104984289447) (lf 128104984289447)) (node (lf 679959) (lf 14966718512) (lf 679959) (lf 679959)) (node (lf 13872496543863466033208) (lf 855774093315080228) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 136350381572140)))) (node (node (node (node (lf 1204363) (lf 16913031292) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 9150593953745941037086) (lf 59926672416811) (lf 59926672416811)) (node (lf 1007709) (lf 76974940848136) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 11140530214) (lf 2072701) (lf 2072701))) (node (node (lf 13624500363) (lf 86871619387416) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220161174) (lf 123157382692916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047258181) (lf 9002776796880513089548) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 13154877508) (lf 3522847) (lf 3522847))) (node (node (lf 10671546503) (lf 10603446300) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 9371873829932193398836) (lf 1663171) (lf 1663171)) (node (lf 16846282987) (lf 765693304271880212) (lf 16846282987) (lf 16846282987)) (lf 3342691)) (node (node (lf 88255274378863047984037892) (lf 136347495530524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092016033906830) (lf 1144046255204073548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035163149394098) (lf 134151156957240) (lf 1126035163149394098) (lf 1126035163149394098)) (lf 105564055535644))) (node (node (node (lf 9463472261) (lf 139650191876222) (lf 9463472261) (lf 9463472261)) (node (lf 7583703081) (lf 8264952085320225423400) (lf 7583703081) (lf 7583703081)) (node (lf 1126021967398912154) (lf 846770197561163784) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 1139544861982818492) (lf 12617859114) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 5301854223) (lf 12215058456) (lf 5301854223) (lf 5301854223)) (node (lf 4228276251) (lf 113262583201856) (lf 4228276251) (lf 4228276251)) (node (lf 15369543845) (lf 1044912086343680012) (lf 15369543845) (lf 15369543845)) (lf 3309875)) (node (node (lf 84122707067016) (lf 1008898681950502940) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729259970569) (lf 123157516910668) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399416036) (lf 9932570644) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3252619)) (node (node (lf 1035920284480454790) (lf 819747501761691678) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965261) (lf 87970326142988) (lf 7583965261) (lf 7583965261)) (node (lf 16980582645) (lf 16375873652) (lf 16980582645) (lf 16980582645)) (lf 100066161877022))) (node (node (node (lf 11208302727) (lf 131954482479180) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 12885426220) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 666609714423037964) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 936852088397889584) (lf 3252619) (lf 3252619))) (node (node (lf 5436219405) (lf 9371756720948718764056) (lf 5436219405) (lf 5436219405)) (node (lf 8523341855) (lf 136353267253326) (lf 8523341855) (lf 8523341855)) (node (lf 66527500509225) (lf 738678309348737038) (lf 66527500509225) (lf 66527500509225)) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 622620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044945627757707400) (lf 7600959383852160712768) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452495) (lf 1098968479770247204) (lf 140203773452495) (lf 140203773452495)) (lf 3359103)) (node (node (lf 57727649128485) (lf 138549069316126) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443285653) (lf 103365099544612) (lf 16443285653) (lf 16443285653)) (node (lf 16712130743) (lf 7010555471708161441828) (lf 16712130743) (lf 16712130743)) (lf 1144006675268616232))) (node (node (node (lf 756688309476966532) (lf 1144046259834699888) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 134702322573477) (lf 139650191573036) (lf 134702322573477) (lf 134702322573477)) (node (lf 1892581) (lf 10738565132) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 127555295051826) (lf 3408153) (lf 3408153))) (node (node (lf 10182836931262867980292) (lf 1116976278525280280) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441187619047669808) (lf 1116992775226589236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 136905372803241) (lf 792721505279934484) (lf 136905372803241) (lf 136905372803241)) (lf 3457359)) (node (node (lf 123708011454617) (lf 136351656640540) (lf 123708011454617) (lf 123708011454617)) (node (lf 61028331806735) (lf 9372081002112122585152) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488242360368) (lf 1098971778305130538) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 878307490654584856)) (node (node (lf 128104447385737) (lf 1080963976731164702) (lf 128104447385737) (lf 128104447385737)) (node (lf 974871) (lf 12617146424) (lf 974871) (lf 974871)) (node (lf 136905708437736) (lf 11006312484) (lf 136905708437736) (lf 136905708437736)) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 1597622) (lf 155655) (lf 155655)) (node (lf 1044931881915957384) (lf 7600923336363444011038) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 2023623) (lf 1827004) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 8707718976887310499876) (lf 2056315) (lf 2056315))) (node (node (lf 1006739467) (lf 756688302966538264) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 139646433067052) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925351) (lf 846766899294666764) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 129754989428792) (lf 3375389) (lf 3375389))) (node (node (lf 12147925125) (lf 8855446045267516456984) (lf 12147925125) (lf 12147925125)) (node (lf 106115557105825) (lf 7600923348458071916596) (lf 106115557105825) (lf 106115557105825)) (node (lf 8855486620552901755048) (lf 10738630676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490139)) (node (node (lf 123158188531864) (lf 1080969471201902620) (lf 123158188531864) (lf 123158188531864)) (node (lf 100949364644899552838074382) (lf 8855365006862502707272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507191877809) (lf 1044931881311469616) (lf 132507191877809) (lf 132507191877809)) (lf 1080971123154092056))) (node (node (node (lf 7158066364012550996100) (lf 1144021519816441908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 9372062969021915398174) (lf 59926672416805) (lf 59926672416805)) (node (lf 614427) (lf 747685508200841224) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 7010555475006696325162) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3020136461) (lf 6641584554839210524696) (lf 3020136461) (lf 3020136461)) (node (lf 35737953542169) (lf 12886392896) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 7010555458514021908492) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 16376103028) (lf 3211559) (lf 3211559))) (node (node (lf 31337759301641) (lf 86866519113756) (lf 31337759301641) (lf 31337759301641)) (node (lf 15369576645) (lf 9372026952319524274228) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 8707655917696434176020) (lf 1941613) (lf 1941613)) (lf 3342697)) (node (node (lf 1026913085091496068) (lf 1135020364117164060) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465229) (lf 9150666037728258162766) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 134153036365940) (lf 68727597867061) (lf 68727597867061)) (lf 131954482479132))) (node (node (node (lf 11074117765) (lf 1135012670153392192) (lf 11074117765) (lf 11074117765)) (node (lf 16107577512) (lf 1144014372185554984) (lf 16107577512) (lf 16107577512)) (node (lf 8389369933) (lf 9127264264) (lf 8389369933) (lf 8389369933)) (node (lf 14093884494345342271550) (lf 134151828045866) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 113259295359110) (lf 131951596797976) (lf 113259295359110) (lf 113259295359110)) (node (lf 11585104751532353863706) (lf 139650862661696) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16577798375) (lf 12617613324) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 237595) (lf 98959536521244) (lf 237595) (lf 237595)) (node (lf 99135754527527676485861384) (lf 1135020368009855054) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 9003074038853966594068) (lf 1957999) (lf 1957999)) (lf 3506553)) (node (node (lf 31338833174565) (lf 86866519228446) (lf 31338833174565) (lf 31338833174565)) (node (lf 132505178595529) (lf 882782498349154316) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980549861) (lf 6494019616045590200356) (lf 16980549861) (lf 16980549861)) (lf 1008895937332641822))) (node (node (node (lf 13356032135) (lf 139651063988300) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 16107044908) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585320401457348696) (lf 747685508469276684) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178761) (lf 104465416306736) (lf 3178761) (lf 3178761))) (node (node (lf 1225023082331209736) (lf 1116992773347541016) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 105565935550622) (lf 139653010145376) (lf 105565935550622) (lf 105565935550622)) (node (lf 108807751488355205487591464) (lf 7010555459613533536270) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424585)) (node (node (lf 88521357582479) (lf 16912449564) (lf 88521357582479) (lf 88521357582479)) (node (lf 99740291179273090748661770) (lf 1144019866924712000) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144046262788341966) (lf 91270202982438) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506559)) (node (node (lf 57728186064937) (lf 810734799445983262) (lf 57728186064937) (lf 57728186064937)) (node (lf 134155184144532) (lf 1004407181917274154) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781943) (lf 801730897383931940) (lf 16577781943) (lf 16577781943)) (lf 13087719468)))) (node (node (node (node (lf 1204357) (lf 1597516) (lf 1204357) (lf 1204357)) (node (lf 11476942986) (lf 9371810767442782191646) (lf 11476942986) (lf 11476942986)) (node (lf 6510288969) (lf 1071979320820219984) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 9003074047650059616292) (lf 1040507) (lf 1040507))) (node (node (lf 10403029131) (lf 900803493189877784) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319459988) (lf 1117024657037197356) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 12751192120) (lf 3490077) (lf 3490077))) (node (node (lf 2080563219) (lf 9150666008041444212760) (lf 2080563219) (lf 2080563219)) (node (lf 106115624206496) (lf 9298059832039456702516) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315742795) (lf 738671706507608084) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 417827) (lf 109956263641116) (lf 417827) (lf 417827)) (node (lf 131405666967695) (lf 1080977167783411788) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919587504) (lf 103366039699506) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 107212987154460))) (node (node (node (lf 2483101701) (lf 12215148620) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605737) (lf 109962437656616) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810635) (lf 1044923083607834632) (lf 1810635) (lf 1810635)) (node (lf 139104664527037) (lf 846774597889441834) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9463480452) (lf 10200907800) (lf 9463480452) (lf 9463480452)) (node (lf 66524279119897) (lf 15033876576) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638241477) (lf 96766418878476) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 129756331606096) (lf 3195179) (lf 3195179))) (node (node (lf 10330573028832560988180) (lf 1134993975837704220) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 5302198343) (lf 927847088569040960) (lf 5302198343) (lf 5302198343)) (node (lf 68727060930605) (lf 7010564470111323176980) (lf 68727060930605) (lf 68727060930605)) (lf 3375473)) (node (node (lf 1324080283297005574) (lf 1135039055815114780) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 62128917192783) (lf 9372062995410194464846) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250566708) (lf 13154648132) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 107212987269150))) (node (node (node (lf 13221798021) (lf 1008916280780783688) (lf 13221798021) (lf 13221798021)) (node (lf 100617462112403) (lf 1116985074618302504) (lf 100617462112403) (lf 100617462112403)) (node (lf 16980386013) (lf 846754804666581004) (lf 16980386013) (lf 16980386013)) (node (lf 140204578824383) (lf 97868346441776) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3288457229) (lf 819754098428903448) (lf 3288457229) (lf 3288457229)) (node (lf 16913006781) (lf 139651399532616) (lf 16913006781) (lf 16913006781)) (node (lf 16040911015) (lf 8707800028486463782924) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 86871821664394) (lf 131948911886364) (lf 86871821664394) (lf 86871821664394)) (node (lf 114912455614601) (lf 1135030263614505056) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 765702107344224292) (lf 69826438324303) (lf 69826438324303)) (lf 3375485)) (node (node (lf 26940786663433) (lf 98966650126366) (lf 26940786663433) (lf 26940786663433)) (node (lf 131955422773448) (lf 1004417075643023374) (lf 131955422773448) (lf 131955422773448)) (node (lf 2023543) (lf 7010528450110397169700) (lf 2023543) (lf 2023543)) (lf 1116999920575774750))) (node (node (node (lf 2751668233) (lf 1117015865977405536) (lf 2751668233) (lf 2751668233)) (node (lf 64325255864341) (lf 1008905279020367916) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709958095056) (lf 87970325921804) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375377) (lf 134152230699056) (lf 3375377) (lf 3375377))) (node (node (lf 12013707411) (lf 7600923333064909127704) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656606) (lf 138555109113976) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 136904835915945) (lf 12617629710) (lf 136904835915945) (lf 136904835915945)) (lf 3375437)) (node (node (lf 8191210140627843104918) (lf 900818886352863260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 59928551710733) (lf 9371873836529263165504) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946225) (lf 792727003643379754) (lf 62129856946225) (lf 62129856946225)) (lf 107212584484888)) (node (node (lf 92919941079177) (lf 9297969747952281223198) (lf 92919941079177) (lf 92919941079177)) (node (lf 729111) (lf 122607358115888) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 9002812838871671652388) (lf 66528306077753) (lf 66528306077753)) (lf 123156241842220)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (node (lf 128654337392778) (lf 8855364983772758523934) (lf 128654337392778) (lf 128654337392778)) (node (lf 5973286937) (lf 6051162634893771505672) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 8560081975002093977638) (lf 17114816755) (lf 17114816755))) (node (node (lf 11476787339) (lf 1116976278524887064) (lf 11476787339) (lf 11476787339)) (node (lf 135802505322663) (lf 105565196386356) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929278100447367282850) (lf 846770197829599244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 16375513144) (lf 3440927) (lf 3440927))) (node (node (lf 12282175639) (lf 9372080980121890029592) (lf 12282175639) (lf 12282175639)) (node (lf 614467) (lf 1144013269854945332) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 9002749779680795328532) (lf 16846266603) (lf 16846266603)) (lf 3539297)) (node (node (lf 1466531) (lf 113254932774940) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297862) (lf 1135030259721961548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 104464342564920) (lf 16443662515) (lf 16443662515)) (lf 107214463729692))) (node (node (node (lf 4630618117) (lf 123158390030432) (lf 4630618117) (lf 4630618117)) (node (lf 7583703085) (lf 139649252048936) (lf 7583703085) (lf 7583703085)) (node (lf 2056395) (lf 846766899026231304) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703804) (lf 1098971775351849002) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1155204) (lf 1008889885857513496) (lf 1155204) (lf 1155204)) (node (lf 66524279021593) (lf 17047142526) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906676901) (lf 9002812825677532119052) (lf 15906676901) (lf 15906676901)) (lf 3244337)) (node (node (lf 88520954912905) (lf 100066832744476) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893165191) (lf 1117002670965456968) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091627) (lf 103364025581588) (lf 139104396091627) (lf 139104396091627)) (lf 3195253)) (node (node (lf 127005875314855) (lf 1144052852273938460) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436448841) (lf 630578720192692232) (lf 5436448841) (lf 5436448841)) (node (lf 16980549875) (lf 15570567272) (lf 16980549875) (lf 16980549875)) (lf 878300893987373086))) (node (node (node (lf 2617368583) (lf 1144024269602144328) (lf 2617368583) (lf 2617368583)) (node (lf 8929043885775664726162) (lf 9372062974519473537064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1040479) (lf 6051198665889813790732) (lf 1040479) (lf 1040479)) (node (lf 1148553160883421374) (lf 1062946276330897456) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5436219407) (lf 7600869289869380583448) (lf 5436219407) (lf 5436219407)) (node (lf 4362592287) (lf 16912449612) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642313) (lf 129751768203276) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 1279072873654468620) (lf 1490972) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128107132035209) (lf 1144050657008795768) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203907735783) (lf 103365100175396) (lf 140203907735783) (lf 140203907735783)) (lf 3473789)) (node (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 680003) (lf 1310803) (lf 680003) (lf 680003)) (node (lf 16712130803) (lf 6567833613938326896676) (lf 16712130803) (lf 16712130803)) (lf 107214598897704))) (node (node (node (lf 79791760605869319544422404) (lf 1117024662070427760) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915996995733) (lf 123157516910636) (lf 103915996995733) (lf 103915996995733)) (node (lf 876647) (lf 1044923083876270092) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 855787295239290930) (lf 3277077) (lf 3277077))) (node (node (lf 15944596496403) (lf 9150485864056349065240) (lf 15944596496403) (lf 15944596496403)) (node (lf 1441187619047669808) (lf 100067638345780) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 136904835899593) (lf 738678309751390228) (lf 136904835899593) (lf 136904835899593)) (lf 3359055)) (node (node (lf 106113677910169) (lf 1144013269854748700) (lf 106113677910169) (lf 106113677910169)) (node (lf 100344827939109294114947084) (lf 9372026958916594040896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695729) (lf 882798996190953514) (lf 62129722695729) (lf 62129722695729)) (lf 13087473688)) (node (node (lf 128104447402121) (lf 100066161950750) (lf 128104447402121) (lf 128104447402121)) (node (lf 778263) (lf 103366039068722) (lf 778263) (lf 778263)) (node (lf 113643491687329514818043960) (lf 1044925280483213348) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 136352529055788)))) (node (node (node (node (lf 1335435) (lf 17047249022) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 9150666011339979096094) (lf 24741897609229) (lf 24741897609229)) (node (lf 761883) (lf 720654014831771656) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 12617826342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7453250302387237781643) (lf 6641539518842936737816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107986125593821334) (lf 131953475846196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047258149) (lf 93467883945996) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 13960183888) (lf 3178789) (lf 3178789))) (node (node (lf 12282224791) (lf 810734797835190300) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 8707628896098669903892) (lf 16040943819) (lf 16040943819)) (lf 3359079)) (node (node (lf 88255274414894044026257412) (lf 138546787221532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712209) (lf 1135043453861691468) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1310776) (lf 2007157) (lf 2007157)) (lf 107215269134364))) (node (node (node (lf 10000343173) (lf 139651064447102) (lf 10000343173) (lf 10000343173)) (node (lf 7583834161) (lf 9150395800859894513704) (lf 7583834161) (lf 7583834161)) (node (lf 1810525) (lf 846773496096096264) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 8707718980185845383210) (lf 2089087) (lf 2089087))) (node (node (lf 113810124955787) (lf 105563317338136) (lf 113810124955787) (lf 113810124955787)) (node (lf 8254906419) (lf 123158187999296) (lf 8254906419) (lf 8254906419)) (node (lf 7047274535) (lf 1062926485121597452) (lf 7047274535) (lf 7047274535)) (lf 3424565)) (node (node (lf 87971199107208) (lf 1116985074618007580) (lf 87971199107208) (lf 87971199107208)) (node (lf 99135754527527676485877828) (lf 136351656640588) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131957302051044) (lf 855787293226024980) (lf 131957302051044) (lf 131957302051044)) (lf 3375481)) (node (node (lf 8486322021408760414342) (lf 9150341752166807830558) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223433) (lf 122606285062156) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028021) (lf 6494001601647080685604) (lf 139104933028021) (lf 139104933028021)) (lf 107214598815774))) (node (node (node (lf 13355786375) (lf 136350381572172) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 13422362668) (lf 31339638579237) (lf 31339638579237)) (node (lf 2089183) (lf 8707529812508821061644) (lf 2089183) (lf 2089183)) (node (lf 3318163) (lf 1044938479454978096) (lf 3318163) (lf 3318163))) (node (node (lf 5436219401) (lf 100065759297560) (lf 5436219401) (lf 5436219401)) (node (lf 106115691372703) (lf 138552290541646) (lf 106115691372703) (lf 106115691372703)) (node (lf 108807751488355205487820872) (lf 747685508603494414) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 13825064988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1044949476249747592) (lf 8855337980866691924032) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9372026984762366017742) (lf 11007164452) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3383707)) (node (node (lf 31338833158153) (lf 139648580960286) (lf 31338833158153) (lf 31338833158153)) (node (lf 16376365252) (lf 1004407181514620964) (lf 16376365252) (lf 16376365252)) (node (lf 17114783987) (lf 8560081973902582349860) (lf 17114783987) (lf 17114783987)) (lf 1144021519011135528))) (node (node (node (lf 900803497552822404) (lf 1135043458626453624) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702322573461) (lf 109956263641132) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925349) (lf 6272631652368769122316) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 9003074055346641010738) (lf 3424537) (lf 3424537))) (node (node (lf 10268876947) (lf 1134990677303197720) (lf 10268876947) (lf 10268876947)) (node (lf 175926222979120) (lf 1135007173736103988) (lf 175926222979120) (lf 175926222979120)) (node (lf 132506789159081) (lf 87970862792724) (lf 132506789159081) (lf 132506789159081)) (lf 3539279)) (node (node (lf 105563922088088) (lf 139650191573020) (lf 105563922088088) (lf 105563922088088)) (node (lf 100949364644900102929465414) (lf 927851479636213832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107241) (lf 11409817642) (lf 132507192107241) (lf 132507192107241)) (lf 900827138058944536)) (node (node (lf 128104984289417) (lf 1116992773750194206) (lf 128104984289417) (lf 128104984289417)) (node (lf 103367511432038938879508502) (lf 129757338239032) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712122612) (lf 855787294299766820) (lf 16712122612) (lf 16712122612)) (lf 13087703092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12886237248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915941000) (lf 8855301933377975222302) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1630359) (lf 1062972120357503038) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 9002866882067200196644) (lf 8523849851) (lf 8523849851))) (node (node (lf 2885787659) (lf 83565836730392) (lf 2885787659) (lf 2885787659)) (node (lf 846776247694688404) (lf 1008919572671741996) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990887) (lf 7010501415318493364236) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 134153036005432) (lf 3391773) (lf 3391773))) (node (node (lf 810731505810817156) (lf 9150593950447406153752) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 869299194305052832) (lf 8265006135112823734324) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9150666052579047833768) (lf 6272631656766815633428) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3318163)) (node (node (lf 303139) (lf 1116998268757737500) (lf 303139) (lf 303139)) (node (lf 131405666967755) (lf 9298276015816687157320) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057856689) (lf 1062946279820984368) (lf 132507057856689) (lf 132507057856689)) (lf 1116999920173121560))) (node (node (node (lf 1089541) (lf 105565331415104) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 11274649640) (lf 59926672416781) (lf 59926672416781)) (node (lf 1007643) (lf 765699906710355976) (lf 1007643) (lf 1007643)) (node (lf 1711436585663037532) (lf 8707655929791062081578) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5167620109) (lf 7379454317788934766616) (lf 5167620109) (lf 5167620109)) (node (lf 66524816023605) (lf 13423263816) (lf 66524816023605) (lf 66524816023605)) (node (lf 6778560549) (lf 8560081960708442816524) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 114361960628286) (lf 3227943) (lf 3227943))) (node (node (lf 31337759285257) (lf 927828389891653660) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490495621) (lf 9372080995515052818484) (lf 13490495621) (lf 13490495621)) (node (lf 68727060930667) (lf 9002803822876323872788) (lf 68727060930667) (lf 68727060930667)) (lf 3178861)) (node (node (lf 8412526037914533249156) (lf 1144027563506122780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412361) (lf 9298239990318203011150) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187077582389300) (lf 1540256) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 136352529055772))) (node (node (node (lf 13221601413) (lf 1135014321366990912) (lf 13221601413) (lf 13221601413)) (node (lf 16107700401) (lf 900812289551695912) (lf 16107700401) (lf 16107700401)) (node (lf 6241755165) (lf 12617580552) (lf 6241755165) (lf 6241755165)) (node (lf 115457101795695841518534718) (lf 801737494453698608) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 113260302033034) (lf 136349643374616) (lf 113260302033034) (lf 113260302033034)) (node (lf 139101174472885) (lf 131954818023496) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257863) (lf 8707718963693170966540) (lf 15638257863) (lf 15638257863)) (lf 3522875)) (node (node (lf 253979) (lf 12214173724) (lf 253979) (lf 253979)) (node (lf 128106595147973) (lf 1144027567264612430) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574827) (lf 129752305074196) (lf 69826572574827) (lf 69826572574827)) (lf 3539321)) (node (node (lf 22542605918217) (lf 1008893184392396830) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353743) (lf 1062926485121818636) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980549813) (lf 6567806592340562624548) (lf 16980549813) (lf 16980549813)) (lf 1008913529518686238))) (node (node (node (lf 1122313) (lf 1008919579315667022) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 16643981356) (lf 64324987412501) (lf 64324987412501)) (node (lf 1585320401457348688) (lf 765699906978791436) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 127555160834096) (lf 3211529) (lf 3211529))) (node (node (lf 3422724115) (lf 1135007171857055768) (lf 3422724115) (lf 3422724115)) (node (lf 139650863194294) (lf 136355548954736) (lf 139650863194294) (lf 139650863194294)) (node (lf 108807751488355205353373736) (lf 96766553096206) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3457353)) (node (node (lf 105014166282391) (lf 17046683676) (lf 105014166282391) (lf 105014166282391)) (node (lf 15772278987) (lf 8855365002464456196160) (lf 15772278987) (lf 15772278987)) (node (lf 1144045712696983758) (lf 1062940782262845478) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539327)) (node (node (lf 57727649128457) (lf 8264952079822667284510) (lf 57727649128457) (lf 57727649128457)) (node (lf 729171) (lf 1099000916034355242) (lf 729171) (lf 729171)) (node (lf 9372063017957968363702) (lf 846774597486788644) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 109964249595948)))) (node (node (node (node (lf 1335429) (lf 13826023502) (lf 1335429) (lf 1335429)) (node (lf 15704875170) (lf 1080950779504328734) (lf 15704875170) (lf 15704875170)) (node (lf 8120967257) (lf 1071986468652433516) (lf 8120967257) (lf 8120967257)) (node (lf 17114833147) (lf 129753378816036) (lf 17114833147) (lf 17114833147))) (node (node (lf 11476770955) (lf 83567984214040) (lf 11476770955) (lf 11476770955)) (node (lf 105015642841255) (lf 1144046255204073516) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925283) (lf 6494019602851450667020) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 15570108472) (lf 3522845) (lf 3522845))) (node (node (lf 10268893331) (lf 9372026936926361485336) (lf 10268893331) (lf 10268893331)) (node (lf 106115489988768) (lf 9371846808334429126708) (lf 106115489988768) (lf 106115489988768)) (node (lf 7315742763) (lf 846766899831537684) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 1351843) (lf 927851479636181020) (lf 1351843) (lf 1351843)) (node (lf 131405532717255) (lf 1117005965339246668) (lf 131405532717255) (lf 131405532717255)) (node (lf 1085498367650955440) (lf 1062947379332612146) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 107213658325020))) (node (node (node (lf 4630585349) (lf 13087719500) (lf 4630585349) (lf 4630585349)) (node (lf 3288703017) (lf 11274911784) (lf 3288703017) (lf 3288703017)) (node (lf 2056413) (lf 1062937482117349384) (lf 2056413) (lf 2056413)) (node (lf 139104664395965) (lf 8707664936990316838954) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9463480452) (lf 810731499300421656) (lf 9463480452) (lf 9463480452)) (node (lf 35737953443865) (lf 16107618416) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638241445) (lf 801717703244398604) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 129757942218856) (lf 3244331) (lf 3244331))) (node (node (lf 10330573028832560988168) (lf 1144001175226662940) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13893181639) (lf 1008911881861857344) (lf 13893181639) (lf 13893181639)) (node (lf 62129722466349) (lf 8707664924895688933396) (lf 62129722466349) (lf 62129722466349)) (lf 3457393)) (node (node (lf 10847144904496058220550) (lf 1144046255204073500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510223439) (lf 9298276029010826690656) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028083) (lf 1071971071261786192) (lf 139104933028083) (lf 139104933028083)) (lf 10940039198))) (node (node (node (lf 7231862348606289805445) (lf 1117002671837872200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 133602945179827) (lf 1144006672785178664) (lf 133602945179827) (lf 133602945179827)) (node (lf 2072797) (lf 7010402336126691033100) (lf 2072797) (lf 2072797)) (node (lf 1148555360443678942) (lf 103365904629808) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5435940877) (lf 7084360455804573614104) (lf 5435940877) (lf 5435940877)) (node (lf 16912982196) (lf 15033172044) (lf 16912982196) (lf 16912982196)) (node (lf 16577781927) (lf 114358605185036) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 1279038238836817932) (lf 136347495268380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035269) (lf 1144037462869262432) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438291535) (lf 792723705108496420) (lf 69826438291535) (lf 69826438291535)) (lf 3391869)) (node (node (lf 57727649128487) (lf 12215107614) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429430990) (lf 1062972117136277518) (lf 131956429430990) (lf 131956429430990)) (node (lf 8523817079) (lf 8707628904894762926116) (lf 8523817079) (lf 8523817079)) (lf 1134996726899245086))) (node (node (node (lf 4899151881) (lf 1135030264486920288) (lf 4899151881) (lf 4899151881)) (node (lf 64324987297813) (lf 1116991671687872556) (lf 64324987297813) (lf 64324987297813)) (node (lf 1013431976714698912) (lf 103364831576076) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408145) (lf 1062947375842525234) (lf 3408145) (lf 3408145))) (node (node (lf 12013723795) (lf 9150449835259330035736) (lf 12013723795) (lf 12013723795)) (node (lf 139650796011678) (lf 139654620758136) (lf 139650796011678) (lf 139650796011678)) (node (lf 136905372803301) (lf 104463134605326) (lf 136905372803301) (lf 136905372803301)) (lf 3391821)) (node (node (lf 8191210140627843104910) (lf 927840484519739420) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928551661581) (lf 9371954901322555981888) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 801734202898137130) (lf 62129856913489) (lf 62129856913489)) (lf 878288798956634136)) (node (node (lf 128104447402149) (lf 9371756724247253647390) (lf 128104447402149) (lf 128104447402149)) (node (lf 680007) (lf 1004407182319927344) (lf 680007) (lf 680007)) (node (lf 13872496543863466164312) (lf 97867541135396) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 123158389325868)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 9298086841542593069086) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901657) (lf 630578718380752904) (lf 8120901657) (lf 8120901657)) (node (lf 17114816747) (lf 96768163708966) (lf 17114816747) (lf 17114816747))) (node (node (lf 13624270987) (lf 1134990677302804504) (lf 13624270987) (lf 13624270987)) (node (lf 855784546461073558) (lf 12080218164) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876069) (lf 7010528436916257636364) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1098982775300456510) (lf 3473695) (lf 3473695))) (node (node (lf 10671546515) (lf 756691601501437980) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 8855364995867386429492) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091)) (lf 3162467)) (node (node (lf 1351717) (lf 123151745384476) (lf 1351717) (lf 1351717)) (node (lf 8191291231262545068174) (lf 1117024657037197388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 127554087092280) (lf 16577880243) (lf 16577880243)) (lf 12215148572))) (node (node (node (lf 4630683653) (lf 136352529563768) (lf 4630683653) (lf 4630683653)) (node (lf 4362477609) (lf 819754099502645288) (lf 4362477609) (lf 4362477609)) (node (lf 1663131) (lf 90169080578056) (lf 1663131) (lf 1663131)) (node (lf 1139548161054572732) (lf 11408965674) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1171471) (lf 1116976278525018136) (lf 1171471) (lf 1171471)) (node (lf 11511308765289616048152) (lf 109964048269376) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16443547845) (lf 97865930522636) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 720660063086346376) (lf 864783491727163420) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8486430125394151096454) (lf 1135017069474971720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091621) (lf 1062930883168108564) (lf 139104396091621) (lf 139104396091621)) (lf 3277173)) (node (node (lf 819747502366670982) (lf 92369580261406) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62128917192781) (lf 103363220496392) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664576181) (lf 1099008062188847212) (lf 139104664576181) (lf 139104664576181)) (lf 100066161614878))) (node (node (node (lf 9597689991) (lf 113262784528460) (lf 9597689991) (lf 9597689991)) (node (lf 1089970077883973778) (lf 12080021548) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 778271) (lf 6272559594774731063308) (lf 778271) (lf 778271)) (node (lf 9408965512754617893054) (lf 1098975073886732336) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3288440841) (lf 8855247886883911794712) (lf 3288440841) (lf 3288440841)) (node (lf 8523358271) (lf 17046683724) (lf 8523358271) (lf 8523358271)) (node (lf 66528037642281) (lf 130851279847436) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 1279072873654419468) (lf 12885426204) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1044949476249747652) (lf 1144052856032051324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203907735759) (lf 1044925284241702948) (lf 140203907735759) (lf 140203907735759)) (lf 3506557)) (node (node (lf 31339370061861) (lf 131951999451166) (lf 31339370061861) (lf 31339370061861)) (node (lf 942163) (lf 1826976) (lf 942163) (lf 942163)) (node (lf 17114800375) (lf 792723698129174564) (lf 17114800375) (lf 17114800375)) (lf 900827139132686376))) (node (node (node (lf 92919001325701) (lf 1135039058432458864) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702859460787) (lf 131953610063916) (lf 134702859460787) (lf 134702859460787)) (node (lf 942183) (lf 1062937482385784844) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 12617924658) (lf 3293461) (lf 3293461))) (node (node (lf 29139004497941) (lf 1008889885857775640) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028280) (lf 927841590876684340) (lf 175926223028280) (lf 175926223028280)) (node (lf 136904835899561) (lf 747685509006147604) (lf 136904835899561) (lf 136904835899561)) (lf 3408207)) (node (node (lf 123705863954585) (lf 12214435868) (lf 123705863954585) (lf 123705863954585)) (node (lf 100344827939107644646129676) (lf 9298276011418640646208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722499121) (lf 1044928582776586282) (lf 62129722499121) (lf 62129722499121)) (lf 100066498117656)) (node (node (lf 97318121808009) (lf 927841589400289310) (lf 97318121808009) (lf 97318121808009)) (node (lf 974919) (lf 1062972119552196658) (lf 974919) (lf 974919)) (node (lf 13872496543862660726840) (lf 1062939679261130788) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 138551552344108)))) (node (node (node (node (lf 1597579) (lf 1008905283517022260) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 9298239963929923944478) (lf 59926403964965) (lf 59926403964965)) (node (lf 680011) (lf 78074452492296) (lf 680011) (lf 680011)) (node (lf 1711436586065756268) (lf 6567833617236861780010) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1155085) (lf 819742003800817688) (lf 1155085) (lf 1155085)) (node (lf 1107989974220062870) (lf 136351522422836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852630117) (lf 6567833600744187363340) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 15570796648) (lf 3195173) (lf 3195173))) (node (node (lf 12282159239) (lf 100066161573916) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 9150593965840568942644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 9002776801278559600660) (lf 16040943787) (lf 16040943787)) (lf 3178857)) (node (node (lf 125906229469349) (lf 139646433067036) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535523156041) (lf 1144050653250650188) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727597867123) (lf 104466222415934) (lf 68727597867123) (lf 68727597867123)) (lf 109964249595932))) (node (node (node (lf 11074084997) (lf 900825489529700416) (lf 11074084997) (lf 11074084997)) (node (lf 11216124835161333661736) (lf 9371756729744811786280) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510321741) (lf 96766150443016) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 104465013653546) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 113810124955783) (lf 109961363914776) (lf 113810124955783) (lf 113810124955783)) (node (lf 1414197357364789274) (lf 131954281152576) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 7449927719) (lf 9395699724) (lf 7449927719) (lf 7449927719)) (lf 3178809)) (node (node (lf 87971199090824) (lf 1134999473395925020) (lf 87971199090824) (lf 87971199090824)) (node (lf 99135164195684672269221896) (lf 138550679928908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 138554573168874) (lf 1098981673104474132) (lf 138554573168874) (lf 138554573168874)) (lf 3408249)) (node (node (lf 1035927981061849222) (lf 10603560990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583965257) (lf 1004392886252634124) (lf 7583965257) (lf 7583965257)) (node (lf 16712114405) (lf 747687701855387684) (lf 16712114405) (lf 16712114405)) (lf 878307491057238046))) (node (node (node (lf 11208351879) (lf 136352529055820) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 622636) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826975) (lf 9002677717688710758412) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 1062952877964492848) (lf 3326211) (lf 3326211))) (node (node (lf 1225023080049508360) (lf 927841588997636120) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 140200686117047) (lf 131956428636256) (lf 140200686117047) (lf 140200686117047)) (node (lf 108807751488355205487820840) (lf 765699907113009166) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 15033171996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044949476249731208) (lf 9150485886046581620800) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144046262788374758) (lf 765703206855852070) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3408255)) (node (node (lf 57728185999397) (lf 819754098831556638) (lf 57728185999397) (lf 57728185999397)) (node (lf 14765555860) (lf 1062972118612672548) (lf 14765555860) (lf 14765555860)) (node (lf 16577880247) (lf 8707655926492527198244) (lf 16577880247) (lf 16577880247)) (lf 1335340))) (node (node (node (lf 900812293645844612) (lf 1144050657881211000) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915996881045) (lf 123151745384492) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990885) (lf 6493992581253686394892) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 129754318340146) (lf 3473689) (lf 3473689))) (node (node (lf 99516071190661) (lf 1143997876692156440) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691421873) (lf 1144014372990861364) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835670185) (lf 103364831641620) (lf 136904835670185) (lf 136904835670185)) (lf 3424599)) (node (node (lf 123156108132504) (lf 900825483422728220) (lf 123156108132504) (lf 123156108132504)) (node (lf 100948774286038799349235726) (lf 1080973869248512072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107217) (lf 801737501433020464) (lf 132507192107217) (lf 132507192107217)) (lf 107212584878104)) (node (node (lf 792726454291169416) (lf 1135007172259708958) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1827015) (lf 679992) (lf 1827015) (lf 1827015)) (node (lf 136905708437736) (lf 1062952877159186468) (lf 136905708437736) (lf 136905708437736)) (lf 1490979))))) (node (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 9150449838557864919070) (lf 1400875) (lf 1400875)) (node (lf 2023575) (lf 14966833214) (lf 2023575) (lf 2023575)) (node (lf 8389615723) (lf 104464611000356) (lf 8389615723) (lf 8389615723))) (node (node (lf 2885804043) (lf 10200776728) (lf 2885804043) (lf 2885804043)) (node (lf 1098981675319574692) (lf 1117005965339246636) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 1540152) (lf 3440925) (lf 3440925))) (node (node (lf 1237015) (lf 9298167903037351002136) (lf 1237015) (lf 1237015)) (node (lf 106115624304816) (lf 9150449850652492824628) (lf 106115624304816) (lf 106115624304816)) (node (lf 9150666052578913616040) (lf 6493992585651732906004) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375457)) (node (node (lf 319523) (lf 1135012667535654940) (lf 319523) (lf 319523)) (node (lf 131405666967751) (lf 9372081006510169096264) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057660081) (lf 1098975076840013872) (lf 132507057660081) (lf 132507057660081)) (lf 1135014318682636312))) (node (node (node (lf 872488965) (lf 107215270101056) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 98967321215016) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608356753915930) (lf 792721504474628104) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139105067245757) (lf 9002803834970951778346) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5167751181) (lf 756688305382555672) (lf 5167751181) (lf 5167751181)) (node (lf 31339638497305) (lf 1491020) (lf 31339638497305) (lf 31339638497305)) (node (lf 15906709733) (lf 8707655913298387664908) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 9003074061943710777406) (lf 3326247) (lf 3326247))) (node (node (lf 10330428896601853558792) (lf 1080950779503951900) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1026930679425286276) (lf 900825490804768832) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 96766955749396) (lf 68727060930661) (lf 68727060930661)) (lf 3244397)) (node (node (lf 1026919682161262724) (lf 1117015860944044060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62127843434569) (lf 9372026966613175435342) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724918087124272316468) (lf 12751994942) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 138551552344092))) (node (node (node (lf 11074183301) (lf 109964249628744) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 9371846801737359360040) (lf 1466419) (lf 1466419)) (node (lf 8389369885) (lf 114358336749576) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 8707664940288851722288) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 113260302033030) (lf 138548666662936) (lf 113260302033030) (lf 113260302033030)) (node (lf 12886450356) (lf 136352864600136) (lf 12886450356) (lf 12886450356)) (node (lf 15638257831) (lf 9002866868873060663308) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 10671579283) (lf 109955994976284) (lf 10671579283) (lf 10671579283)) (node (lf 110514274869385) (lf 1080987068085960800) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574823) (lf 134150351650836) (lf 69826572574823) (lf 69826572574823)) (lf 3187075)) (node (node (lf 57727112241189) (lf 1080950779504066590) (lf 57727112241189) (lf 57727112241189)) (node (lf 132506252353737) (lf 9395920908) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443547829) (lf 765702100364902436) (lf 16443547829) (lf 16443547829)) (lf 1080953531370700830))) (node (node (node (lf 1677795335) (lf 1135020366734786638) (lf 1677795335) (lf 1677795335)) (node (lf 31339638464533) (lf 16912449580) (lf 31339638464533) (lf 31339638464533)) (node (lf 1585320401457315920) (lf 792721504743063564) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 9003074054247129382960) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 1144014371111813144) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287656606) (lf 138554572243056) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 136905372803303) (lf 9529917454) (lf 136905372803303) (lf 136905372803303)) (lf 3490121)) (node (node (lf 105014166282383) (lf 100067638149148) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893197963) (lf 9150512907644345892928) (lf 13893197963) (lf 13893197963)) (node (lf 1974385) (lf 1098969579281874982) (lf 1974385) (lf 1974385)) (lf 13086851107)) (node (node (lf 57728185999369) (lf 8855247890182446678046) (lf 57728185999369) (lf 57728185999369)) (node (lf 729159) (lf 14966669354) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 7010564478907416199204) (lf 2039929) (lf 2039929)) (lf 10939367468)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (node (lf 128654337392778) (lf 1116979577060163614) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510288921) (lf 16376389748) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 134151425392676) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624254603) (lf 927825091356753944) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 1144050653250650156) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 6567806579146423091212) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1099008059235991608) (lf 3359007) (lf 3359007))) (node (node (lf 10671562903) (lf 9298275989428408090648) (lf 10671562903) (lf 10671562903)) (node (lf 1597507) (lf 1080962874132234292) (lf 1597507) (lf 1597507)) (node (lf 7449960491) (lf 7010501419716539875348) (lf 7449960491) (lf 7449960491)) (lf 3490145)) (node (node (lf 1368227) (lf 1080973869248479260) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 1135020364117164108) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085497268139327664) (lf 11946688562) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1335324))) (node (node (node (lf 1409392645) (lf 113261912809550) (lf 1409392645) (lf 1409392645)) (node (lf 4362477613) (lf 123156577386536) (lf 4362477613) (lf 4362477613)) (node (lf 1810587) (lf 1098966279136378888) (lf 1810587) (lf 1810587)) (node (lf 139104127525053) (lf 97867943788586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1155210) (lf 100065759035416) (lf 1155210) (lf 1155210)) (node (lf 66524816023593) (lf 16644489336) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443613413) (lf 846774595876175884) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 134156257230956) (lf 3178801) (lf 3178801))) (node (node (lf 10330573028832560971784) (lf 11274616860) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503794375) (lf 1116998272918945856) (lf 15503794375) (lf 15503794375)) (node (lf 68726792233005) (lf 9002812830075578630164) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 10847144904496058220550) (lf 1135043453861691420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7583965263) (lf 9372063005305799114848) (lf 7583965263) (lf 7583965263)) (node (lf 16712114419) (lf 13959954512) (lf 16712114419) (lf 16712114419)) (lf 13087522846))) (node (node (node (lf 1006706695) (lf 1135017068199903304) (lf 1006706695) (lf 1006706695)) (node (lf 819754100241744018) (lf 9371954888128416448552) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794719) (lf 78074720927756) (lf 794719) (lf 794719)) (node (lf 1148555360443547838) (lf 855780690384846896) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3288457225) (lf 7379508360984463310872) (lf 3288457225) (lf 3288457225)) (node (lf 138551351550132) (lf 16107044940) (lf 138551351550132) (lf 138551351550132)) (node (lf 15503777959) (lf 8707908114877520871436) (lf 15503777959) (lf 15503777959)) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 139646432804892) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455598217) (lf 1117024661198012528) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203907735787) (lf 801730904363253796) (lf 140203907735787) (lf 140203907735787)) (lf 3416479)) (node (node (lf 31338833174537) (lf 109961766567966) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069898670280) (lf 14966439950) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8523800691) (lf 9002776810074652622884) (lf 8523800691) (lf 8523800691)) (lf 1135014319085289502))) (node (node (node (lf 4899282953) (lf 1144037463741677664) (lf 4899282953) (lf 4899282953)) (node (lf 11363716797751741415444) (lf 1144013269854748716) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709958095008) (lf 855771899526365196) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457297) (lf 1098976173398360114) (lf 3457297) (lf 3457297))) (node (node (lf 12013756563) (lf 9298023787849274884120) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (node (lf 132506789388489) (lf 114358739402766) (lf 132506789388489) (lf 132506789388489)) (lf 3457357)) (node (node (lf 8191210140627843072142) (lf 1080962874132037660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100344827939109294114947140) (lf 9150666030031676768320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856716849) (lf 93469226237994) (lf 62129856716849) (lf 62129856716849)) (lf 878294296514854936)) (node (node (lf 97318121824393) (lf 864791194616987678) (lf 97318121824393) (lf 97318121824393)) (node (lf 974931) (lf 1099000916437008432) (lf 974931) (lf 974931)) (node (lf 13872496543863466164280) (lf 103365099323428) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 131954482479148)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 8855446048566051340318) (lf 26941055131661) (lf 26941055131661)) (node (lf 761931) (lf 846753704886501384) (lf 761931) (lf 761931)) (node (lf 1144052860663513322) (lf 1044926379994841126) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 11476885643) (lf 1143997876691763224) (lf 11476885643) (lf 11476885643)) (node (lf 1107989974220161190) (lf 113261777895476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315726437) (lf 8707628891700623392780) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 12752224318) (lf 3490079) (lf 3490079))) (node (node (lf 12282159251) (lf 86864371630108) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 9298086853637220974644) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 6494019607249497178132) (lf 15906726059) (lf 15906726059)) (lf 3228003)) (node (node (lf 29140078370853) (lf 131948912148508) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092566125297806) (lf 1135039055815114828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 129753110380600) (lf 16846315699) (lf 16846315699)) (lf 13087719452))) (node (node (node (lf 4630814725) (lf 138551552819324) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 810740297004122152) (lf 62126769446953) (lf 62126769446953)) (node (lf 2056347) (lf 765686707202113544) (lf 2056347) (lf 2056347)) (node (lf 1139548160517701820) (lf 1062952877561839658) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5301723147) (lf 98966247473176) (lf 5301723147) (lf 5301723147)) (node (lf 4228276267) (lf 12885524544) (lf 4228276267) (lf 4228276267)) (node (lf 16443547813) (lf 855760899175546892) (lf 16443547813) (lf 16443547813)) (lf 3227955)) (node (node (lf 87971199107220) (lf 900812289282998300) (lf 87971199107220) (lf 87971199107220)) (node (lf 1646665) (lf 1144024268729729096) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 1098959680723943444) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309941)) (node (node (lf 1035927981128999074) (lf 6641584558137745408030) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6510223437) (lf 1004384090159480844) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 15839002732) (lf 16443662517) (lf 16443662517)) (lf 100066498166814))) (node (node (node (lf 10134560903) (lf 123158389325900) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177395601554) (lf 1490988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843423) (lf 6493920523659648335884) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 11811618864) (lf 3187075) (lf 3187075))) (node (node (lf 5435924489) (lf 9150395792063801491480) (lf 5435924489) (lf 5435924489)) (node (lf 69823350956063) (lf 131955220676686) (lf 69823350956063) (lf 69823350956063)) (node (lf 62129453998121) (lf 134149814779916) (lf 62129453998121) (lf 62129453998121)) (lf 3195205)) (node (node (lf 1302559) (lf 13422362652) (lf 1302559) (lf 1302559)) (node (lf 936859236700815496) (lf 900825483691229248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773485263) (lf 1062939682751217700) (lf 140203773485263) (lf 140203773485263)) (lf 3539325)) (node (node (lf 26940786647049) (lf 136350046027806) (lf 26940786647049) (lf 26940786647049)) (node (lf 679955) (lf 1004399484933111844) (lf 679955) (lf 679955)) (node (lf 16712130791) (lf 846773497975144484) (lf 16712130791) (lf 16712130791)) (lf 107213658619944))) (node (node (node (lf 110512261243017) (lf 1135039060579942512) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517816152213) (lf 136351656640556) (lf 99517816152213) (lf 99517816152213)) (node (lf 106994141370981130044981282) (lf 1098966279404814348) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 104465550524466) (lf 3375385) (lf 3375385))) (node (node (lf 10182836929063844724740) (lf 1080947480969445400) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 175926223028272) (lf 1008906384169500724) (lf 175926223028272) (lf 175926223028272)) (node (lf 136905372803273) (lf 765699907515662356) (lf 136905372803273) (lf 136905372803273)) (lf 3440975)) (node (node (lf 123708011454623) (lf 123157516910620) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535523139599) (lf 9372062987713613070400) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510795824) (lf 1062942981286101034) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 864780748853870616)) (node (node (lf 128104984289445) (lf 1008906382693105694) (lf 128104984289445) (lf 128104984289445)) (node (lf 581655) (lf 14966734898) (lf 581655) (lf 581655)) (node (lf 13872496542763149099064) (lf 1098968476816965668) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 139651063988268)))) (node (node (node (node (lf 1335443) (lf 1080962877555081268) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 9372026940224896368670) (lf 59926403964941) (lf 59926403964941)) (node (lf 679963) (lf 720657313366704136) (lf 679963) (lf 679963)) (node (lf 1711436586065756252) (lf 792726996664057898) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1946263563) (lf 9371657641756916432920) (lf 1946263563) (lf 1946263563)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 792710503989641228) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 15839232108) (lf 3227941) (lf 3227941))) (node (node (lf 6715326495144419672198) (lf 864777994168942620) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11953940559313576148996) (lf 9298167918430513791028) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250155) (lf 6567833605142233874452) (lf 16846250155) (lf 16846250155)) (lf 3211625)) (node (node (lf 810740302977712260) (lf 1080977167783411740) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 53331750412365) (lf 1144052852273938508) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329415221) (lf 127555966599272) (lf 68727329415221) (lf 68727329415221)) (lf 13086851100))) (node (node (node (lf 13221568645) (lf 1116998271643877440) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607913) (lf 864791195288076328) (lf 132504104607913) (lf 132504104607913)) (node (lf 8389402717) (lf 103363220275208) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 9003074050948594499626) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 86871016292486) (lf 10201169944) (lf 86871016292486) (lf 86871016292486)) (node (lf 1414197357364723738) (lf 136352327729216) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 108203214782563847118569510) (lf 936852085981970444) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359035)) (node (node (lf 1269787) (lf 1144006672784883740) (lf 1269787) (lf 1269787)) (node (lf 99135754527523827993837576) (lf 139650191573068) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 138554371817700) (lf 12617678868) (lf 138554371817700) (lf 138554371817700)) (lf 3424633)) (node (node (lf 1384489) (lf 810734797835304990) (lf 1384489) (lf 1384489)) (node (lf 7584096337) (lf 122604942196748) (lf 7584096337) (lf 7584096337)) (node (lf 136905641205941) (lf 8560036937906308562980) (lf 136905641205941) (lf 136905641205941)) (lf 900827138461597726))) (node (node (node (lf 13355835527) (lf 138549404860492) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864371) (lf 13825065004) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843297) (lf 81373255860236) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 12617908272) (lf 3350935) (lf 3350935))) (node (node (lf 1225023082331226124) (lf 1008906382290452504) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 140200686117023) (lf 136354475212896) (lf 140200686117023) (lf 140200686117023)) (node (lf 108807456308923179341512744) (lf 792721504877281294) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375433)) (node (node (lf 10551960982613777367054) (lf 16107044892) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663051) (lf 1116998268757835840) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 792724804620124198) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3441023)) (node (node (lf 57727112224777) (lf 7084360459103108497438) (lf 57727112224777) (lf 57727112224777)) (node (lf 16376365204) (lf 14966620196) (lf 16376365204) (lf 16376365204)) (node (lf 17114783975) (lf 9002803831672416895012) (lf 17114783975) (lf 17114783975)) (lf 1597484))) (node (node (node (lf 900812294652502150) (lf 1144052856904466556) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702859460773) (lf 131948912148524) (lf 134702859460773) (lf 134702859460773)) (node (lf 1876163) (lf 6567779557548658819084) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 134152364916786) (lf 3490073) (lf 3490073))) (node (node (lf 10268876933) (lf 9150512885654113337368) (lf 10268876933) (lf 10268876933)) (node (lf 106115691421857) (lf 7379562419573154644020) (lf 106115691421857) (lf 106115691421857)) (node (lf 9150666052579048063176) (lf 1062937482922655764) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359067)) (node (node (lf 1008911880453079192) (lf 105558217064476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 100949364644900102929465358) (lf 1117002666804346952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107185) (lf 96767761121328) (lf 132507192107185) (lf 132507192107185)) (lf 1008895936929988632)) (node (node (lf 1044931881915957412) (lf 1144014371514466334) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 2023647) (lf 1826872) (lf 2023647) (lf 2023647)) (node (lf 16712122600) (lf 1098981674178215972) (lf 16712122600) (lf 16712122600)) (lf 1491107))))))
set_option maxRecDepth 524288 in
private def p26065 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x168c7b14fef82863f227e9c44f087e18147e942978e9e1cf214ac295080e0a5a7f6c68b0e221d527f5c6090b46187a766cecd02b53fa62f08fdd88b63f727f3c5cd05aa3e0217cc15b1ea20be27f2c38b01893d3e7a782f69f2b032c17b4429885e10a47ca4199827604dc01d81989ec7113c206843f1ec51b063a786c09fc7176c2ef84929fc3115c1e3846a8da31b4c3684fdf8ec21be639786f89d773aec21181529fbb18343274fdb80da04b278dc5c51e353f660528c789faf17147e04fd5881a11042314fd38c7e3e242314fd182020f7a7e7c41109a617d27e6c5d90bf53f2e2768fc509253f2607a81509f8f01b40944fc58a6618443184f6b895a06827a2c1511e8a3daa0ccc45d05b6066402a816e8333117416d8f970332051c0114fc388160eec2304fc1889a0f7a7d0c4411f091a3e36486cf0eb61c44347870f1f42056a7dfcf8502121c4c0ad86998da61a627decd911b4609a46a94fbb8882103c7c2812b0e163ee63a0867a9ea73d4c0ad4f4f9e9e1d62179c6c905e53ede2aa83929f6b116c16f816b086e193a7cccf990d1d3ece1c5855e9f1b185430984928d2f1a5c7c682f69f631c44387457b8a2215ec79a4faf81d6093a7d6c14302a13eae0a88fa98d0a19e27a4c14102123d240ad4fa79da204aa040c1091ee901fe03f800701013e9622586349ec313b47b04fa3815e02946614fa187d6118a7cfce751c02096c74345bf89a217fa2d8c5b10b7e124a7cec6090c3d3e6e2a7855309253e4e2298f929f331d6c3834f6b88a63daa7cbc45d05b63e5608d816a9f27118c383875b1ed71a3c3ac8f6a9eff114c7bf4f6d888e3db27c1c4571f053e463aa87110d1605427c7c2f50e1e3e3638886ce9f1713dc2ff4f898e0e3e1e3ad87589edb0b5c7b64f739ee61a2a7c2c40f08c53e0e224846e9f0318fc3ac875b0d920bd27bfc43f1e963dbc3a683e90e9e1c242314f7d88ae3d527bdc32d06b53de676e861e9eef1d3c3a64f7588aa0b4c0a2815a9ee71c443aa861e9ee31d3c3704f6f88a618147a5863f0e9a1d3c3ae4f6d88a618147a5874d0e9e1a443ae8f6b82b60fe431f4f6982e63d9e08781369ecb13043264f638c3e118c76ecedd0e993d862ea845b09ce124c30a854f0c993d7e08981369ebb16f427184929eb7166c30f4f598e221a5a7abcedf02a11a163a786849eab112c2374f5385ea3d463478f4f8eb61b227a6c1130bc20a627a5c6050c3d3d260a88f478d1e3d163ad86828a83115c2a04f438baa3d062e085fa833305240b54037806e066279fc2b1082a04b279ec08d0425133e26784cd08113cee2f0864e9e73122424680ef04a919fe388867e9e6f129c2804f35894e14ea108c19104213cce28b8211811a0842789c4c71e253cc631584af0a7d3cbe265855c9e5b025c21c40b3895e18d2057c0af001202ca795c51704193c960c98f249e5312d42e44f27898e07c47864f2581d609ec77d4f23810e0822790c44907bd3c7e2ec84fd0bf93c76049820e9e37113431a46a586221a9278cc6a90d351b6e38286da859f18ac167431f86220c7a78bc4a90a053c5628885389e2701740de46598d5a19640d647338e661d2438f47398622128c19046b5831a011c13e81a68d031d1c35a4661825a198434046b78cb61cda31cc6b70e721ab2319c633085a18e2788c06308111cd636c86d58e521cd232bc0e50b22062c36a86570d6a0922787c18d0086067a77ec50d03123bf2786c05d03713bf6042836d1df93be60c68ef89deb063477a4efd8a621c9432b8efc8d431d1c3504719831a012c25c81a48d4b0db419046598cb21a9232fc4770cbe1c621c8c31700be0e4426483348a27144c28a84389e1708f435087470d5d3c2608e829c9e0f063425b8593034e002c12946ab8d461d243554eff83d2063478381a308f211ec77f4f07800e00240dc8483041d3c1628b820e8d7b1ad43a386bc9e07296411f8a249e030c5402584b9064d19d607b865b8cb619d2354c7470d51139628b853a8007062c0e884e50006092277fc1b90022083a77ec6a904111c9e0c6804b0972068a34fc7270a431ce434f40998a4202641084efb8b26095277cc4b70b26095400581a68e2f196438b84769def1aa43a387249deb093c128800b08fa069a2a0c44908d914f629e847b0a8106b60c4805303593bce3ad868e970712ac27f40c7896218c2062c0c50022031a5bdcef316f62df41d18b8296f70ee41d78b7a9de70ef41d983a917151b9602884e48a0f1cbc37245058a0e11e42824ef18476230a777c45708113bb622b846e9dd702340554ee98a3a157a5e0cbc108113b9e28f820e9dcb3b140b881490045139625d81ae89c7146c28c843888e3139423884e29dc71d043434ee18882053c2308edf8d0a3b763a787089db70d841b84ed988b610243248438923f05e448f4ed788ae0f04769842b08d53b56080813887e70fe41f9863e9da70cb422b83c10729158e2cb82548427147410945618ac6120c2b04ed18d1e1d6c33b4ecf88aa0514305815d1d9b18fc34b87110ec53b2e2f184929d93050c15e4ec7812e0842762c115028e05c2761c4a909fd3b0615282f49d7f029406f4ebd80ee0d6275dc43d076e0dc275cc44f077e103c233408f8116023c21c4eb7891a11ec02381a69d6b03ac1294eb3830a0662758c0410159) (q (ReplayFast.packedGroup 6 0x4ac860c3f90be142fe85d8358a17b152431e50bb880617fa85cc42306e142de2ee824d0b3142d6210863c8aa3124c1b28551072542ce37c837ea163173431e50af807601ea856c019020942ae04982128def1a4c37b8748a1530fdc2f5812ca14f3f8c32650a587ee0cf2851c60b2143173422950638b36418a84fd00120be18d284ec5cd1fa5426e195837ca13312bc29c475b823a1d6a84bcf8908c542563848460a12718142295091a01e187a2bbc5290aed423e25a8326a113108c1be507d899606f281bc60d0ca140c62f0864e9fab12ac1934f09888e3e720d8c1b11e113f0e7e185ec9f93012c25c81a69f870fd419d4fbb8e0e0c727dbc60d0c993d7683c864c9ea70d841bd4f4988824222795c3db07be040c1934f2380920c9a77ec5d90bf93b9601d803f07b93b862cd8ecf81e20f8248fc44908d51d6e08b80228e9f16bc7ae474988a241f23a3c2a320611d062278fba8e7f11547a4468f889e1a3a32bc25f0cad1cbe22e8ee48e53113c7704723828a3d4a38dc145206d1c562238fc88e23087c77e470585b23b3a381c3c31f6d12962278fc2806f129401b4701888e3d2a37fc44f1fa91b960c88f2a8da7061c79146a5893e1a9231fc1d30dc908360c7820c88cf05d448f415d88aa05720d5c18703550c7622784668493062c124420983120822188c31106390c861888320833706140cd437d88a20df2232c44f08c9114e229863e82b311540ac415f88aa057a320c4530c8118f6229863c8c8b114c322438388a20e0a1c0c45107010dee228837a86ff11441bf46c58da61b12213c711084d1a2e388868a8dcf1c4437346d78e921b5a34ec7490d391bbe39786ee8cdf1cbc33743fb8e820fea37ec7410e7d1aee3a086ba8cbb1d3c32e46ed8e9e1bb225fc75b097d1ba63ad86e88d7f1d6c35f46c78d8e1c8a36ec6c70db9199e38286668ce71ca433944778e8e11da25fc71b097d11de38a8476884f1c0c21346e98dfe109a32ec701084d0fee37e83fa86c71ba41b140058cba0012846c5cd1dc7182c0a28ee2a11712ec0d7c187035d056e22a815aa113103c230c44f08c1421e84184890416006412a5085821e05aa321c4530c853d9622d8f649f5f064c7d74f5588b63d5239cc0350e713c4e0c78f129e3b064478e4f0d831e3c3279ec1911e793bee0c98efa9df309e477c4f0784f23c1a773c1911dcd158e0c98562834f06340d341a5831a0692763c1911d8d06860c681a0834706340d1419f831a067a0ddc18f037506f60c781bc84170644105446d88ae11b2235c45708d506e60c781b8836f063c0db41b5831e06d21b4c31906d10c9e18a8326872b11641ca4335862e0cd2841c1910419083e0c8820e872f11641cb439388b20e4a1ccc4590731195622d86548c9b116c326465188b6194212ac19304a9095e0c9825684a7064c129424f8326093a128c19304a13ad60c98eb4a103044c09d416f88ba05ba0b4c45d02d105ae22e816a82db11740b6464f88b6193a329c45b0ca53fee3068ffaa0ff0b747f44f3383223cca793c18f1e4d02660c880989d8b11747624fcb8bf6180480085d31f9516c630a86130aa63d842d8860082e311740b84eab876a14a4755507d82b2108c1be46618cc21c4a83dc4f70bf13d962ef8f64a0f3170c2d98f9aa0ef183479d45338a663f8a83ac459065a10226f7c26b04da37ba839c6c10d2141c608d8298a05b111c7d64f858eaa1bc638886f09ee30cac76d833d1ee21bb2387c113027119ee2278f850e1e1c2c38887410e8619ec8164fa1889e3e82837c31b0b360f6a816c415056601c426c902c88c7113c231506d8c123d8a7d5cfab024d3d4e0848f52a0d70c6c07883dca0d31cf42f6506782023d7a82cc5d520b1419622a810902b53dae0c68f6aa0c703c41ef50618d920bda82fc6110c1e124a371c7410dc5414e29a9052a0bb0a84743505b8bb241662dc85faa0af1c4c7d6868d8da61a3282ac44b08dd40b6816812ca0a714cc249505188963f82827c2af089e3f5438787110d9e08d417d504d81e23eb27f3c4530c163f9a825c5f50e761d663ad84530eb218fa824c6871f72049a823c0a5183141162ec90438b7617ea820c4410c1640fe0a182d91f273e4c81ec3eb07d23b3281dc5d90bfd40e62dd8600a06f103430582d91f253cee22e82e11e7540d60528152a06702941db8ccca06303d4817d00b05f511be22b817b08dd0be622a82f8a05b0fe42fa502b8d0a1b2a814c5ff098a1022813c5d50bf540961328150a04711040a08fbf88aa3efa7fcc5c51ff1084e0c88212a0430424095501f814a2a0a80ec0a514e1406e07881509f6f0cb47db50198d0a19b2802c4452009405e05780a5195519c636986708de71d6c3795015811e404e01c80aaa023112c782c45702ea11ba097c1911e09049e09783eb024d403e212841902a140360788fc0a01704ac804cfb90d99401e05283a301bd1cb6397872ca00b02940aa5003880e17ea800c5d709ce17e27ffc4090bf213dc19a4ffd89aa17d27fdc45b0baa193a7e0c5b91f813fe62268fd09fef1c3c38886cf05f53d4e30485cd1dc51d3622a8f52852f17c414b874c9ea30b4c08482f51ea23dd27facf770d953ea622380f51f923ea40954ee385b23b362298ecc829f04a422280a50cf63b8c0a74f8188a63e027f9c6051fe3) (ReplayFast.packedGroup 6 0x46ae3f08e969d130adc71c4e4f8ce21c4a725c17302d538ee05280e29be3330c10d8e389bd705e47be4de3896e068265bc2271b9132b61128e3a969f37c474491a7196d2d1e10a8219042e378c73691a7195929d60478eb08fc30b1483f91ab23a20c0c70587e10b87392c72b825f04ba096c7358d27230a3782063c44d0b86031c1ed48e19c8a393c15b8e1e8fc341fc8f1907f12a618343288fdd0bb6474453a87e11c163fec83f8deb169e2d1c0bc817711c227e4155841501ea408405186790d0a05326f5c60d0ca23f748e88a75058a41fc2a791cf0ffe183422691c523a600746f551cf82f22aaa3f0c60d20fe1f8253acfdd0bb61834328907f23ca479c3f0c7e30fc2473c53a51e7a3ce10348f2860d0ca241fc4a980a3155a11042aa8aa9075a050c23091e99dbe054a8f3cffb20fe2aba84ac6852129479683f91e38466295a8f0c18d03223742705d07f058a2a426e7cdcf1c1608646ef4c899912382c1128ddea3bb378464582251c1947468e8860d0ca214748ee51df9b6e087c6bd51d9a3ae0adc8ec51dd9b4e476e15b8d7aa3b33a2c12d8e06a3af38d412d8dd09d8f3b1c21c51d59c7a398c10a8219042e381c75491a71991147628e9082a3a711343068fe30b86474c31851cfa38a3e6a8e4d14d1fdd43fe0fa819e9cdf392c6f682231cf937166e28e6f1c8e08546f44e6f843208746e94dc59c5a38741118dc49bd743fc8e78fe3002e4722697c08f1a533d740554d099a5234bc6f5826b1a1134be13482671a5d34a67378d2904da378a73cce711cfe17ac73c51d386ce0f6c25891cea3a341fc16291ab1b1d473e00f80211fc5473625981a0a1ff00340078fe282ab132c87f414d829a106c0aa51cb876e0efc47b51c9820a008c18a83dca38f103423151c5889a14d42e18630a3870dfc8e0c41708c146fe32886530bbe3e321adc4fb06b546f621e8460a377011488a4ebb8e121bb434284411d7546e60678c4ea36f011c1f151b5808e012c1ee51b3890e122c2af51b18902003424881050b920f7a299c6370a6618d220ec6950df21a4c22a80b906560fec20e837c8257105409551af888646ba1bdc42106f546be3028529089215041cd8361219a1d743768f7706de41bc30d476386c215241b987630c7946b625785c886cf0f6c1b383dea35709442cb85950c9d10161ef83db01d60d9e024810481bb02941d980dc82333b1408c81710e5e10d419983948233101408c839506ce008a7aec041008a0f72299c60d0a663d728d4cfe30ca5469e02191768b1b0f0c2aa858ca34b103c23151a3880a0d62839d073057904560a3811502d5468600c820ea33f1c247d0519d886619428cdc10913b94366776842f085a0b7c86c82df0c9d466629491978c1218828cac4890a75464e2d1906c884f109c3aa5191a31232a410d8e26a31f14bc31042978b460a5a8c6c215044638da8c5c21d1cb9462610a82211931461e073811ea30b011c8c1c4b7034d460616c89cc9f4f04247d39064a2ff1064231517d869210228bdc4c5098610228bccea31cea098c7005165a2ca11828bbc4b3034d45d67d88460a2e7105437e8fb90bea0fe409551718012083a236c3c508d944be046912ea2df02e46754297852e3faa8b6c143088e054a1adc32d07860d6a8b5c3bf08c945a62068728a21f1104887515d8882457437f474181ea1d0277bc50d093a14c477b8208a2cf17647c551658eb21c1a8b1c68b0d8545861db80a50e51457e27b83548b63175432785b10ca545763848685221d456e3aa868b0e2945662f58cd0a2af1ba434151559eee187a32fc59b204d0d8e02180aa80cf1c5c1b140058cbe019c00251538e121a1481651518d0a05428a7d02d229b3b7c7d0514b885611aa8a4c2c50b760c1c8a3c6330b0a18028a2c3190871450e11f8306a2831c4c33880e0a27f145c29f513d828a419289dc4c11f1944e63278653204e17fc30a8613098212a42495137828a0b643058f92a26b010c0d351338b9a17c2897c47b041d15662f08559225d44c605c8158a25f0b747c6864ea1bb051486e512d83ae395a895c5590aae124a894c3df07b618c407f84b1064d449e0a480bb02d144960a0815aa2470cd4204509b8172426a3b1c6f10ec544863418ef30de643be8778158a00f401c2b58372a23f12a476184850b911b1615e86c50ead4476887911b9dbe118a88ccfb108c50446088807ca22f19c43ab5115811202aa889c32d072542463428f772121444621083729f871bf43718fc2a21f05040a8510d8aaa1932299c5350a65442e1b086e8a213101c09b510781720572882c32b1ea5440e27c85fea20313e430050ff80ba06f287ec5eb1b2d1d261958748a1f7142c37450f98baa17fa87bc5d50c9943d6202813889eb13d424950f3880e04ea878c10f027543be1fb837ca1db0c6c1ac50eb87020dfc1fb842302b143a619683cca1cf144429d50e580b207fa871c40307314386170816aa1bf02e438250dd85b2419286dcfb90ded4366203816aa1af0cac05c86f70dc60d02854c11b0bc20b8414c43438826166c1f1831b068642a419e412d87ee04b286ac5e105c21952869c37321a31bbc34450cf89fa13d419350cd8c0a42f62e690bc8e9302e43a450c78a7a02bc29490c6a19701ec864c0130209431e0528cd2a18b1be434a50c38556))) (q (q (ReplayFast.packedGroup 6 0xb645b64491890212442e452bf85623d42362c6c51f394af623f848f0b911796243848f0bca399a30bc48f09160c6430b52bba2f613fa926c487062e122c18c924ca573482c09d52b783ea4a4a95ac055017d4ace14e82950bba0952958c57d0c99412e2e6860b05b2412a272c04703490b0e25784e4831706240c582c2a55f011c8bb52ad811202fa955c0eb04a91236240848d0a754aa68c292a79e02493a0dac1b5036e018426752a59e42423c91952a3869e3b9419352a18a5a08cc0538ca6a32b11f48ca529f813210e294ec2d916994a6e10281fd098e3b0a7eac34d1fa94a6615988aca52f11ec24485c8a50b02e41be51ada50a46b294ac05500f140c616e9030a51f4a3c6cb5293896e2f6a948c2b31b354a3e67f812518594a3614a829d022e0952945c1ff24de0812696c25b1a594a262f08652a50f12bc25883e2a50b11f42448536a187168c8615283873e46f2940c4b7034949ae16c8ae289df155427750a78b9a49aa2c6c32b24cd13be0c2858d08660d9427790a6a1cb43941024b3580da2cd293fcedd1f3949f616e8306a31f18248c7527b847e28a2872d0e500f50f261e4858aa4f30b64851527785ba0c2293ac52f014e0dca861c40d08c61c2c37e8fb9218543a61ac90e906b949ce25b85c8a4e30e5c1cc832d07a149be02c81bca4db067414541359dca04d2935c1091dc54666221919924d33fd417b4f7b87823dea933c36101720564862837ca22308bc17d42f9828a0b4c17c4f3f8c4210648884ed185a6042489e8ed11e7d489e107847b034d399e18b84089c4f37e472b8e8d244e32f26e7cdcf1c4e088c10a8e3e9c4f399c10e8e2698a7316c629822318ad49960c9818f053532b610b8caca4bf0b4c92f47978f2e1e5401145ef8bde0fa42fb52638f6e1eec01147cd8f9a1f3c01152618a5214bc4e3525f85aa27fa901c18f240549762219198a06b111481a51e5842e4792432c03b10c947be0eb91ee9bff09ac6ff518b842a462a7b6c1411ed91fd622d87f49c97043c72550ff807a43fa870c09304151c0e08d90e0830b116c3814037830a00da352c0330d4943660bb90d8a30b0a0c8c2525b889611aa92cc60b05aa4282922ceef123e0e241c884c9078e157a1bdc54906f619027acc2bd0d861b047ac875d2489495e34b815ca4ab05e47c145df8bbe176c7c68f9b0ca10e3677784c9071a157a929cef308aa18247ba814507e21ba2928c11300ee3b523fac3170baa10223f7c7ef0fea21842968876a2eb065c8ee4859a2ea1d523f7c8590a5214bc3f7485990b214ac3f4476387421d8a927c44907b534de18a848f08fe0f741ed81010b91185e30b84389a27342469b825b1a2549362ae8398a49707d40d152498a92206a923c315062e0d628d1d1a3027549160a2924385b2114c920c3f902b5080e11f84f9040532de0ca8cb6a473457c71882231c3d457e10a821d1ca53af618a831709f63af2883c45b062e21562f0923890930b6488343b18736457c42a839f0762212242ac855074a211a91fcc9f19760864648515f862a0c5c8af523d83ee301291dc3170bb248e60898408a46f3d2476f8feea46b046c14e46238d0a3ddc80786228aef0ee42bb523388920f728c3c0a3014a270a27ad18701ce001c08244eb89d613d228cc4c10a32124a312c5d52271187630e84190c4948c622c845d137a48be05c8a5e9f3311947cc815ca427205c40c84928c7f082c8418009245d061e0c3863e85d30bbc22d845d05d2484c603522f88f6068a916c08d041530162568bdb8086068a5e0cbdb07fb0ff41ff8401180a2f02915cbeb044a2fea914c4c7036d489e0ec82211449489614085faa44712b40fc9221807a068a0ddc1f30375487e241853a980b089c602521d81722f22388c49f0e2106ee26380590375486e2868208a43327648208962a42f152456d52158a92256a56bc45908ba275405c8ad6a427116c22e82d305aa276a908c2d9123147de22d91f71565483e48c913712c9483601d807ca41701640dc520980b2481e26381b8a40b10fc89b52038372005c249520185a6182c21f8f92a3ff0ba414c503f888e182481f44bd80a212f28fec1ef00b2132c0dc51fb80a206ba8fcc50f041126d651982d9136912f625e81aea3ef11748c0508b80a6422a3eec5c10fb947d626f91f38d8e1a9a78ccf19041137fe1338dfea3e30a1c1ec8284a3df08548f6c02b1d6547ae28b8f1ca3cf1a7c2984fb38a22132c2be8fb2806300c475951e5810a0822129c59304a5478e01c9114a3a7099c12e8dd2a3a34744133825d1bd147466fa82611cd946ae6818d5b04ce366a7eec44d0b720f6a3eec1010fba0f82048c0e90122008a7e1c40b0639379620884d31f8532be2208f8f08c51f866508dd7044e39723eec5d902260d462fe8139007f00fc2558351064d006e7ee85db0fc2006c6f28021235641fc12b8e74803706443f08193031a46ac00d8caf0fb9006e006801b01553f8e25884b50c65163e72f8e010442330a1e4c5550792163a715c0a5159d37967f1860d018d32be6f28e2b043632ba6f8cdf11c01473e07582569fc71f847ee860d0ca23f8c288844d0c6d32de8e78cb7192608746414cb7843e32da8e7ccc11bfa086c71b51ab8c1a19448d587e10a3a3a22432c13300f10e9e434884b074e219280ed01d1289) (ReplayFast.packedGroup 6 0x10f4885536b889a183431853319a8e3a4c1338e0ea16b03a40824fdf8bc219521bfc38106fe0fd485a4645a6621c1a1c1c3ad23861c1c9b5936c82bf057c0ae83f707f2108c21283831fbe19129a4c7072691401e1b083a301721114052814102b24c7434886950dda19bc803537f80160024107848904a9009e013849706da0ce4188537d82821a5a832c5d522053eee11d8ff722d53b461698145081a3b4483282f91de6036c7dd537b8882118a9bcc5630c9d431e8638a5ca6ef047414c4825904a4d3608985d924c913ce1718ffa89d313cc2748f8ca07b0514305903d06394d260af815d07d64d228e1c6f31de64d321f3c69523861be41f38380a6db119418e841726d94dd621f8464a1d702e477986f326be0b44329854321d5106e9af870708354dce3848f7726a310fc9a853718326063c14a87fe9fff40047ff51b1803e46c2894c44d2251188e22386228b8709642e1441d875210723a4c3a90e913dc61ce8f70a1c7438c32951c1881647029b7c3f50c8947061dd80b923814d9621f927f260d4a1621f9352a48705147c38ef30c16490a862c0b915b1106e05c83ad26ca0c7420d841707ce0574862928486df024c1b7536d87d64c729b5c41b08c94c7605c931d06fd4c369868712a3830cac8e0536989da17f29b3c3ad26bd3f0e1dd8fc2a6cb0eb4232935f0e0d4d8e27b8600a2ab455436552418eb21b22321cef31f0e190432184252481320e1128c82a6c31814310437b8c860fd41bd535f8de63bcc05c908982be05741fb9088a6bb02e457a473b881a1cea9adcfeb16010be608482b105f14d661df831ca6af044c8ff5355887e3d2a9a9cedd0c4119ce33986d8a6a318249a7c52b0c4113ee032813886ab13ec1aa534d817243aa8e0c6951de61be438391c106f94d2e1d6843d08c21c1c77986f326894d2620d8460a68f178416e8652a68b0d84877c0b921dd470e34a8ef30df21c1c8e1531f88824c7c23053438662102288ec0f122394d06006801f02094cfe07883e2a67b18348e285dea677166c899533981e23f5a2efc5df0c9d4cde6ad81c11ad14cd67c09325a64a0bd2999c2f70d924cc67c392589d873d949628ec30c614cbe123829aa2ff089c6c2473b8e7645fc3a1532d87ba423c1ef5119a2321b3a995c047033d4ca616b8ab2a64f1034993501ba0360f7a993c6c90d9e45fe7c38fb122fd0a7e0c9818f053d4c963658685201d4c8e2e28f209b03166c79041cb839612f2178c2f11b013fa61688fe8a64303c4816531f8e121a1488744b1896212bc1ed531d8df61a640ac531b888e14bc7ca93199fda188298bc59b07c14c568a6916ca627120c29c53118a4648fc10f82251c3d3efe21f8fbea61f134c4454d9385ee40ac0a942eb85d6364a8bfd17f21414b6e0ec85f4810f4b6c0438ab0a5b74c048338d9b0562494e04388c6846f08dc518473188ee1cc27cac4450152054a56dc24705791ae605c8ada8ceb05147ac450ba5b60bd2043cf83010e2aac35c850a8c73039433a4087a602096420693070e261b443848f770e0e1afc779843f028a021a285c61b110e3e0c460840d260e1c1c38487131de61a1436882d31f29042e6dc8db30bd6366a043c2d30c123e749298f75057e057417b82bd0c421674285810b010e092410c8638a61b1b4417b46b9a0ce4c0233ac6750d7121260a28848a61308bc17b4f958282111c0a98f9502b94bd605181529feb0b4c93444d99fea166c79080f109b21a1436592f49feb111c7fa52cb84620bea30dc2b11b350dbe02e80be864b0dbc965861a809b0c947728f5d236a013234bc69702b54b3e9678555078a10ac216839308061932882c529088e02941dc81531e7f1a2434686ef0eae3cfa868c39d22090dc61b090d106e12df6206930689b3050498444d589aa2df426c8a4889ab13542698a44a2bb03c48ae52698c1249a430f5257847602e492b530b856222da984c44702a14c1e21f8462a5bf10e42718368a1830fac86052dba5be1d3219dc33b04764b6a982c7571e114c0e12486398c720822794c3dd1e520f7a980c2ef25ff0b246d252fd88861884210836ea5f73fb40a952d386364b4a890c0b906c244840a950ed865243b296fc6cd07d64b7a7e7c445014a08ec0a9902b05f50cee26984110dfa0cec1fa8fcea5f302948699034a5ef0a9415888caa5eb0b4c17a52f385a63b0296ec36125b90d6e03b835aa5e30abc5204a2f846a28ba977c45b02261784204834702714bb630692eb85c6193a974c11300ee04e2973c2a5028a0b4c97383eb0e994b9e1698145054a3b043a692df0d99412e2e690de8ebf0f1448f45ed8b9a051416c860b209642843ae875f0d821bf42f6825f05794b961528fe6a5c70f042354ff585a63e747fa82f4a5c308ec17d445581720d842218455028a0b4c304815d07da1a441f8865ca5bf1bf4860519985a6466296ec3a306f90dd69658374a1370ecc1b0909aa5b71b3417d52d9865a0f041ab52d7845e29a296ac66b01c14b4e0789232a0df3d7495245f7878a2daa19dc6fd0dc617dc837833aa5a308ec57352cf878a11aa1f6c45507d94b367cd864ca4cf178432643ed86c202e41d1926702b20fb432e8690a5970c6c964c59b249d4b1e10a8e00a58b129c27f518f8886463a961c2d716994b061b086f30dd20fb47a94b6d85a6)) (q (ReplayFast.packedGroup 6 0x1d9434a86f9017215241bf4caf8782452c88943f38eba1a4430583f31ee91bd637a8691211101a616a8cae800b01a400251b7809646da78bc5d920763c5c2fd53e98bc20a72830c2d72486418293ac36124e94f9e1d693948d93050434b82f707f21b243658f870d0a403c22953e58c1e42da8cec2d72045438e8a68faca18704240a082d71d9940267c2862086eb1a2434686ef0eae188430e842106e91d1622380f521851d0e07a82a30e86053434386851f721b2c09380db05f51d0e06c80d70e7b0bec80481268a371cf43a187450d0a19fc36880f50546053428d8126a09341240a64343a33a438a026c103009904a600880ac82470d0c0788127025217ac091520182824802989cfed0e0148be225846b0b723f747e080ff241b3f54300518d9de64492890c6830d0a3e1c384845307d2118a3acc6830b961d6280bc0750271401e2e08fd09fef1bfc1578ff69f1f393c23244fb89f603827b9c141014a0e8c890451b81aa0bea1b4c51b06d11b4e0a28fbe8ac30e2c2b044e5896e139226ec193031e0a52239c6a10d5206b423986d2835f06bc8f984dc856b097c15a4ec780ee04ea73dc0990a2e3b1a627cf8f1f41298612d8e7a94bf01649064095812a030a52dc2d31399215622d885486830d046a6467d843e370a1a5c47926250d066b5821b18cd016e1a5805b0669053e530814f11563e0c4a08179200e3e0c0bc8175128226f433e80c5245e297405783408cfb0f1480b458d85963a1a283c3f90e990d060528c4e829f29844a0814f14b216345328a5f14ae1764803839b1ee6296c03690c714aa0a8c07a81270cfa141c2df8340a00f496c52e80af014a0b2c6614a5f923e3e0c0a7839b08d23dcc52d841300da46341e28a5d14be1114052832b1ee2401c18d868724664f7e078814ca31b053c80b50c78bb23d02803c4130dc63ee419e906b02513dce7c184691fc2405a0a7cf8302ee26f44a0891f089204247b9858d14ca401c7c1894102ee26f40a08109082601b40a78a5ca00f250407880f51e42170452a458d9f0646340bb89bd1282247c22481090b1a3dce52d8fe10782298c52f900714b916367c1918d05de247c1cd894102ee26f40a0810914ae3dcc534907f218e298c1e28a5d0b1a297a8c6d18d27be29a452b93e38236178479d82e1086e18549f0d289248a05c29efd3c514b1463652c82b12319405e4a08a5d14c62964122823b202d46367a889bca317147c28e864c9bfb14042ec84089b9337248c6918b1c4137266eb8dfd04323722261c44d09853a8e7438e010386386a742cea30bd63a726f7cd331bde3a129eec1f71ed54f6e1808d90a6f30b742f093791e991af62ff84a9204d0ad615a86bd049100c6250822700611cae2a483af0c0a15dc39583f58de63e1c7a983f50c794f662ec8298a7af103c7e953d582260a629a7c447269d4f4e0788f56a37b0b7c0b9810f27a2392a76ecedd23794f469d1816e9eb3182c0a282d91eb1453e07a914ea79f182476453cd9d160bf472b509d881a427288cd11905ed1cc615187310b4d4f2e03181b8a7933d8430990f68d8b18243625097881a425c92c44c38c6a18042fd84c320bd4f1e2e682b11f0140f681e92430e0d4f161588fe68c870b5c3219060a7873b949964d9d88923b9495242f19b3a0bc46c846598cb21b4a39ac5d50ca516ae67e8da304d63642251c4a3063e1cd42d553c1863e1cd42d34f379b3a0adc6b8469f8b0a3cda0cdc69f03354efe62880f718d1022e055808b02d14ef6008800900f94eee008800900f109262c88248a37746ec8f183569b4f36946d382fd1b114ee608d8fdf086e05c27edc4131fb54d1616f801aa3b705e477646b78de63bcc0a0934486e31114790924f01e20c6c1b8814c822304dc088813c8b53369c8ed8d8e81ef03942c880f70d6e16a2339c0f70ce60c829dbd3b704ce098473853b79a72096c69853b59a0609846c750e9a1d20f429d9ce011a7e098473a436586ca0e629d8c0130032030a9d7c155099603148d985610abe3cec23d8f8ca75b03a40a553ab888a111c5c953a98e12119298fc40d263d3e660a08f989eb70edc05393811c9f393c06f4d839eb63c826aacd831aa94e9e350868123f611d412453a582e6043c2ea8fb4a74704ec09b8055007602429d0c03d273f12b40d24e659cca17ac735413581fe04d29cec59304a14e6e22180a5212a45b2272c28309c9126624c818706221b5c3514c83875a4dd23f0c7e119050d061f583f70681048e20983f702460d029ccc1771f053dce7b98a6514b205e485388aa9ee729647e689410b3605042248f731dd94e5e34687571e953dce0bc88ab20b617045338a550c0a111c7b98714a18f299c2b390c712814e563229392a483181416b81410d2e0bdc1fc9240a727103418e53918de63e1c1bf45f1882a0ac42f8538f888e1a147bb902d1b023e729c6c6830e9640b47848d8181e236029c5c2db061144e616e85e122714e26138937f04aa00649134df39baa37cc0e68dbc9aab35346a881e31aa9365615382a91169342e68582651bed1f866ca87e1044233026cac22704463282641cdfd19061f826c1cd8303b207546ca4d839b0607746bf5387899e448a7d2c60d1f49147e28f9082a70b03d439f5383821e05cc09d50ef8de63bcc8775381887a0edc232536d88a2) (ReplayFast.packedGroup 6 0xa46bf4027804a369400184db043e02bc027819f21fe06840038c1108f206e40138c62809f096413e827f18a231dc63580298bd600a2013c1d3009d00966d28003043e19940138025005a137c07c84a3097606fc24f821f03ea4fcc61481e5185e06b42f58f3681f306fc24f821f0432353461393f303d60c446c38d5f1afe17ac25d8f370359009e6d28003043e086433280f908ea12ec18f8d4d18ce357c02181eb27e635fc6138d87004e0964135825f226a33e46be847d01d63ad4147813b02090c7e07c84bb08ea3694001821f0cca11c425184db03d2358c631804327e6359c013825904d6097c89a8cf51ac211f40758eb52102041207cc1bf1b4a127c001821f043219941b680f91a9a319c188804303ca4fcc6bf86691b0d03e61b6831f0006087c26d81e918c603e466d44db8cca356a1b6c1bf06da000c10f8665035a01cc26d81e909bf02bc63044db815e318a251c471184607a4610447183de07d46a4436d893e1a8c35286a6863f06fc0278003043e086433281e5062207d463091e319b10c466a68c6719be00f488a41e59842304460d80f980864452027c4bb067200b424f8499030e14b48fa4029806a127c02784a327821b6c29584750e42136a013c5eb093e00b40f38027062214bc29685a50e6611c2013c6d90db61b5439085a50a5611c2001cd6f000635cc24f8027066e19946a5852301f207946bc8d710052067c0d08047007a12b467b8c25234635d413581e7024a228a0f2c65b096e00a40d180430b4d03e66b881bf000635cc24f8027066e19946a58523005201cc32d93dd21fe07a46bc8d75184a35742f584bb09c101ce29193f4809f00d418f402986da09f401a8cf68007009c19b86651a9612e40258727034e06fc12c8d6f0052309491191f303d635d46b58d5d092e15cc25d84df1ae21c749f982710d421a046bc8d6d0b22000a014cd6f0cca352c02580291af24fcc6b840298cca352c02584b90e4e06fc01383370a4601cc6ae81e903da4fc46b58d7527de15cc2f58d7108e21ad43908cf70cce00a4092804e80e719946a5804b0972069c12c8727037e009c19b805101f233dc014812500e6198c0f28d6d04e235c20f2c0e5274d03e63328d4b097203e2013c6651a96009c36340f98d6a35c2013c1e50cca352c01381f71aea07a46ae84bb01f2125c0df85231ae2309419c802d1ade0db432d8d790cd317ac270c4e10e3e1b5c36e436d84fa33dc334831e804f07943328d4b0a461c9c6b980271aea12b49ee8c050346169c632804704fe0db467b8d790cd21ce2013c6651a96009c023819f04fa35c2013c0f9184a19946a587271ae60ce4016852319ee1cdc2d38c65004e19a46f18d7919ee30946b7813d024a09ac467466984fe19a46bc47378e4e35cc24f80432526067c6bc831f1ae219a61388d6d0cae35ba0f2c0f9184a19946a5852327e235ac9f780431ae219a46028727033e35d46b9827d0672079467b8d6f027a049445246698cca352c29193f127de010c6b58d7127e635e424e80f9184a06fc33486b5095a12e46ba8d73067215cc36e86db0e424ff423846dd805a0ce418f46698cca352c07c8c2519ee19a4363cf011ae519a601481bf0cca352c29193f127de010c6b893f31af21b1c36e86691ade049432b804f1ada0ce41388d75095a44d2363c0290cca352c29193f127de010c6b893f31af2127418f8739067214bc6ba84ad034e35bc12c8271024a03dc6b640f98a464fd43328d4b007a148c87f91f303ea12dc25c8d791ae606bc2d38c6504e209f407c41afa77a02aa029c053035d013e039804f222a3372332c21d1af5196e6f19185096e460c89a81bf004a012c01e866527e2196c9ee81e90d8e4ffc6d8928f1aca12ec02880730cc61a848fd46c7843e33dc6b98d751ade357419c8027024a014436e866900e519960df8c5127de31d46388c1127ba07a424f8c7318c631ac19c84bb00a2049403986650cd21a9636b86c7062214b426f45a79b4231b224ac5851e6900ce8ef8d9f27ee169c6d0865b007a488c0fa90ff23e64fcc393825904fa09c424a8033043e35e46b980f999ee35b46b786570d4900ce6d48db519fe36346cb90fd006603e232dcc2d043e30922d3cd9f27ee12cc8f98c3081f3164407286570b4e0c8439b80a90cb603e28f9c03d2495367e6cf91df9af6086c6ad4f37a3e61382783c0a7014622326cfcd9f1e0e477c25b8da504fe4a5a783c4b727ee17042dc81a127ba0b346d0853d047e43e42ff85d91e0e0b9479b8d8aa52f18ac94b853e9b3f4fdc6cf93fb1b425004a02c0a3014e2662a00d40107c21c9c0259403a19e1802a00c4b3008e068c0fb8600a7f74fec9fb53ff9b620ce46d453fb81ae4fec22683df0d6a12e41ed4d9fa7ee367c1ef844d01ae4fee8ef853d0b0e36ba6cfc04727f64ffc6d084b3034607dc6c88d9f0bd6368a9ffc6b5095a12cc87e53fb843e4fec6bc86b5095a35d49fec5eb1add43f66da90fd1b6136866d093fb843e35c29fcd3f918ca085463053f98442085c6a553f7815e31e46c482171af54fd69f880af27dd4fce13f9182a7e34fc4112821f1ad54fc66bb82171b094fbe6338c75043231929f6c0a319794fae11a8a4c8e830a8c3a0514b8e4e0f82889d38f0d9542262208143014647a42324ecd87e20fbc766437f8d32)))) (q (q (ReplayFast.packedGroup 6 0x35843848fa11aaa1f126b0c3150d0a3ddc6b04d6b862a0b4c6b18d651ace408c436cfdd10d9359e18a8fdd0f4d35960908d549ac704846aa814505a63efc04086911eee1a1418a87a11ac340b47708f089abf003c010801d002e20cc87187969abb175422d8e67062a3f7409082ef001e00847a1810505920f742168da502ca193a6aac315001e0084919924f0b8204126a5c5d91ccd35262e083e09a6b170439b4d13889234da67fd0d919ef18340f24cf59a12344c12e82611bed337e22b8e6699bb07e49d04cdb8bb2336622e811b1ccd10c62188408992b3254110821b1c453256651821519293246727846098ef01b407a82ab1f552eae5118b9d02222eaa639c1ed0a8903e620a82ab01f131c615482ab115131968da939e8dab11341ed459182121b522a2c04704fa067a1f7c593273a3bec94680211d950dee138922683170c1c18681672569019e16d813b00ce05dc5558aad18ca254a033cf8305b62aac09d82df00ce31dc574406785b604ec5568c7105a20b6c4a983bf0c1210fc227814308ca1c1c38486bf1f0e0dec3428f77279e062c849864122da40d478486210b2220041f785d10a8a027c24e80670cb931b66388f8305b60b7c1688c6d155631cc63bc965077e42245344c738c1210fc20685cd077e4592638c13b05b62ab47c18c7105b60b7c1688aab12a6110420683bf08c21c1c7c390a3156531c616d8ab105b62abc22682db0b723f047ee831518e218d47f1860f239e130c0c6917923e21fe2638cfdd0b720b142fd8601006a00fc8794c6d82760b6c5564c6594ae30ae1df9088945714a44ac471f88a20d84374871e82774e6409d48bd993e320410a8c90856b0ad4450806d14550ad6035806f117904ee16d8aab02760b6c16f82d118ca05cc16d88b905fe0b6c16f82d11566254c15a8ab127ae30ac634c5cb1e810ad63ff82b4827704ec16d8aab05b60b7c6344c6b820204da631c60b18c531a61688c659566182c55789530882318e8508f89238d3146168909c985303d454e413b985204ec6d242b5856a30fe18a8fdc985f08b46ea413b85b6254c16d813b1ece30bc45c840f14ae4c1c0518c318e121a148b64c2ba29e2a4209dc2db05a230ac09d8c2f985e0b145584c2f806a2ac209dc10f027600ec16882db185603c422082fd185e1c242528c31058a0a049b18ac898632a9403b84f7033e35545144c2f828611048a84c2b8c1203c40a1902d0d061a3435f8757057e081c6158a56985b4c1c1f4909298571104001862098530b6c5554c27a3a234d2612c1d51c29308e2a483f498433ee436e42f386f60bca60fd01f129d306e3068ec28e7b03d439e4c11838639422dac5b527c9233e2e682a526692296162938a8ec7176488147618012069a2d4d0e10b511d3633293808e7302949c08edf02991cde08083e08e67118c1f58f748e430ebc390437b9f0e1bcc2a483af06f51cae0a0874c8e430b5c0af471f8dd60dca38ec59b1fa1109e213925c86ff0b54999415f8a920dfc05c815e883f3d3c320441da19a0d842a487630e561d8406590b287f710741fd841f22611b762098fc68db70b8494446d981720ea4195810921b63f6a36bd1b523051b56209806d21ad1b1e22f814e8d4f3c449c346a5801a4d0495246a38042003c08292a48ce7247c790924f0cd301247ea46678282443c7a3815a8ccb3b7c81a466382263c9414d465b82264ae232bc0b923824d9c9a445a78bae139c2ff45a584fe378a01ac44d1fba16e47e086010bf60c54255804926820ffc2eb85d3216a124c82f80348a6716ec8a344f1890a178c12a829889d300ec86544e180e230fa26fc44d0b723f2a26dc4f11449128e2e2936a88eb005c010811f1ccd11c616e829c86db175427485fe83b3385c0ec8e10866f056438383eb08c10c862ea87352276193a18fc5d5279217fa188c68520690ad67ee85b9089a3f8c84f428f888e4e120f2c01d0042052c8a241af80d63eaa0d6cde3236e067a088c4451ee503e60a081091f5103de0a08fa680e705ec7c14053889a1834299404f878e247a025c5af1f3500d62898630805314442bf9098804f14442bf853a800719940018d5a804b12ec0e88052800700946d58027000608646c4804b0972069c1388727037e4fcc35a821f23e607dc0578c1118d631cc63b8c5118d217ac09280e50569009e29180af0b4d00963328d5b004a000c10f8027005200b46d2849f0006087c10c8523095a1ad402793ef18d631449ee812504b209fc1388c7718d24efc0728034809f12b435a802d093e010c602913527e607dc12c82711afe33e46c38d7d024a039407b80358a5e19ca014c0250006087c10c84db0052309c608923d185500a69118027815e31ca012cda50006087c10c8665004a0ce401384df005202bc633402984fa00d2013c02506720cdc00182190cca00a46798c1f19f207d401e8026805319946ad80250672000c10f852300524fd401ad0ff015e3042014c02506720cdc6d28003043e086413f80291b0e30bc01a8c768053009419c83370006087c10c8029185235fc635803583ea00f40d740299b4a09c412c8035004a0ce419b849f0006087c03980af182231a40fa865700fe0c84090852f277d009e088807e804b3694001821f0432199401280271a9a319c0218f0f27e6096413e8d8719f2) (q (ReplayFast.packedGroup 6 0x1a140a9847181461f7a20dce391cbe086474f43f3828640d21abc44d07b901e603c8356879f48cc8c2924e874f117c0bf435585c24ee2173c61f1eee41a20f2c45b0896183480881e482770c5418b83c706a901a6034880707e604ec1738c3f08360e9c23885d5001e005c03d880d075a122c24384fd037a080c1e7855f0ca6140e74d82ff1b5d13f62ea848f00420b749a38299236609548a18275220111c62ea8487002e06e42388802874f04ec0078017083601ec173880d187e0eb42ea848708fe13f42ff83a70ab6140c2c08c4700da01ac3ea455b82760b9c2ea84fd0bfe122c243855a874f20341d6848b090e0e9c2adc4f90abd0e9e3bd800f002e01ec243847f0a061dbc2c083a688370b9c2ea845b0276399c20d84fd8042005c9a3865305be047a20dc2e70baa3e2c8d943b1828611047a48383814647a2173c41b02760c541d8841b1ace20341f9813b07060b9c1d6840f063a1c1c921841b062a42243d58fdd19b620da20dc80d05ce0eb41f9813b070610fc89b841b0f1642243d5441b85ce20341d6800f0042007400b8cdb0f2e42243f143a780de311a173c13b07e620341c182e707e6336c41942e782760fcc3c0880d001e007400b80c10f8a02e44248833057a21a48b3807b05ce212a15ec0b90c160ebc15e43838f1221bc1d687a9028611047a492370e12208c3428151062a03c46a4437999ea342412f82631a1509ee383928282bf32546ec8dcb042e321209dc3f300d2203400e80170276209c91d8cdb0f7a03040c0921c82770fcc406848b062e007424380170276057c13d88552476176466d9103018215941c183cf06f20eb41d3438380ee13f4923437998162f2c9248ad684f70b44406800f0042007400b8833075a35720afc13b07e620340078021003a005c0af8833075a09ec8328ebd080e20ec414926305b2195a13dc80d07e604ec0af8833075a003c2458021003a121c00b8aad0706498c9d28173021e20ec2ad8ec70a920f3c6d6415f901a122c2478021062e0074243847f002e044c42a923b0bb2336c14c80c104aa410c2b291030a720f343f78c0d179a0de4604413b801e123c010801702be04ec40181130bb2459c7e6829900fa095413d8138880f007400b8173021e08e6061816e8277057c1f9880d001e008400e801705a208e441983ad0276101c0878f8b24c6195c414413b82be08e41f9883305a220340078021003a005c3fa883b0c1620b420d813b24c5106e21e8361075a11440a280b90dea4d2c1f2865c8473003c2438017022617648b38fcd00fa06e4331813882bf0fcc4068317047221a441983af10aa336c6b2886f0f8a0b440af4239901a003c010801d002e352c6b28aad0fa60ebc11c838324c64e940b9810f21e205bc41d8065016a15249c892d48707106c1c182d90a861cd441d4d658916123c243847f02261764901829c9a9720341688d4b02e60bfc6b28c03247535960078021003a005c5569263075e106a6a5c2d1101a003c010801d002e352c55683af1abb106c03392629a97123c0108487002e044c91d85d91ebe06e414d825504e6300a61fc3f3101d196e2ec8f5f0cb6198c7e6487f8eca1e84223886c8ecb10fc6ae46f9828a050c3c546958756218c43f8d4b0f52050c9b6925d07ca3b721f9c0691aaa0fb422b923b104d0fb692a8d54870304241f642e780da307215ec6990eca1a5437c854905b24dbc1c04069862a01a417382bd07633f743c342bd85ce0ec422b8c3f07e60b4c177880d003a005c91d883708960794060860d0579358e2ea92ea85cf30fc1f98069101a0b9c22a877c85cf0ec461f83f3101a115c91d82d3001e008400e80170f2e111c17387f5020e44943488f771793409c2cd8f0885cf18240a2845110760b9c1b0882c876330fc1f983b100d21e04177880d003a005c0c080c101722f2491d8832987f0ec4034845d187e48ec4198d5f82ea3e0a5dcc45106c2111481a80a5015a1a0c5dc86e89a97182c304887e987f35543c047cd8a46465a1f9c3b100d2003c010801d002e1f143b684572476498a1d8c80d187e358c6b283150f9a203461f8d631aca0ec46af87f5020e3dd477987071a950ec6169880d187e358c6b2903d07560ec41f94d658c1210fc6b28d6d05a605147c98d6b107535b60078021003a005c9318d6b85d248ea6b2c5d5087e320c3848f771f3a166c2fd4d6380d21dca61fc069187e1e343b94d61873e4db43839374987f01a44068c3f0ee6182422e810f1cce320c3838f871ad530fe22e8069187e1e1c91d88369a97352c6aec4411acd352e40683ad08c91e3608787f487e70c547ee887680d33574034880c85cf0b541f98ecd0cb90af605c82e719d901a6090806905a60af48118d631aaa21b215ec06901021a643b282d3001e008400e80170f52182c32087970a921e8c7a882ad0ec61e32034c7911a96050c6af860b1aca21b420780691f42110415187090d0a3eb40a980f30579357e18a8fdd10fd0af638986d10e0e3e1c35f814305aa0af415f864108a60bdc042850f0b9e085c981486d862a21b23e6c00f0042007400b8fdd0f99352e0908d4b1ac21e2a6a5c45d1aca357c08d8d4a9abf003c010801d002e1e5c18a84471abe20cc41d80f105aa4c5c7bf4d6b8b96176441d82d508a535760908d5d1ad61e2c61f87cf1ac3) (ReplayFast.packedGroup 6 0x140a187c80d0276052c220840d075611843838f87047242243fb42f388b60e9211cc60b2179052e03c88108277203c0028069061e01e409d814b084e21da0a5c3f30f4504ee0028069101a0c3c179813b084e1e9c304814b21b21be43c5879f08860e020a5c7a70892115c010801d0f52185c0a58177235e1e7a09dc13b07e60014034830f08ae008400e80170892109c30b814b02ee20dc16d811b047104ee1f9880d000a01a41878315001e008400e801721b204ec3e79233249e041414080c122dd0fce18a83d7a466493c078859b0ab50c3e6f58d1285e70c543b59233249e109c0a180f10b361e1c78484471f2104ee225845719fd01e603c813b101d0abe3848685062a0f5c430413b8f2204ec002880d05e6110420683ad08c21c243428315061e0ec41578a6707af41b4770902c861f1e2422d830f0f0e11341d2d34519ed0c3e206939b0ef90bce40685cd0f22110420683ad08c21c1c7c3860b0c7a15342a5856705e620648448441081a11843848f77061e41b49cd85a10b3a188429887250ece11da179c13b055f113418a800f00420f5c1ee413b80f2203c09d880d055e1e441d6840d0882118438382f30f8243ac2f0882c85e71104179439d8e36206a179c8630e361f02157c2af000a05cc63642af880e001209dc079101a04ec0a282af081a4d2a157c1110f4104ee1ce8079000a01a415787c508ba04ec21782f31a6d0abe1ce880d000a01a420692830e121a141f9878b08ba04ec21782af1a6d04ee09d839f85be392a1cec80d00f200140b986f90f161f14206866525050abe03c880d062a11341ee80f105e60e8c15742f3800a01a422e810f268a179416d8406855f1be43c587c5014a45a203cc00524aa01e209dcf97073901e603c80051f0605dc3d74079800a055c03c813b003a00840a58457062a0c6418b80172466493c22486a3084e0a0430b830705ba047c76c413b800a3e0c18a8487002e08fc18081b92466493c7928295100500161cf8005100e01a440682f302760abc1d281430dfe11043848685091f0544078831507ba0f84226859b20da20da1d2c00f0042007400b8796855f04ec027883282770abc09d848f0ed60e942f08cd91da21e2a247c31502861bfc22087070e121c2c84b8ef30d0a1bf40a880f1091e0ac47a887af19b2172c98b85f0891f1e2422d85e11cce33640838f750ed904ee027813b0bc21e041588cd91ea21f121bec0f106ad01e618a800f062e005c03c413b862a003c18b801700f221bc9e2878080f304ec1e38078855f0c5c75e8855091e0abc3d087a920a21e9c1be879e855f3af427e92590eba1a140a18fe7055e40d43eb44fd9d7a123c43790511a25123e1d28441212e413c3ed43a5a7ce1ea2179c565073e201c034880d074a1e843cf8315249e48cc3d1848b091e11fc17987a71a2614dc2e485290ed60a041588e8285e708ec18a924f084e17140f287930f520a9416a82f2874b15941cf880700d22034007801d074a13f443483af079a215c05680a5199913f618a848f08fe48cc9278d1301e2166c2e482810ab6127c3c343a5900e15941cf880d001e0c5422683dd00420f6c2e2810509fa197443c886f20220e9227ec2d51fce4ccc11d84fc8cbb0c5c0f28855106515961cf8807101a0c542b286ff08821c243428fad01e20d5c22086ff0e121a147d680f11eee050c18a83e10b363c2432bd03510c1159620687a307564d649ca87090f523ddc2b287a724ba1e7a2b2c315001e008418b801d002e11341ee83db0b8a041442a8796873f00144038069073e203220fc0ad1fb10e7e18a839f10d648cc92780f10b36107c43d87a50ab7111c81684538d1a1d5c7ce441f884e344c0f2905110fa21cc11d860b05aa152420f439f8ab61e940a1845310f6182442e8d61073e0f949cd4453862a1e94220844d07ba03c47d686830d0a3e1c3848835220e21f4231860b05aa0fa4229455b8f0a0c5400780210ab603c42b2844d07af0f5c1ed4565881e21ec21f930720ae1e922adc31507ba0f843d2843b089a166c7d0927f10f513f615882a50f063fe4410449f85623a1a213c315001e0084919924f07af171408243d58c1211441b08426874b1be43e882d324ad0e7608785e4800b201c034880d074a13f4002879086fb49643ae8f77062a110c9648f4a800b050c228800f003a005c0568005073a21741b0844506fa029481a887b1ee61a0c30487cb17721ba40ba807b0f0a01b45d9439d800a003c00e80ad08a20c54405836106fa48cc68980f1088a3eb43418143014a02dc2ad878686fb079418a924f0b8a1a8a002c565000a0df443182d5266608bc3f4437d888a050c18a90351ee61a0c7c392590fa248cc07880b70f12404468940b7856201b47d54005801e007405681430656114418a830f002e1da442e887d06c20e7422280a5206a3dcc30586830f962ee437986e9258205d41be83d507ae2f145e1854d0a9601ec3c280b7093e00145d945659016148c0a185650d8d0c46188875c8acb0d841ce84451f2a02a486944fd874a201c034880d109a13f442982d5266608bc3f244fd8f3a050c228800f003a211c05683610746111481a80a51ee61a0c34487bf0dde0dcc291855b10a2404427e455b8c122f1c37444fd89461a8a1d2c809101a203c1d2879102861104205831d0e12))) (q (q (ReplayFast.packedGroup 6 0x840078315020a0f723b6c7ff0eda1e343dd476d8b7a17541688f8d14b6043c21884c90e691dae8aa92e08deb111c301842d0d0a3ddc0a890630c3d1aae38c83dc8c9304445a144bd8d5612f430682ef0592276416986f50c1a19249448ab08c93183406e88170c26185432486f915d61d9627585fe8df30a9474346f58c963a5a355c60d05de0b24306905d146112f617786bd0d56117c0c186150dea0b8421b811b02e23c742f0829f0c1a0bbc16486130ed60a7414c81b30ac64aac01084930df204e425e81ef0ec91dae2f0845b053a1da602e84cf03711d9e11a8a308ecb372453346f9896612bc15746ab8dea1af4355860d05de0b2437c82e1086e046c0b886130c2a183478e8ae102ea231c15180f50ea64aac69947539d1239d238dc6cb05ed1be637a82e10d7a183417782c915c205d446382a31d011bd63068ab08d7b183498046ab8c1a258a18fc6130c2a116c089903b06da0c7c275917b1e2d18f693089c28aef1a9c14e419b8942066c2984537839a422a27fc1ff038e2892146c28d20f90ce619c869a897b07ac90543398d52486a016c3390059121e2bf85110abd11c610c8c930d6a315220fce5d1942087c710439da62248fc10b8e30872b4c4472943938726088411282171b990e4e1c78c87042a325a1c7c219044631ea1aecf0109ca0f6a1a0d2a9040100761348a60802f005c00e80be863b11641c78438855f37bc6ff8d0d04d234f2104c50f097a1aac10441e5a50a0c720b1c8bd02c6375410b8dc682c7088410d8e1e81c34fe41a040dd82c6203c1ae881503ca0e6c06e881b055e4e5440340dd862e001418c80e10aaa0e6405a81e5078620241c9881910160d7440a8163101e10341cd843f08c21c4c338839501ba1e421cac0e1000a07941e1880900da1dcc883880287270e4c07080051016003c18c8317003a1e4405680a5072a206c2aa90370732059c63c439583ca058c407835d102a0abc403839b27290abe070800503ca0e4c40583c31012003c00e80170f2202b40528c7902e61dcc03d82ae87270d7440a8163101e0014070880b087a0c6418b801d002e1ebc05f83990aaa0e721aec0e1000a07941e188091016003c00e801706ba1dcc03d806d083d07963c88163101e003c00e880b015a40ca0b1c0050ebe038640581e508e220440f288190a5211fc2458537072a0e4c0708315001e005c2ea8cdf02c6202491981310ee601ec0368c4882c7001418a8319003a3b4c96c8163256907960708393062a003c010924f246617140f2810488e3205440888190a5211fc245853701c20014007801d090e1e4437a83c1015a202427f80a509a6333a1cacf8301c10e4e00280e1062e0c6424584870aba0e4c1e08809002e003c1ca877300f601b4405800f003a107e3c880ad208d0e56070880b002e007431e80bf001e05d420f879086bb001422c923b10050bce11982f281c3204407082330fbd03864078811077e15dc40a80e1016a1e4443f84711f1d038640780e1102218f440593810e1a1cb41ca835d103115de070880f10220efc9c987130e1a19c439687910d7a0e5440c857706b91af631e8577816a3afc4054395a0fe200a1aec00506320c5c1cc85430aee202a070c80f10220efc070881506ba1d94232435d8d7a007400b835d017e336c401435d8e1a1cb4408800506320c5c1cc863d0a8615e426890f881c3203c35e8811077e001418a8319062e4e4c389870d0ce21cb437c8395072602d42a180e10af2019426884d306ba202237cc807101e0e6c9ca881b27261c4c36886bd05f6200c15891070ee51bd64088005062e0c641c9847f1e2a202c3c8800f003a02b41dc80a519951af6403823b1021126652d8aa2805b00b424c418f831e4eba351c3b727350eae22183aa874f055c1d3469582264fa2332c5e12315198e2ea86bc86f70dec32ec27126fd195e22093aa810f1864043463da49a001230bcf0d09063c722f2c0051ffd167622892c08ab315649a3456582024bba2a6c44920dd152e13e80470209140e28182dd1521140e2ea86bd21f21fec3fc832089fb175c26385fe8843111427e842308424c6481a44fd888a02941b992f90dde10943a98620891f050497a4477858a2a82213c5a5229503be13a80ef1df5101e79c84e283c7088c1128c6083b337d41128c80838f07640e38df3039207446ed41d983c607640ea81dd1c25078e6de8dbb03c636fa0e3c1c1038e30421f9c5171e6106868e58903077223d20cfc1a1033e11ec8b8416da1c205b21f3c4a123d90eae1d1927482db05b40a4820a874b046c959433788823e62115c22b1fed0c3e18a859b0b461cdc3c942f38146037a157c06d18310a0e1ed828307b909ee95e810507c5057618a800f0042041495e83e0829705040ae413b88164344379827a80f318149a94069888205041d680b907ce470c19b400580d220543c8880d000a04ec20681430882052c1d584610e0e1c247c38685047201e415787731fde110418a815101e2113417983e30b8a208a157c80d0276052c220840d075611843848f77061e4974157430f888210341d584610e121a140a1865680f3203409d814b088210341d584610e0e3e1c11c80790d2a04ec406814b0756110420684610e121a1488384410286123a03cc80d0276052c1d5800500f2117c187801b079a) (ReplayFast.packedGroup 6 0x184c22d82510e9e0c7a1b6c0e50cee14644a8860d05921e6c3cc85d50242184c30a836d0bfe25f4275893500fe0a9c270467792a619dc28c895d07db0b7426e83ed0c4919de07b840f0a32197c9b2451992a2146438c867721b2257233bc6770a32257233bc9610e32247c1cd842d0c1a184c79480f102420aac3b68791124e3f84967892312422494036832b024e19dc3798f530a864d1c48e47918c2610b43068f291f0624749a3815d068612c47438e8d1d220c0c2b98e568edb10b430686131e5203c407b82ab082a408433c8f771fd6110c4ac471981ca255228cc51912a1191e16e85e120e1146607b89610b46180c7b144bda68e15541f8c2dd0bc210dc08d907102e24ec42b143978e323f321bbc4b10686162a190c6130e6a43e4331851881ef18344b1843701ee0c841cf879e8643183419080e501ee2b04306842d23b62b82190c60d064227621a1c4ab09520f6a190c0f70c8e184c306842d06420ddc39a83430bc213d21a1c3770e6a18341a186850e124dec2068b5086871cd4309860d085a0d0a1bbc60d05ba2ac21a1c773221d0c860a08441089e03dc32380e50c2618342198603085a210c4228b3106420b4418f8b751e5203c4887931f0cce1a0c1cd83f11de61ba40a58377016a0e5c5b443218c1a039459880f70c2610b43c18b7522ba3ca207bc0f70eda1e4207bc60d0f3e2b847c18647268e1e5c25e879101ea03dc39a82ff064234fa07bd34701ea18345a88415055603dc3d081410212408433b8ef302b202d41a1913116851e8630689fc81ef183416880f713b11e5e0728797097a1e4437c90d90f411e4630688c68e9f10dc21685fb0bfe13043a746478c8e18343c888c68c8f1e8c32343dd84ce379a098c3150fea04c41ee47a3a1f2130433186130c2a183490946478c961e9421b8e4b0f46184c306842d0c8e1df45a5844113fa2d44206911d1e511df634a93791e9a0c2c07591fd0279191e3068ae10c9610dc72586470c96184c306842d1e5203c43be81310c8e150c30687a7168641d44fe910f0d0a1c2431c8ac88f4f11041d680691442050c206909502a11e96072860d0f2223bc3258b310f061834309864b1662191c21684f48f471e44323864b01ca184c306842d0f4623bc598878309e91e8e216860d0f22476c46347a18c1a2b823c8c7910c1a1db45704791897a039448f87a10f2203d4323860d15a611147f786871f721e8c5d4841505562da481090d914291e8e1e083870862041c09586dd17091e4630687910a8612f407286030f4a2d8486c87a314211e960a184450b3a1a0c7f747a38212050c8e1931d0d06105c7f744c988f210b41b383db0026039c191912282bb10b430691b102ba191c30985c91f1a0d9c26480e708611e86090879f085a1dbc306881722722ac23cfc0e50f2f183456047918eda18343c48ae082570aac09547898736247a3b6c4bd0df311048e446bd801601f231cc441094912f63068a9e81db0d8481a8c0122ad039630680ed153e03940768a9087134bdc74340e581ca0b841c485e10c1a184c21684bd09eb1df479444bd886e039438182ef03060394170879081cb0394076895081cb0e240768a9d088e12f4076860309ea1a143608f77279e187c35e81211f5a45b4017c0e5005e18e412446bd8d7a226c1588c4f271e279235ec2ef010e4e3c0bf44f5897a03b438486ff0d961a444e58a9902960bdc27a92cf01722a5a25ec0ed0df10e2635e80ed0df21af416887350f06178430a8437085a116c381811b02e21e242358409071212f237cc2d313951af630682ef05923a5c35e82ef0c960b843c6817a89eb08ec54d44bd89920e447f0855e81db12f42ea86130c2a116c27a81930ac6008407685ff0cc645ec24944f5897a198c3cf87970c1a0bbc164876d0d7a12f437c85d50c26185422d84f52682124c2ff917b023605ea3cfc60d05de0b243b686bd097a1be4010800f020a13d23cbc60d05de0b243b686bd097a1be419084f48e3312a42ff44f59cea3a1c12e8d3e864317543098615085a116c9a0876f0bf616f424985ff22f60c840b284f48df31754309845b0df2192c3c682510e3204c42fd85ff0fea45ec2548f8d031a3e7a38cc6130c961e3412885d50c2a10b42ff83dd062a4ecc0c687188df31be469d83ef1d2a09ac74043ef8c26185422d8e8104ce09746fd8e73031a12dc12883ef2476044c26784928df3184c9558e731d02097c12d8e95230a37ea25ec6f90eda12f430682ef059225847438603088e1e5c30f87550d16184c306842d0f3b4c84794479784d6097c8169163279d1e4e8128f088df3183417782c90df11e3622d934d24760c7a3c3c2d311311db6177876d0c1a4bfa3b6c78d0f0e0bbc0c1876d05a21e46944811b086e05c42f0861524891e36177878702f51e2e08b83668f130bbc0c147878eda1784168860d0c2610b43be8f290c260b443b685e10efa044c14f860d05de0b2430a845b24764a3409c84cf092616f4157c2af0bf91e162fe8139055f337415747838bc2044c14f845b247618923bec1130ef74aac14c477381e23ca23b6c76d0c1a12f4309842d1e5203c43b9855b12a51dce2d18aae8edb175430682ef0592184c1288615085a1db41ed83150ffe17f48bc871989d61c623b6c4bd05a61db42cd89531172050c8ad8f088edf)) (q (ReplayFast.packedGroup 6 0x45c25e825104f603b43068481031a4d042e483790ff109ee072811721b20b7c076836d01ee050c39a84bd0aaa10c413d87710e2a1a143848831105e103c941882a84f710b42ea80e5022e0b7c39a86130aaa001413d443181ca045c16f87350aaa00142ea8613085a1fe413dc5191f3506be27c928a822f045c548811701da22e4216827b0baa146421980170c26045c1b680f7035e10cc00b86130f6e13aa1cbc3eb231909ee309811701da0db40a180f70c1a10b413d8fe1259e3ca4078902d0d063bcc1cb88cb233627749ae8158872f40b434486ef072e237445783ab11b50e5e81686890dde0e5c4e089f5075627ca1cbd02d0d061bcc77980f902122d043a48b3284f7045c076836d01ee180c548827b0862180c1cb827a898b1834166443181f22aba1cbc9fb0e8a27da13dc8e31fe2237a007c021001e0c5413d41af851e0b4439a93711f35045e07282dd09ba03949a38433002e1784309860d085a3e6c1cb81171e5104766598cc7056e326208bc0e5268e184c21980171f3617840d78397022e1554076860d085a116c2648105068649cc01d811d047e081208ec0e5268e184c2f081af023a154c16e81b925190fbe00390c8835f10cc00b81af01ca0b742f086130c1a10b43bd8f28835f03949a386131f3617842168518826303d415381ae81db10c407683ef0262039407b8437073e10cc3018ff1002e2abc30990f90ffe3d82076c0f706da03941f784310a0603b2218c0e50262116c2f082dd02264d1c9bc86951e9a154c2aa801301d606e497486a681db050c0768af887df0394098842d0c2618341f784310bc20b7427a443181ca10b48ed8aaa87df10b48ed8437073e184c21990f9002e0fbc7b0432f9bf209746f6415b82860efc0ad4321876a3b7492e413181ee0db407281310c1a0c7e1668da4826310b48ed813105ba192c17f8301063e2ab421691db088e180c7508e5f0ad615bc31087551f62119454c431f8c2609445568aab088e3a1c7508e751cbe097c2b5825d0ade188c9d44131863e0c841df832f02624d34556432f8c2618342168f2925563d345564321864210b48ed86130c1a0cbc21691db02620fbe9a6883086430c7c21691db07de04c42188143077e2c84076c0ed16f904c6216813106410fbe40f83bf10390c7e21691db07de04c4190934d02860c7a1f7c3ef086310b48ed86130c1a10b454c832f865e3ca21f7c42d0286111c309860d08ca1c24342877302a10cbe223861301e24aac8168f4d0d1a1d5c7f58b48863f20c40adc44708ca03b637a870881cb056c07687190baa183416480f701ca184c30a842d104a0c7c59688270a32124c19784310eca28fc80184fd07de3a8a197c5d5098a0cbc2fc8b270b36102c9b243ef89ca1aaa0adc76d01da1c6430682c906da03dc07283ef02b51386345903487df0394076871905a21e0c41288270c49056e270869102b50c7e22d831e82b710b4235839b1e0a050c22d882507de1a0c0ad831fa4760c7a0adc5d5085a116c41389ef02b64d7c0838b2b08120cc428c8f8c87df050c8169035204e0fbc325878d165113860a184470c061a143608f770f263b2218fc4e1063e192c7a6471981ca1c6457880ed085a1e44776817b0baa185421b811b05c24f8238cc0ed0c1a0b2407287970f321de43bb8da50e3205fa3ccc0e50f2e1e6455d479b83660a723ccc0f7229e0db23cbc0ed06da03dc0a187970e2a1a343ab8bc88f2f10b4776817b01ca1ddc3bc80ed085a1c6477647918eda0db407b80e51576453c45d477d8dea467a38cc6130c2a10b42ea85190926116c3a7871920511db60728a928e33059439a4677801242b21ccd273254d03b630682c901da0e64229c1831b490e663068613085a3ca4955842d0c06183430980e501ee0db416480ed0e32441c08985e10286111c22d8f2901e2054434287090cee1db441f84530b360e641ed445381ee0db43068447028610b43098f2901e2114c0a8476d888e050c216860d0c263ca407881510d0a1c2433b84b98d1a1d5c7f543998732133c8bc84b91f191c660a184471e5203c40a886850e1219dc5968ff1165d19de5838b7d160903b61b680f701ca10b4076867708d50e6608983988cef2af41cd86130c1a10b40a18719088e19dc3aa868b0f391c6622390350a52029479f4677a6b62d7a076c60d05920db407b814301ca184c301842d1fc24b3c33b871906da03dc0a1844701ca1db407688eb16ce31dc5ac476d96ae2d7c63b88e881db114430682c906da03dc0a184470c0603b238cc447119a2c0c57f84511e5203c42748b0102a20d840368683176a1ba233bd2cf088e10b4782867716022c0c7b989de8cef10b4235839b1e0a4b3c7f08143088e184c30686030cee280c500845106c2029481a86831e520dc437492ab24e62f645f9825b17f119de33b84471ee62ae233bc6130c1a10b422d8b290bc2044c35383999e524aac14d431780da412200bc317000a005c2aa83988a330d0c2de85f889d73d8487c436d92a60db4443871905ba13ac3be934689d7254428c86770e3203dc275879105ba1db23c8c979232625da3b6c5e10a321834275842d0c2613d2275c42d026213ac190934d0f2913ae21687190c2643e4098861505ba0bfc3ca84eb126631949148ea28cef1c6421691db0a330db444344e18baa) (ReplayFast.packedGroup 6 0x189c315808f0606189468a8e0d17be097410c8e6f1ba203be077929e811f37e49db8bff1df6023c3b8c00b01551dbe35a8e568edb09b469082151a311d961338d250442088c10a8c5d1a863ccc68e4757a6621d4e3a9826904d634523a9cd3904da37e23a7c60b0cea245a058c11d058a3ebc7e082c5023a093c005801904a23bd4325830305fe259c4a289790162057c0b182d9055624740b98888823b04744a94749844208947014745815e32f2311c3031bc1047617f811d0c56189c316864b06060b14311471992e224ec494819702e6224c1538c2e8e2b0aa4155891502e6220a378c5c30d6b3a441118df88c47188c35a89408d7712dc89a46b5a3aa301c04c86ab9e5a082a311d21112a2250422e86230b850f7635583dd1a551aae12d825d1a1d047617f86b512c20b144a8811d12810ade2e18e35042a086410b8df91d22469c65e411d85fe0c0c162811d0d5639c4749826504c634e415b8df88d570bfc14a86ab1cf239fc134826b1a6231cc6f646ab858a096c12f825d1a8e383c15bceb72105047635586bb0b86085410c82170de2097c15b8ea7023a469c70246f19cfa32d48d38dec8d7738bc12f8e428d5723843558e348d6b400c9ec46ab842a08645a38217056e2d3a128c251049e12248d0401d803a39b41318e8e832b0654718826704b6194c7928dc48d2b1a541338d17043a348a34ad15f1c3d1a3607784388ca7346c68b82231a09192e24d89648c8f182c16c8d410cea097474546259a4e170c133826b1bc23be473546239a5e1b5c3034613998a088c642460784524774111822119a5180e6db83031cd117e616e86948b570efc8a08eb886b30a54265835889cb015406280c30292392c9dd44a9899e482a0d2c4e5034a3ef479284a8834b0694272cd911b16096c12f825d1b46354c2728cfc895336446a9826719f90d660db81b90bc24dda0e2c4a906b106960d285ab1df6002c0e241a5808e4aac23e81a48be70efc42c45ad9d0237ec2d6826904ce3a547928d3a8b5b3a046fd825b1ce5166608a811b02de0e942788f0c8b2b003c818456f8baa003c3274563821e4f448424559801e358a281cab11ff62aca280c251273a16542fd40ed877214a407644fd8c0e43ec31044f5828240d2275c3931bba389410d8ca68993029434586f1217240d2262cf871f6230b225eccb51bda086c71744b984b6097c70744b585fa006a24dc2ff0035108e9f893ee87db0fb42118e4904b6377a211c26904be374a1f6ce551baa098c72243998baa41ea1b6c447212109be9278f231e4104b620986e31f7204b419e41c584f24a020aec49b03be3aca0adc479243d056604281c504360822098c5ad0b3104ae0018c751aee086c6ab40f9895a07dc28040f789661ad2076c423084a40241b940e582864412010c5c707bd003e00787f901da003c9a0836d0ee203d40c68193276e3452007c00f02b603b4072842d01f20084076836d01ee050c22386130c1a10b479480f102a21a343ab8feb118903e600780ed1171003e0ad836d01ee453c07680e5085a09bc00780218ede44e2007c0f706da056c0a18447001e456c7f5400f886603dc1b680e502b609bc07c82dd0bc20084095800f01da050c22386130c2a18342168a19123e3ca49a38fe502ba04c423c83431376157c76981b1073242bc10240f981ea050c22380f902123fbc06e86830d0e44e47798fb915be056405a86dd218a3b4c563426f82b603dc1b6844704de3fbc223868d0eae3fac557426f86da056c07b8447204e166c7f7868d260900860ad80ed01ca0db407b842d08b60b7c86c802104de0fb21f8c2ab15bd0fb68a784471fde12e456f43d7a3262312010c0e521b203b446080f701ca03b4007815b11720b7c3098437085a191c08d86db0ac64aac0b883f10042464c2ac838b2272242c9438eab11f1056e1eb80e521b22a641eb83ed06da056c07b43ed81ca436400780ed06da03dc0a188d50efa2c6a1ebc9cb085a183430980f706da03b41eb83ed116e03dc1b682d1088e44f43488f770cbe3e721f6c447139622dc16887730e7d0f5e548812b01da03941f68a910bc2184c216860d01ee0db407680dd096a3ca41eb86770ef601243ad44b5828622dc3be8a9887db0fb40be830a82571834166812a89030adc8eb4379a79a381c12d8e768257039409582d1060208a46d380e484f7050c22392fb1e1104ae095830901c904ae13d812b01da0db407b86130c1a05f41eb8315096a18942e4427b8c2a420c309827b04a2045a13dc0ed204e10b42f0827b0f160a6213dc6130c1a10b49558f2884df175439a876f0e9d04ae26280e504de1784095426f81ca0b7c32980ed098a43640078613086e04ac32383f102364a34955817123fa0e2c7438d3f188a3a6c09281a08257184c12882df0c2a420c08bc7531d2d003e13d80ed001e231400780e5022e12f413d90d906da03dc56f840f0d462cea007c48106da03dc07280ed022e0b7c86c84bd0c063fc446080f506f209ec306842d001e10c423c8ff10b46050c223902d0d0e1aec37e8fb911821054155812b04de0fe409881950be62904268823f251512060728117097a09ec86c80ed06da03dc24080f1205a1a1438484c916fa2bda264cb1d11ae103c3518b108903184c306842d1e5110c630986151f3646a21bcc61301ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4120cac163015612f408e849b05fe383c7928d1501ea29a4455864702e626f20b1c0ab097a0474162859b0ea603c49558faf0bba053c2208fad0bf604163428a650e12471a055c461060602ac082819507da058c5f58dd5057e1db21f6c195020a0c0c1348de0832b041405586290c5618bc1818e551bbe2fbc1f68764820b02ac31584610606065410a81051c662f943b282bf231104160ca8221042a02ac314862b0c5e09b413486f102090656055862b032a1d5c5ef82be832b1184181871881570b1425e8461060602ac1c981950d2a192c329826b0ee2373a325cf250c951a566e382191be9194e32982191a21192e95585978b2e11343184195842a48e41118269032a38fa055c4bd08c20c0c05592390d2a09a47928dce815711841818ddd1b86087c05780aa897b192c230830305fe0cbc8ec8dc517ee0afc25e464b88c200740df82ff23b237b47388e2f04d239fc315864b067202bc65a4339810a0ce401844618132082c870851f012e1134230843924622f3a230c3030dca082c0468019058a420c2448255040e025c28f929e840f081c2308bbc8d1b088c8e88d2d184d0cbe9db832f1a29192e748825b1cf912961118cb104b632ea230c46104462fd412d8bfa88c32fac12d8be8840f48ac1038bdd044a2f5a103c25b044e2fd208ec20702e62464325811d048e081c0b98461058a0c0c17f82d9210e02bc0af4461922e0b643a74207840e0b1401a8960840f221c155868d1281075e305814505b241cc86e4105860618bc31586290ee6088410a81051e662edc73d41059a3209a468e408f86061c643038bdf07b9007624d82c5003a023c0828a6f045a28f2082c08f003a192c24d82c5020a075c10388a901ea1ad43a480af18b1081e51281431bd6293c35a84410466054c52886850e1212945218a4722ce294c2068461076e29320ebc08f045a007424d8a68820b023c082820700261894432872903ad081e082801d09360b1407d8749144a0414047801d0c96113431286b5040d041616280ef011e007432581050d6a1ca606a8c3503aa310a35ac0a31449041616280ef011e00743258143093602bc0eb8a25046629445268105003a126c3ec8a250fb6023c22684df01fe294c638820799022efc35a8223197504163ec87db01e2041426f8deb14a6293c20683b70e51075e1038c8103ae3052103c1d503c2304a047c01d0c960c0c24d8207011d1dce69082691a491dbe3b787731a420984722477384ce096c68f476f9baa474c683474998e200d45294207815e02ac0518c1e815731f464f825b04d2099c64e8ca91e4a315a047c01d058a126c550401d8606023c6f0801d058a289c162801d045a2952047c01d06060b1404786c7128628945359041137e05cc4568035081e3e84536870b0b9a0acc37e92db1cad023e00e830305fe0b14055862f0c56081c3a48931011e26dc16c876f042a2fb438a476f9e6618ac31782ff17c61c523a4c0ab040e3ccc314862f0e92075410a81d717c2405461b47498156081c1818bf10c5618bc38ac3df057f18bc38a4207815618a43178303040e0afc0b181d50d8738a410d8caa857f0afc308cbf11cf50afe0ea8221177e39ea103c62b003a182c18182ff058a24c40a1808f136e0b640af8207057e28d43608fcd0eba49e451d40ab803a0c0c162861105b21dbc05786c3015624c2361c1d50d1739a4309c2271955184618182ff0c2202bc10846118e92089c73042118c26328a055c9b7011f05cc0bb88a314720ec41db8a36803b182c181808f01e202ac00e862b1e4a0474108868b04b6371410386108d170c0c3b7461182860b04361868b029a08841138e468423023c00e862b0c4e18b4055830323ba2f7c53a401d860600746f0844d003a023c055868d06060b143b986310c1e1844955877904be37a46e28225042231fa3bccdcf0422322200ec08f01561a341348c0f00391dde0468eb0803b007422683ed8eee18c200ec303058a183c00e92ab04460fb23bbc3030c5239ec38a91908ee72f7c31480ab011e0c0c73d87150e33322c6f082171ba11c563148a748d6b18a435a401d858a183c31492ab00391bc631886b5177e3ccc5f046b5860639ec53a81628d1b0c0c6fc8e5717fe085435a8e3507bb18bc058c6291cf502ae0478303058a289405580b11d2637e472b826303ae39c462180eb01dd02c625c80b11bc237b40f080eb186a03be099803b020902c613481d51cd502ae512808f06060bfc162862d0c4e3c942e180ab1d16075470340ab9e4a289416c80ab1bf22ffc73881d70902310c04c8133007642d421c408f86060bfc3ab808f0162289432380ab1bf2395c71381c103ae38649048c428157289405582a902e6272482d89c08163023c3ab862b0c4e18b418182ff016203bc74540b1811e1d5c31586270c5a0c0c1ee80b102c6026434686f081630c0c3ab862b011e1dcc16c82c5014602c438a905b0e310f7618187570c56023c3b982d908ba0f7405189148ee7314c8ee82670d6a327a1eec3030c5645d2077c3dd02be2f0407747719df6189600c8770815728942dc8d94811f0b143ab862d0c4e023c18180ab144a18940ea81e117be405461a40ab858a1d5c31686270c56023c181877304b6099c3bb8653011a02ac0058efb1a611dde10382150d291dce16287570c5a) (q (ReplayFast.packedGroup 6 0x1d4c8908c2d0e9e1d723f2c42f027e406a3f1cfc11fba01242dc94028eb3182c59c90cf088a17f43ac8fac8fbf0b5457b87d98c161f62360cb4b05aa111c2e082ef1e82172c849875d0d0a1b023edc2a3152115de2ec8f1f0aed0fa699283e88fb303d415183e99f020bd41fc83e9201504ee427813b10cd1f5e37c8a9e83cb0ed429481e525fa403c18d8ece8fab0ab452047d386460f823e8c6c70c9640ac98447cf88a2442a3e5c0a314cd1f1688191010b961f062cd8f6e8f7f05045218b3f166e1efc81a4761a402467447242a194820a8457b46c18d821d823dfc23520320ecc0378e3a8f7b401459f47618596050c30582d50ec23eb23ddc5d927a90d961b283ca8ec303c43b046758c1619d2364c2d70d91133e20484cf2795192e32586c68ceb19d412393568f5f14b42958b9a8f5708ec57247a981fa405a381c1830e051e9e2f082e124691e9615089b889db004c086912286331eb424940178632005a273c60109ce13b47b08f8d216d16c62ea811b05c20a7c36d85b10aaa00123d1cf79260d1da68be86a686ab043c22d829d0f461da41aa47a3899606e403188548c3b3fb430e40bda24e02f4011473d85461cf23d0c447222240ac3b2479f8286054a3cec1431f9d1d3e360874e8f3305cc16d88a5061608fc2cc441d8b9a0ee42948605088610723cbc3c10a810f3693883cc8f27019c183479182fa36923c6c1431f291e2e223848f0b464e5a3c2c0a318f1177e16d8306886310c42ef40e3829a406407147839cbe0c0474b477d8c121dee223934f1fda4bd2381c703086e3cea3bccb7d0ee73b7c3b24771888245aa3b6c0a3045e364a2e7c5cf22d51a3e0a1844105a61a3c17b873302a6036406583368e671a0c3428ef30e121cca32dd03b09f2169c32d476582864bd23b0cadb05111d4e38387090d7e1a143a7cf77005d1d2616a849c8363003c87b407585c217840d8810f0e5e01d407e90f510a913ee1708f4d0bc2043c0078fdf0a8615e426885fd1df63c9476280b509f51cc615282fa8e531a147bb81511e9603c42cd87848e2b1c249bd46f185663a1a375ccc32776404a361d2f5084a4d3a325c0a3029916c62d8856e8c8308cc0518ca68b9f08ec986402f82864f3c2238f09205a45b4812802e893b18149e3843f081e3dfc9838fd30e0e1c2438985cf0ba23e1c7bb86d10c824d8417a849d0a121cc2322d2dd21da3b6a18ec1430c124c6a149c3f506390a4614882930d4d0fd6780828286bb112488f834304dd0c962a48605088614a41b083f50dd61d2c192431da36a0d7494083de812b46b4258826e80bf017c21c831d0129077e6228e0103be3a720e3ccc31d3e087c71c41bb8376071a25cc6450dfd070e0e18e711bda09a473f41e198fe374c1128de8838712e46fc82631d2504a600381288383397c3258e388377078436181bb0386395c0e08e188387070c61241e19bf237840f081c9186a06ec6e046d7944a1b563618df91bc2078461a46c38d86310c0ea8c3c8d87076c89646959c724b1c72f467d811a3ccc77386368c6b113430785b30c69194e63189d68c97085c661441f883e192c32982171981194e71b864b844a086464944eb84d6356223bc0e1144a36246b48477039a3dac6d94477a66e3622236ca55128222ac37c814e815729ac5378943208226fa020c64b0c8e13ac23b8041003a0b142368143014602ac3d887b313ca11040a986850e12471c26f89e88157028c0a1860b05b202ac54c446d889637ac236889b11a60444468464b89d611dc020801d058a194c6f5889b0c962352329c2c50082191c23b86530c222c6a329c2c50082191c23b8611058a010423b801d13ca192e16c82331b4d191e162895088ef382c23b46239f9a044c7af8f2527b103ae959829d01d64422308d0411856279a275c2c5024200d4275454b800618442a58d848c23000c6bb454b842a355a275c2c5153a0b1402089cb214e2a8483f8a9089370074162839d245a078e24d81e31aae088463a449b9a9a45fc633404180ce12f427582c5116e0b1400e804102de046c548404189d6126c87082c5003a04540018a910c463e5c08d92b3216a152c0208f270c2204aa311c01d022a0b14548811b0b324acc79381ef251e1846315810b1539126e275849a8117019c18540398072478c045410587260412275c06709d5158e10590e1012e05a2275c2c50ff61fe400e8562897b0074185449b858a00d21abc03d2446460c300401d858a00747e48357230a1b521f1c44d07c511ee1128e1c88c3118410b821f1a45118662b821918b50e76841820b08f61d821cac39d07290fb67e483ec86af0b1400e8fc906ad0fb622683838dae0f6a0cac383238d02ae220912102a5023e2ec900305390076162801d14aa02ac0478195057e48b472082231ba10afe10a82191c19065604780ab0c5e18ac0ca821517be1c520cac6e50c5618bc5f38714811f02ac303808f0dca058e10a8221193504763618de081570474055862b0c5e0c0c5f88de11c52086c38a8caa823b02ac314862f06061842055c3031cd20c0c05586130c4504162758105044e19f2082cc7d043a3232055d22d06063784714821d0c05007600e81bf058a118425e80ab02c6041471a8df91d2618ac77d8e910672189465e4105815604740ca8267029e110452b8fad20b6) (ReplayFast.packedGroup 6 0x1124790924f0bfa03fc073411f8b7a16bc0a3410d823e04347e641478bb2044c777845724764d343ee8449001e193448f903b205244ac2af83490d4e101c14d411f8bb2007c0898eef1f9a166c2ad80f1246604e41a38d9c821b16e44ec404b802a017c02489cd155a012c086823b023e0b5c0a086c905ee03c43658fc10d0a40d459e411fa45e2d52086d0591561012e025823b24822aca025c1410892401c2ea856f001e193448f82d10476495c9be81071dde0e1c554404980be005400fc2ef00e5005602f8015003e16e47e68fc101e201240869059028e20e4025410d8f6e012e7ee831509bd01267e080f10b72012c7fc910120b20a8402492c3021a2d32025c04905de05fc3f184f3071a4a7417540499fba0c543e184de803f005402f804b003e012408f8fc080933f0482c80f10fde276a00fc01f0b62274c02482ef20b22db42ec867480933f049a08fdd062a012433b875b0b72113420290590bb20bbc8ff411f81e20b92025c05f002a2aac08f804a828f0b5c093411f9f8203c4556910f0d0a1c243b8404ba0b2012a086c1410a0e4cd200fd0c7003e3d0c7fc804b021a408c82088e6821b186416882d70a05012e0a389fe803f431c555401580be005486382ef03024c0200ac05f002a012c555801f055a0e64558401f803e274c2208121021a138c4fe410da0ca06c42b7854f0aa60b4400b83188097017c00a801f05de06044e68aab0096110455693290b9d012e00785d508822ab42e7823b22d63eec1df82d10e121c3432a86850e5a150c887857901e2134409b813d0bfa04341298a9104ce09746a790ff1af9007e08f801f15560a3c2b7804b05a2408c3ba404b88b617540d8902708ea012a00fc11f03ca27f400f89fe83cb116c2ea81b1204e11d428c85af0f5a3e6a025c5190095047e5558441155a3eec3ed88b8802b017c177818103ca156400a811f0ec218ec1a2411f802a27f400fc63b13ee22743dc87b524be127200ac5cb0c3e110400a839916a900562e082e905de175423a851920020cc400a801f023e17942aa90f70e6a10b416883df01e21cfc3ba461f9e862d322e5cf4313fd079602f82ef030207942acc5c1020234d409e91090ff5079655881e5155514662de9368851f0a3c3b088e702121d0457e428fa5862d2c46f828f15ed138e3a789fe854717041514399a4022aca1a2cc6906890e363ea88de868b2d2c5a688df0c0a430a18cc9cb0f4a0bd43678fb108c6102c4e783990b5e16f418c43319f1a4baa172c4410e66443a156c2ef0ab1079645c85c1081e3e8455687090d0a1bb47bb81e5154d0a8e8018670824f443c333868507d61c5202fc05f024e05967e08fdd009216e4906925a824f017c6af805f024e2ac40b288c705aa0a8c3ec8a9e8547176408d8eef089217049278efd068a1fda0b2c16515dd049e02f844905de0a8c7f081270ec6431c03f82c90559049e15184491fc20bbc0b282e5024e0b5474b83310b820b22093c12711cd0a8e0b2845d071a176408d84e305aa1fd49c784cf0d9619e43ae82f705ea424c11d8ef105460fe454d85c11e423c7c07886dd1589138e0b28ae901ca2b521c6c5cb156505960b284491fc235542ea8f430a32003c81386a50b5e4b320b2c44908ba17547768f43001e15bc326816102ca138c1c6843886e3166c1b841278622049a2e5c2d5271e1b2c17b823b155913ee0768aac87d32bec59e8b3501ea0a8c052904886631124137832786861802188c5c1056b19cc30042ad856a31120b4c0a506e1049e224846b078a3f84223812701e203d49198b0d16262c6418d8168824f11247f08327024e0ab41518afd0ec628f2093c311024d0c9e035806d148e1d8c59b43118cf23ee434286cd029a1ef417d80a50ec64faa0b4c0a500da104c7b8405f89f60c4402f81479f8203c43f7405f88ba017c0878fc101fe3f742dc844d1556176420485fd01cf0d141a1832680bf0fa430c886d0c7611741778183089a16e47e083670cee4d04009814701ce04540b482e501861764204833100be146482f43e99ff216ec7e0904501e2040c16a88df07d23f040788fdd0eb21f52188c4fb0622172c30f86c10d8b050c3a68ad28d8304843a7461f8c3e1f5c463461f8882050c16a874f0eda453c52a45cba18e2ac43a787fd10021d22188c4fb0622187c0878ae105de0b2416a8447155617640a18a990e521b2c17a85cb1f99187e18882d515321f6446043118c3e043c188461fa18e187a2e5c59b0ab6097436243118fba0d4416a8b4b1672172c0a183112125187e36087df11bd13ee27d90590b623f7418d85b90ea63f3459f45b1a0b22b8a27dc4fb0b62050c3a68ad4884b4e0439c874d0ea61c24078842506363ddc98b861e8ea7029475d93808ce317040808d35027200fc30045b195c613ee2ea87ff100604840878351001e13ec2d890f70ade15541688ab115521d4c64144fb9006050c2ea810f06a2110433884fb0e9a2b3a27dc23b09f519c62208aad1f7645ac3848ab115221a147bb8fad04d63e7227dc3bf22d61c4c38686710e5a13ea401c2ef03063d0c98047ff8ffe16c455547ff95c22b740728acc86a3170408083511a691fee01f85fc81db029407691048fef170479583431df91fd616a938d0d7e4cbc9e747ef85aa110430591211f591d3e302844105aa))) (q (q (ReplayFast.packedGroup 6 0x1c1420883f70dbe034c19e434780961d9c1bf433f9fce012a147c05f00b6052c1478a9e8297017c14f817513b1017e02f805b80b62bbc02d829f02ea0cfc2248fd10b36052c4ed433f8096016c1b8829f02ea016c26c89da8543044458c429f853e0a8402593c5118d0cd602582b105f61b2c36686850dfa192c6c085f085430a7c02d8aee853f016c14f82a1065f4f1402542a180960ac488992d705f50a7e02d834680bf017c0254237814a0a7a11ac52f046d03fe20185dd0aa102ee152930a8047008c05d872e80b708d4224804f00b60a84197817502024f0c38792cf01fd0cbe02d82ef00e64f8c55842a180b608d4967800f054205d400880ff81fe27f2008c04f259e112422b885524ce154c19a800700224a949d692de8543016c11a804f05de01cc9f183e911c9016e11a92cf009e112402d832f02ea3f44080859b27864cb4150800700120b44060844704f649a406a80cb18390cbe11a804f05de01cc9f1832f01e23c842cd827b014a2a9a197c04b088e050c45c80b715490a869678005009e1124010932d001a10c202dc04b046a247c96782a102ea0cbc02d8aa702222aa202dc00f259e0bbc02d432f846a012c1508175259e03144e58235009e247c02582a102ea0bbc19f83750bce168c19780f102660db46218ce70d96033c398432f889248cc7908f291e02164c197433f801e4b3c02dc85524ce0b2406285530b0633ac02d83199cbe0b5e0678c448543003c17780731e760b241c4428f85ae012c15288cf1d821cac07886cd07d63c8437e933a846b0a3c573828f054205d422483191fa2166c4ea814ba71a0b4c11a827b1de6032c0a5431982ea012c4ea84d9054a2a6a147c28f1562247c150811306fa0a840ba833f00960a3c1a48449071a4b8c1cc8721162e0c645c7439980962c9415282ea871b0a840ba833f051e0d2448f839b028208ec025838d05ae1b2417b869701e21b341f592331e421bf418d859b226637941528b0a871b012c5928b87054a0cea1a4c113123e0d241bec101246604e41a78d9c8693012c22489eb054a094c508428f867e0a840ba8349088e03b41be828f167d0df622380ed13e50dd615289dc86930cfc48f839b054205d40898349020248cc09c834f047608d42248fd10b360404919831b088e012c4e78de50ea23d2c4ed4349888e0cfc0768349051e2b521b8c2a515410d2622382a102ea0cfc076844700962b544f18605054a168c3b5433b8096112419d433f867e08ec0a1834905a60bdc3658685206a2b4a1a4c2a102ea276419fc2a102ea111c19f823b01da08d44f9433f80964e3c370817510aa0ca41a48101246643d418d856500ca0cfc4e7823b04690cfe2698411067d0d26025938f0d9605d411d82350e62272a02fc05f24b10d0e1a192ba868f012c9c68f8724b22322150c2a111860a8457382a100960ac43d08a6285430a8446382a1088e03b445f42a18542012c158879d15a50a8602582b104760a821a2c04b25e64b9c365859b0d0a4134790433394b60bd2198c6fd22e636042f74319854a094a175c44905d3094c56a42e58ae63a7215acf8302c3112422b860d0946031c29d90e70a26058432842ad84e609d479042a1a2260bea02fcf872719012e025805e853f09ec1d1837084a702941dc844525c21b2c367868504a50a3e223814105ae3db4302859b1e4203c47a24253899241ac0a64237888e02a41ba8f94846b0b4c9c7871a80df3bcc9c6404b8096005411a8aed00de4f8c4eb406f802a08d4576806f15d62b440258237002a01bc5758ae50f56466211bd2cf08aa2b6211ac01515a2029416a804b002a01bc5758605028e1b2c9848a64828f111c3428f7727be360a037c06f009600541778147046a2bb40bd8f54846b051c00a907715d9051e00a804b00de051c16a87d0828f03c49918c29118901be00a804b2022051c00a804b202201bc3d5801505aa0bdc365868513ae13d4568406f8096404431d875f00dd051e40a89d715da204c56880e702222b62037c01517560b540378141218a052c3488685206a2b42025c147009507960108492836311642f19342828f005456887530e72051c18d837c828f11042128aea80a717847db860d238a014c83c8f9b216e0b1a08fc3b70761043611d906081cf183493385e10226031c83a912b0b6644a203ac6db00ea003c79d40758bc2044c170829f10aa441c080813906aa01dc1c8807480df00544eb405f802a2aba025c01515bd0126278920a803f175428c85c10b5e012a00ac05f002a115c024801f0892247c1518fe1078a0ad403785d9022640ec3b4829b0b4e13b477d406f856a16e42cd891f078a039c0378f6d01ff192459e406f81ce0ad42dc859b123e0e6c2248fe113e603fc22289f113fa26e40378f4b046a445c71d40ff856a16e407389f3088a0b543e289d881cf043407f891f08923f8415180e70f7d043607f891f078a419456a8111168903fe48f82a313b6039e00790f70b0243e2025c5d5001e4b32024c01500be012c086804901ce166c2dc811f1eda2b9c2cd8f6d0b7217640898eef028e08dc364864301e2485c19980fe828f166c7b6844925a21b2407892330e1e4ba4772908e823f047c57485b9023e2bbc2cd810d088e08ec7fa40ff889248cc09c8ee5068e01f2073c04b0bb2005402481131dde) (ReplayFast.packedGroup 6 0x247c1e288fd022224020bfd243271905ae1558b4882d32d9c2a4859c8293429436e412d80222b0207fc3a10649038e1e180ff20e902de0088abc815b34dc9d1407580222a4a032c0111575012e0088ac2805f22ec008c04b002200bc09082ef00ca05fc30d4065815a019405b80e300ea0cf438486850f1a2a9a071c0b714ae41dc025802f05de0b2c19e87130da20ac417d8229189e0b44090801103060bc205bc33d0e261b443848685088200bc02582b105de02dc11592cb189e0bec168822901ba038c08d812d09ba16342da81690292414c3c68ace829300bc02582b102420044177816b027e05240a9820b013a0e520b5c18302d505a62f1879a825b00bc1978a3281c700bc1978ab2816f00bc1978a6880cb00440328aab20ee00440a7802f00960ac43d08ae0815b0bbc163804b093e00ba03ac02f024202b2032c02f065e02da029c59b20d900be02980e31ff201d419e87090d0a1104032805300220bbc7d680f101ea01d419e87070e123ddc34286bf00ca2ac452d802e81c701d419e870901c61a14220806500a60044177904d01eb06047af40e380ea1a3c03a833d0e261b44025806506ea0cca05dc1131da901d603a806500220bbc0c0805320ce02ea03ac075028200440258a9905a63b043658685206a2b3203ac01113a6019603280750972012a03ac065029e08bc1a4406580ea019419e80df8e121a14220876480cb02dc03a805301c6019405182ef017641dc16585e105c2043c327843702e2330c3d4911480cb014c06f805301463fe4008804b00ca1b2c342916d15c1039e8f1808906c607f2071c0b7001e3cec05d407580a6053c53481430e9a01d455340df8bc20b841aa40c38c2a10b4883810103c902ee0088aaa816f00445714065a5e228bc17d40538096014c25c806480a7014c03280b70ace3bc4220804b081a1e1c88c40b780220bbc46487031171014e05b80bb01861a3c00882ef0efe1e0448180530022237a061c0110d1e242205dc04b00220bbc0ab817f24a502de45c88c9113202b600882ef0e05019600888c080b70f1492d40158a56187402f40118096004405b805b002a3fe40a19259015a1d72008c011047601940a080b700b600547fc82d305ee1b2c056c685206a2a52008c0150892019405b805b1ff2004482892e3161e044458a40118892016c00a8ff9016e11ac03280ad0022208440f80bb164500460ab8ff90ebe00441508b12815b019455680b700b600547fc875f15e6044457a4065816e016c00a8ff90892012c0a180ad20a2030c03289ed0476278c2228253014a0dd47f48d92818740444f340ad8892016c00a8ff9016e012c056856700ca27b43d887b313c211ac06f83750177039c1e540b780964b9402582a500b600547fc82ef016e050405d82d30a16166c1638fa481772b542228345016f012c1528449015a094c03289d0815b112405692e300b6005405690511ff211241778d5f1426283450f8445014a0d841d1860d0f3e1a2437783730a460b1c31b40ad80b60054056875f00ca1f2450f87c701ce2ab2056c01500b6357c05b80ad13b600463068010815b00546af80ac816f0f2c92d40ad800a016c00a844905de02dc17180ad13b502de78289d4815b1eb499e40659abe005602d8015009602b4032841505624c8c07886c7046240bc1fc8334815b0194197805b05de415402d8015016e0ad45744065816e0194778834880cb016c177905500b602dc00a82b51191005600a8065015a012c158844904a62a52056c0b7002a2a6a032c8b7002b1124177846f015a03d402580650892005415292e31a7219dc1f78d29197a030c673823b01921cf2056c065009611241528253117d019600a80b7025a038c19780f500960a9456a844502863fbc7d586830d0e1a2434286f30dde1b2c03280a5088a012c152874306621cc426880cf1ef619145d3401582d20cbc05b816901760a4402582b100b6112400a80ad05d2306c65e8e8d09a6029458442e984a62c4a148c0b7153602ee0b4832f00960a4405d81690562016c22482ef02f63d5417440bb82d20a4405d832f05d502ee0258169056202dc02d860d20ee031c137859b01750bae02582b105d50a460b480f500960ac405b8ac51c560c5a0b4c8b7025a012c152844901be094c478412d816e230a071c05b20ee02dc55640df877a0cea05dc04b082a146c8608aad04761d1a05bc05b0892012c1778fe100e61d7c235839b02d202dc15880bb0b8a0fd499183db1f8a3cac84185350956031c05786c70726041421b8f07048203c40a686890cde046c22b80e301be019405a8341052205c205dc04b017602de224805b1fc20bbc039816920ee0e241be8445014a050c19f879f0d0e2b2c224846b0736012c03680b725a604b21c4c2ef00b601cc0b49077067e23220b4c44900b611ac1cd875f00960e2415892f711ba236c2e28168871302bc9f686c686ff13a46ce437d867e2b52056c4491eba02b433b854c8673087419c4371844a0e3a1b6c545084d0d261bf804a868f0e8c35b415d85ba3d32015c02b02b904c62e98130808b01147ea433d8dfe012a091c41102450a7e2dc84c28317024c0c5428f895e4a5a0a5c3a90b21017e223848e80b73e0c0a5829f051e0404919831b00be012c02d85cd15621c3c032834724a22b241bf8ee32486)) (q (ReplayFast.packedGroup 6 0x33ac1c5818e811b0df40088a5880a338040468030800300c402880db000207a40f580459cbe3114186830705ae33ac02283548003036c0df80511d3e38e4286837d002200c4700821d0942039c72f8167151211040008ea1030e081402c830720fa177c16e89c7226e2a320c3c37d1c7206fc74f821d0a1a07cc1868307188a0b5c1cc8ceb014a01146614001847a1acc35785210d5200020b3c0311d3e38e4286805101b6380410e80e71cbe059c0c3820500b23a1c186830720fa0a342ef8e7502fa096c099828514a9061e0f98581071231120b3ce5f1d3e128410e81bf06fa00442c581f3047a3114359852123dd039e0df837d03de31147d1839881b7024c71c8e9f0e4e3a64388825281ab087c0948cc2806f12b401b9228812738e47008e9f043a00c4512808d9d0e076c0ee808c80a30df40088031012601440f480da81270df4008824101b5023674e9209188901860688e9a80a33a7c71c837d00220ccc700404580ba059c956403f82ce0dba01bc4c7240e018c0304031839206fc1be8e9f1c3600441fb80511cbe011401b8cc3044a00c474e857307e233ac0c581ce80633a7c72f8cc3044a0df400881bf019633ac049803103f231140e582131d4100c674f8e5f198608941be80111c0200c4855869d1d421ac42b5823c806f386c01b808d03fd00de72f8e9f006e15ac1a440379cbe06fc01b8ceb011a380401f818b188901160288e5f06fa004474f81c9037e38e420d850d008a330c8f283390d52380406a86af188a08f40fc82e4808b014420d8e5f06fa004470d8e9f039206fc0228e9d0ae6061c1f8838d18890116028841b1cbe386c74f81c9035615d474d80451d3207440738cea83a3106c71c81bf05ae11cc622869b03f20bea0d5c37d002206fc11e80370d6633ac29091e3011231141f383631c0101461fb8e9f0392014474e81ab1c7207442b4851d1d4107460578cc3047e074453141ab9c3612ec11f81bf072615a42b88ea11d3602bc661821f035633ac2b08fe50f4e295a1c9c23f14c6087c12940518392386c74f81bf03ee07ec7008c4500a238e4057839280a3128410e8050830f3a7c72f857306fa004420d818687ef02bc661837d0022028c52c4333843a296216bc0cf1cbd073e06a8c4481b7106c52c403f84460df400881cb1d42036c74d8581039d00de0df80371c0207e416b403786fa004411184a1047a1acc29091ed006e311401f8e98811b02341b141d18146257a0e7c4c10665073605b895e8393073c70d81c91d3a397c0e681d107ee073451243f79cbe3a7c20d822507eb330c8978bda8393073c0e48e1a839715ac0e543f19e1614da0e8ce9f1cbe38041118a248393072474f8e5f144a08941118cc3180a38020e4c1c91cbd061e7858186839f02bc0e78cc30d6a0df20e7ce1b039e311475181d1095a47ca0e8c1d11d390fbe55d83e980222572030c0611bf90f6e522806d114d0f5628f8650865f0cbc4af43c38b5e17ea1dec31f12310e861a6891e83973c2c0e543998942479c1f341ab8a1a087c32c402d805a3a62028d1ed0d361a8402881aa8727330c8708340871f087471c8227245a330a1c6d1e319d507260e48e868713036c74d43839e363f221bec941015e330c053895886eb02bc06b8cc286e702bc1aac0d5198507460e88e8683cf079c74341cf839e3a1a000d1f900023aca1a4cf3d1d410d1623c81b886830324675433b896647ca0eac1d51d0d020e0428083067638e219fc88300da24da19ec98f00da224219dd1eb19d50cd601e929486670e2c774433185aa2592197c23b12a90c9690a8964863f02e44ad4317a61e224a17dc0371c010bce10d8cc285d702e44c042e9828a0f52169c44326c10a861508b9e856b0ad44a589970a5e26aa15aca2b0d8e14b44cd42a185b22842148c27f04fa0f7a115c011088a111c5b0417f845649720a4c06d08261b8c7dc814882d700445ba817f140d048600a8291029d00560a78015059a010403a4015858e0b3400e81211f06416c00a83f11b35048600a82c703320484166803502d600746cd4199859a019600e8f7c80bf0104166404b8452369a00ac2a11532005422682f1029e0a84032801500be066415a82e905a6012c2cd8fbc85d349ac2d642d38602330c9168694856b00740258d5b04d2366a0ccc0a3029d060e3c18da480bf005415a80650542053c02f89d30f32028c05782db09ba066423f848b10d2215c29d82e880bf0a845554015863e0ad403282a1002a053c169818315c20504302805f2636166c7e68b38830700541508065056a0b4c1758b1f03062eb2178cfc907050bae0a782a1002a2b7c3c58a9885a705cc4e942b585422302032c0650543053c15082d324aa0ad2174c52d19a50b4e6f58f831e0e02bc00e8cc2856b02bc78382cd19850a9612d8c9c8543053c05780a3058e330a115d2430e95017e989805e802b053c115801515c5012e2268bd51b4a31e46dc86271a5d00560259255002906060a080b905e619ac33690ef0d0a105c97a40158302005401a8912802b236422480150b36493c2028fc90385060602581811f060074148c0a304a702bc66141819222236448985a3002b060400a890c845708ac571419982e6043c0cc422b809649540259399113d07960648cc28307050457085a30e021d542708acc8303) (ReplayFast.packedGroup 6 0x55406a8107083a1c8c44741078886041c4d28bfd05d10356492841d125902e64428917129202e44a340b380523e0c00e817724aa02ca064cf83003a05dc92a80c8818300a47c1801d060605dc48f9255015e02cc06480d5008a0f1c1e28cbd1956038c66b8281254a36740038009183203048dc40e3923e166c2f5924f1e4219a466840d5814e22144a78723122d03260718894816722344ce899b0e46248a041c17721ba24a202dc0af0d8e029c66b40458a7a0ad4669402980522afc01f80298052117c022805b1312020c7fc8014810726245b18b79123e3e0c0ba8a0b02222dac1e280e516e5016e022802900b60b2a030c1332785016e7fc8f7d0896173422f812112d2119c771870507d60bac2f692e300b625f42698982808b01140148f8300c23fe40c380b300b6043404140b38b9a004497280c880c300a47c1817501660b240808d9d0e1e0182059c5cd1f0605d4224891f078e0f0405980d508860b2416a87c11fa1035600881b90361032686f896c810740440088083124d02ce0088923132e1c844c940298192048c5bb860b11da2d7c4c28143206a1a0c0598b5d028e2ddc5ba80d500522dba059c985088a247c1cd83c7078205a405941238192048c45d4147923e0e6c1638a5901464c8c2e280f1249e053418d8148824702bc0648a59058e048c0e780a7123e4c8c2e28103249e335c65e8fd522b1048e06481cf024626245bc844501da2dcc48f82370bed048e2e681cf019207445608609123e11241cd81d303aa01b409181471305048e221841509a6497417387550cfe1b9c09141d5888625f40768b5a83a70e6c2248609078a074c0368955028f029413d81470dc219e409141d392fa08dc5ac41d19582247c1e383c103a2039420e898083a3260c11b8b64839f2adc064c03f00560ac406486c7014e1d120e5c52f0f121082063c0c704dd072635382ad053506e64d18721037106fe4d7801116e906e65b88011135506c650480111255052e2df814a81b3332475280d91cc506ae119852b0a7a180a05cc32b0752114420a810901721b640a586f70bd20fea0c5c52b0a5e2832041c011135a020c4a54187802205d449692e5123505ae13d80a5165101ee16c8c6e80af3b9403f807b21ca015c1a14167828a0e020a4c1490d0d05660a1877c82ab26b449390a71121041e4b982ab112d039e18b84d3055625aa071c9b3214e24aa06dd24f040a07f41a684c71705035e15e90dc81ab2d7c072898481a749744cc40d184e60a62067c52905a503360088330819700444ac40c99fce2b52014cb5f11da26145ba8841107e050c06480a5206a08dc13d868716ce166c790924f165e03c418d811b0362032c5ae80290291032e19180e2819305ac4c24089a31e3e141d54083845e4182030c011123a42340838ed4808b00444b2403f80222582018c01112c500b6008895280570044443402996ba0ecc5af402787ee00066228001004e00b40148587047e3a6c0158a25006247ac0668e391c02086c129403181a233aa015c02d000200a42c28e9d03ce3112014c02d048600b40138c4506fa00040f881e91d3a380401891eb1c7200a475080af0a1e330c04180a31e3200aa014c0010a223ecc0aa80c901963a6c83f85e101ae00a429c864f1986003c0448eb124d900b60228027988a000470d8027007e15fc2c3823f0b0a3a8474d8e9d01a233ac8f58e3904a6074c1be8001010605641048e0101521c9c0164027807e009c1214031988a33ac05781e4804f386c622837d000206fc01391eb1c7200c475080af1986020c05182088063009c01f8001006215847f2838b268a0d2c243403f988a0dcc72f4027988a33ac013806080633a6c1ba8c44804f0004013803f0a79009e06780310002009c2598200806300042538031094e009a067c31919d503360f48f0d090612cc29f81e9239a12cc0d180471fad032e28884cb0aba0b740aa40c98a223cba02cd20b099a016490385fe816f11e4241853e811b023460b40b396de00444d4408d9872086c619407d811a01f4059408d811a312a059cce1019a3962046cca101a632fa03ec0d9019633a2028c4f909ee01f201fc3cd006210ac21980b2806314ec28a83cc800300c400080511dfe397c04681eb188a00fc79e8354807f0144018808d00023bfc72f81eb188a02dc186803f060d02de0288031011a07b474e8e9f00023bfc2c58e5f0ae602dc1be408d80a200040188eff1cbe185c67580cb07e90146000851d00a200c40008e011d3e397c11180c9011a3a842b580cf0b16298a067ce5f03e60c341838c45007f033c01f8cea811b380474f80511cbe088c04640c99c023a7c0288e5f0446289470081d51cbd014670080510002032479e8cc3006207bc62290ab0681032601881f11d3a3a7c75085090ad20e3c07340519c023a7c028838f1449024e1138cc280033a7c60180310002159c04980c91cbe15cc74e803783da00da064c0930002159c71c8e9f180600c40f480c91d42132c8fe8c45006e06e474e80d503ce2892064c1e90ace300c2b480371d39024e00085671c720df40088e9f0062380410e80931cbe15d42b9856b14b23a6c74e8ea1019207cc1838c4505ae33ac78982dd0ac103260ea8a24812700042b38e9f0062024c0f881ef1d3a31142b485711d423a6c0578cc30192)))) (q (q (ReplayFast.packedGroup 6 0x1bc063806d15590036026800d0042016c7c18303005243640398143206a036c3418a1b068e2e8a039c0af009a01b402d80210052436400680a501820362036c04d0042016c7c1830301b5013601080af00b614f422482911f060c0c48f802921b2115c036804d0782015c037850500e62e545408b7f149650143d784d7199d01ce02d84d5012a23dc03988fa812b0034057805b012a29fc52480a3056632e204ac00d004202bc7c183030d8e028c1198ca480e7112414880211f060c0c02d81ab0dad01b629e8a11141a270c295806c809b00a402d80211f060bfc15680af0892247c1e5804d00e6016c5568021123e0e6c02d800d012a06ac53840958d8e06045c74073800a4d1c81885e109ba0a6414a8433086e1d6c28e818f01350086163807302ae11240108ff908dd008602d800d004204b407281cc804300347c1807302ae05ec080891f089248cc01092a30e1e3f442cd801102d62d82039c05b001a00440598a05140211140398ff9012902ce7c1805b0052058401482ad2152016c006822b016613ec0088b30816700a415690a9001a02c60088b28812b03b40d8405b8d8e0254032805b05990256163805b80b60b1404a802880b700a402d82ca812b247c7c18449052202bc18182ff016102262b782ff1f05020e48c82f9110d00360068199001a0b1a036c2331cd100360068f82808b08c40e6400d801a1b1c162804502ae02bc041806d048a0b8c24c809480db00a416286c70c1a112c332832f048a01b4014860d24ce199436390e709660472041c00d015e01140ab82c524b61b1c01492cf01060b8c24c80c5063e40dc626851d0b0615f46568ce2810700a430685e10cca020c933400d80523d0c044800d0a7a02bc17f830302f202cc0148457123e112414882ad00ae01bc28280c7036a13fc05c8104818f0d649a340b98a3a0f52006c0291e8601140ab817b016600a405c844902023f440308d13265a00842db870f001a44ac17191be81730224022815701660f2c5bd80c5063e33ba059c0b301ae256404483030172110c15a853d015e0bfc0bc804508920a441568e7d0c063aa430382bb057225241c088848173036c4d540b381ae0224022831f065e055c062824519c902260148f43008a00a49678157009e02240bc830305fe02bc48f8469052202c405c894c816302c432883d506ee185429f8104816315f428e81048113011401492cf063e055c062804f02f6022408980290bc2115c0e4408985c6126467640838d8e00a4306844b2562160c036c06d0c6101167c18045058a020c7fc817a810700a40b0805b8c1a41442e280c6808b2564014805b010602c40578917014e01149678089124902c601490d912a9020e17782ca80b724ac01490d900b501b613f8104805302cc4b280b31f060324041817901c600a4440888d020e020c014817901aa222c0648881111a01b43af888e80db426c37d8699109100a6071806d0052033c3a5924301922462014c0290106032449182ff003a14f415a80e680db00a404182ff02f20354064898f124e0cf408480b112de0dfc088402981c6020c17f817901aa03fc01481090162043448f837f078a26344b6806d02230b6489e81d718821a4c12e8c20821b110c3028166805300a404180c901aa248403680b1123605e41bf8c43054e24743b1891481ff035406480291316248c48f83c51326052c2ec897481c7020c00e896281ab02cc7c180ff01c6035402780c9010605e4440810782fe224207fc0d50106495444640e381aa3e0c0418179003a225206dc0af0a7a4a8436340d58166035206ccba50222287206ac0db0a820e6c3cb8f7d01aa013c06480d90c0a038c067874b1de6308c86e892481c7032402780d501b63df43cb854107363bb421d80d90c0a038a06cc92b1356268c08480d881cf0b6475440db81ae036c30280d50886032407380cf01fe1d2c921892481cf013c06480e3924e059c4cf40db8106007406a804f019224ac4d5810901b6035c4d140db877203661b08549028a4c7206bc44925c50356059804f132e035c3cb80d51325035e041804f132e0324491830305fe03544c98ed7065a0f048dd82d901b1035606480d71245034e30481430dd103269cc80828167117c00a80b1805217040588449064e3caa058c029123e493c1a68600812b112c22b8cc91cc6089410b8ea9016238f2041c02902ca0b2a037d29b01b5016e01889868053117c041801500b6020c0148f8305fe00741818177123e112492a8291028602bc04a806f01660324088844701da08d454583c5150d03260e589c881672e7447c90dd141d02562248a2117621f2c36382d90129016e041845f002a020c0148f8302ee4954057805b0166029406040b3815e02cc060ccbd01c609ea059c0a3230e22c48538a8280b700a47c180af08920a4404182ff003a0c0c0bb86c70146025415086c7015e32f46458cab01c60854303805b07e6326a04ac15f042212c489f408380523e0c00e8177123e495404a89af112626c44cc89290c0a110c04181450d220e047bb89a1078a034c4d4409580523e0c00e817724aa030406480b30886112448f80d5020e04341e2809502aa0d742948ead01ce3a42086c10d112e412c447410d88861c8c304814507022692083c91b110224b415584150b9a0a5a06ac3c70782) (q (ReplayFast.packedGroup 6 0x31e81f88990137028c98a407980f20b6c863860902da01a44b04079a18e0b6c0b6809b087e3e84001807881373e5c09f8081819e2312036d137123100a6006802915c201b4010800d00522b8a037c4dd274501b6014800d15ba00a40a78029001a257430281430ef500a60148ae70052258c6158a6680b704540b782570b5100a603781cd00da01bc02d802901020304302843f226e031c50d818b01290206059809a80db01bc0e6806f00b600a421f9137218e01b450d80c700ae249a036c06f14c600a416d811b00b601bc863843f0192103c98387090d0a3ddc9b0918f01d20c0c0408997081e4c5403680e681d305bc87080028193224402b890a81670bfc7e682750f75026e7af82811f9901be01490c700b610fc0378011212e2582037c05b0052026c0598605087e44dc060806f081a0254190852b138501be494806f139103060b9906681672afc2068321016625fa04dc05b0596026c302843f118a025429588aa8137016c014843f081e4c1c3848f7726c24d4489b863d087e103c98387091eee4d849a887071f0e1c2c37e86850c0a046c16d8a650b9a42c42b585690bea250420793650b3610fc07381250b5602d43f2817080b7008402d89ad01d22a3202dc05b218e00a202dc609087e008402d840d0642026c541402981822ab41518029111203244a2402981da00a445c40ed915e103c1908a7081d3050c304931b1731039e8a993068193103c06440c7929641044e340c1955a03042068321019229c2060ca77185625e2043c10f02e631aa040c43f15161d944d4405b936201bc547403185663ff2010c031010e0082018c03105460084008805b12c600ac008840f260e1c1c77980811231016e01880e70042003417780c680630084008803112c10086060805b05460082073c10f0baa0d42071c59b26c9008601080c081b710fc3d140d78bc2139c801926481833d0c06040c38b823bf2060c031157d00867a18020810f00341f44031810e003401883e8810f00342f3805b157600c60608087006103062f3805b1582021e06180c10bce016c0438011001a254c08080f4810f0044043891881870304008843f16fa1c247bb80d71f3a166c187802d0f4e0b8426e85e1021e116c39b84cf0aca06cc1708f4d049a1784087845b0186215435387a921aa0e441c3811881af03042f3805b001a031e381802c8183179c02d89550bce016c059c40d0d462ada050c31307a6034a043c3a7010d027621e80a7192101a621f80030129016e010805b14ce2504034809d0fe61fc48de89c8813b01a400680a1013a103406a86a313850286034800d013a1824223906d012a1c74217839f0c7902763f587ed237a2712034ca650282111c05c8069001a29ca034c6ff0e121a1480e815280b7016c01080c11561016e04e896100b60274010800d15be035455793470a8615544eb806915b101be223806e80b7016c04e80210166031c0508c2b10e221cc50d82df073e043c9e840c782e602846158a1a81670304010405b80b6027606380b30139032621f85f326a1031e064802101aa015c06340d585be0e7c0b9810f02de3ed4185843721e608fc328855509c9031e063800d13a5032602b80c8819f111c0ca40c9818e008400680c918d6043c4e940c98c12050c0b9877b142d031e0a08447032a0084060800d155503060ae903104ea10b47e840b985ba13740ae824d0bf24d1c81884cb0185028630481410ef62ab2010c021128200844b1802112c2008405080b396fa02963848f77231e2562050c021013b00344ae409b8a5602569a98b7c8113000c6db406d813a148c112822723ba09fc72b8e65024a488c61e4021801a0084057806d14ce022445988b5081a1a8a044c0950112111400680a5028618248b68bc70d061f3c5428555268e29ca044c00d0112025620786a281130394544406d8042111400680a900da026c482890f0d46050c304844f076e14bc04483e508163e5438f88f30d06025447f409b80da0084222800d063a241c20683b7212a1e32044c06d001a06840ac9089120501b6010811f063a01b2010c0891162022453384470042159c12c800d150229f45be844f028641b430487070e12166c2d086851eee45b48168621014203c4079852301362f4c27e853103361c946ad868104e209246c7409b801a29f43f387e906060bfc21887d314f60f2433d84da81130224006865711ea23e43bc88fa811302bc0448784812b034c1af8184811302240108303012a015c42e885b07620eb41dd8b8d09de2dfa04ac85f10c20ec41d68b8f077613bc5c04089801a2b32039c0df0dfd015e051805680df1dc438486851eee1b0a036c00d15c101960518143088245340a9405b801a2b7a02bcc3116f9013665e8e57044a3a42014d3731f41008600680210052003401080af0f0a2a0453e8a7f16fa0efc83687091b5e166c34283d1205a03c41f0834d021500860108a668053003432b802917222e543bc8a7e80532974181853d015e14ac3204021972630ac5cb400d804200a4006808906220036010806500424954014802121b2016c22b891f1f06112417f800d001e193c32884030bb63ca433b804d070a4eb421c404d8cee0f2c1b4843901d20d9c07783d9038a1722006c02900423e0c17f82ad001a247c18183c100b61124148845700ae) (ReplayFast.packedGroup 6 0x10bc9d293450882035402e80ad026e124407887e50d0a1c2437f808710e100be014817300ce366c02e802f0882050c01c86ff0e121a1401f8153014629e201fcc6305a22a4418582a924f500e6014802f00ce01740488aaf02e6043c22e93830a02015c01f83570ac600e4039805b24de369417e8476812300a40b980791b49019e03380291ed203c40178e4b027e2ab4043c4411eae1dc202ec087005100160b982db0852043c09a8004805f00a40b9810f05b605bc214811509ba3e5c01783a500ba3d7c09a80dd012100be0608028800b05cc7cb810f05b605bc08a84dd000a037405e4029813e1be4014802e813f00a404f40cd8d2a19f42c74035a28608fc25e4029805200d47d080df08d901ce88084f9047e4a2c25b81a706ae001c0de8202806b00d49a288c700e600d401482df0ade0f5a050c11b05b611742ec8763010b133c14e4035806a110446286ff0e121a140794035805200d40a1874d11b601cc0a1874d08ba0b6c08d85d927b20a7404288f70ec6133a042c24702861d3461588fd0c1606a422e84090652050c22087710e0e1c2435f86851eee0b040a98085118e0624220844f01424d8438085270a4a486c2cd859f0d5a17f438b84d10ba2151c25f409f805201d2039c029116d01960108da4805730041b580d28053008422f8453004200a4015823f0f2500ae014802b013e0084008807300ca1bc478140c99d0a3a1a039c0731155027e0338029013e03240668a67229229da066c02108be028c37580008193027c06480cd00ca299c8228a64819b00a404f88c5019a231a04fc029013e019c11f80c8813f03bc0148567081e11040a186090d464d947d080e7262a166c383870901e2028c04f808f0d7e3ddc12386211dee0b02077c8b908be00a407788c516fa1c24342844101e71d9445540ef8042459c03f80008053117c01440d3888e034a04ac43f01290116112804481db008416740e988920a4a02fc02100bd0056010801481cb0e8478040d7804249f2068c021051d033601085328193008418340bb9ff20fb2059c5d30785023e010828881170084145408380420a1a03cc021059901be01082c680db008416440578c1e04c202ac259055d01162388370807f175c814402d84b20692014c029005a3e84384868508821d94531402d918600a6014802d185622aa016c40f028630ac52e933922c100a60148229005700843c94029805600a4531402b8052299c015802914ad00ae014803f005600842ef8fa10e123ddc784859b005a29940138e8703f63a12016c02d01ca28b2016c3bf02360b6c03585ab016a05c409f842f1f421c243428441004e054474d807f069e4cfa015c02d00ce1704801845d0056023a01fc029115500b67d087091eee4974553402b8b82103c2ec802101ce03c406184cf03da0a2a014cc2b00ca230a010c00d0052008416283ee805300847fc8029005a0114010802b0052004483b801700ae221c4b092bf123100ae0108ff90052004402a803f00561c1c3898f870da2496403782f480571034014801108c6106401593c712c900ae0158028807f01b401f802880df0ac444b406d804200a48638045002218646b3879509bd01560668028808b0154014801112a60084162806d0052011400890c7010600fa036c06d0bc2008408d82e101a23f5a036c021058a00a4022801100da2584863802c80db004419882f7264e2592022c011008a08ec4a54029804200a4162895480af008416285bb0baa035c9764029805201567fc80208053110401082c514b200a402a844100da23b2014c021058a11040a188bb1f421c24342900d02a10086014800d15c2008402b802915dd015e03780570052486202bc02900f22cc4043805680f300a456080c100ad01be008802912c501b6206911b0ec9015e0148a67118e01944b140558ee63e82014c029001a00845718029029e00344ae81430c0a003498d8acc80a31d345af404b82861d345944029805225040a1874d14b900a6165806d0042012c02881730052015c076805105fe01bc03c80c900a901e605d806c80df0db402ac05106060292014c051060601b401480b30b4e01540d785a7060628a40db81ba80ab09fc13e86012006488c09c4051809601b4014802101d20144077806f00f213e427b9223277a404c02a858500d3082c095405581c204bc0f14051809601b430480290042043c2b1808b05fa05bc028806915d901469c18f6900f2015407e805081df015c076c14512f6033c5a940e9a0ce01b202bc92d00ae288a063d1dd0c0e184c30140798bfe1804140910880df43cc912813c809701bc0368609087e00a4025830305fe031c0749181213a448403c8e6326aa4d842cd8225220245b44b040e985fe0c0c0898ed5015e026c064c27103d60a52063c30306da0296057809b81021b94303868b23b9012e037806d087e00a4010809b00de01b4833918100960c2a04dc2d105da196c89b909d13ad020608e81630e3101be043806c800b0014037406d80da10fc01088c9081e4c1c38486850eca2592036c06d059501e63a584c50ea901b6036895300da050c304931b154d01b6036843f226e031c48c406d805201b4443840f014a4c1a036c09b028601b408d82ff060602048b393d904ea09c4880807f0daa2282036c0c900f210fc03640c980f2))) (q (q (ReplayFast.packedGroup 6 0x1842017c00f08be004c02d844d00c2009a016c00f002e1104015877320b641fc37f8aec802f003c83f8965005a005c002802f0e0e490c48c402f881a4d644af40178b9a0014009891924861c1400b8707063e3f0c1ad895680570014007907f128226f48208a68800b00bc4a0800f00260b6c01a802f12be003c82d800502e600ac007801305b600d408d802f08be00c40b88435110e25843058eb90e0e3e1c11c90b112b6150c9384031816a00bc1198f5b12b10016007801305b600d408d802f02de02d4002895f110e250420783bf046602744ac402b8106003a009c00f20fe00ac009802f12c900ae0158013005e00b6007905b12c100ae009800f00561e640178887125e0acc6cd801d1d0d00ae009802f12be004c015802f00ee3ae42e6870b0dfa00c4497402b85b605cc121830a802f429c44340138056004c00b402b801e3fe422682f10226004c83f845f00560b4401680ab019a08a41808da6805b113422f802d060203340318a248057004c1838229001e3fe422682f1022641fc22f818300c626d2009c00f20fe004c82d802100561c9c6f1803ba6560f8a015c647003a00ac512894f122e253416c908d05521cec7ac90c104c63542015c647003a366c6ad819704b624fc7ac89148027003c00e802120b611340d680130056366c02a8a2480730b4417e809b245a356c6d382151af500ae00e802100be46ac33b8eb10f09004e007801d1ebe03c400982d105fa049c4de8021089a06b40524013801e00748408f5f01f6044c01080490121003e0078012803f065c497401392c6004c30c80508027017400f82db0042012c8a18013003e0174060811b05b6008422f8057085e05c419a80008027004c02e8021003e00bc015804b12c21034060845f26ca166c700800101924eec2c29013041632da015c01f00ba03040178013005610345be87091eee008421f93650b36022c08187cd00b100ae010893b112608b4207806b1c9a375c9b28c3b03ba166c03f93bb00764a5472d8353202601f200fc0130096017401c80210c32117c00f823f01ae0194206806724a20404029802b01c6023a033c61908be05f4039830505a2021200fc05d00ce044c08080530272007c2e3922080cf004c02e8039004210fc30c845f02fa49dc03280672522021a029c01300ba00e430c845f0172040403280530115017630c800f00260172036c1e30eee152a031c001180612a475140598fc23bac6e4404b8c3201440098619001e25840258b7c805709e401540578e4e0a0a02acd95253229b2028c00f1281012e3848f7726a2257a01bce9f01263802011cd5b1b6e089c63c40138046028401c85d9004617ec2cd90c70ec616548b3845f002600dc21f80db0c0a225c4968973127e26441538071009500de207840b1115004e86385d90ec617ec6f181130b2a459c30c806d00ce004c028865b06021b5452f829a8047008c02a803700731864007403792be25042958965087e4d843aa8fb1077e4dd2011c5d90b82030c01c805908ba0b6c08d8cdb27b20a74204824b00c6015c01b85770116040c01140598c32003c7a180588123044c075829480b301649074087910244dc44b4085912e1b4c4964083805e41fc4b24077805e221a018c415006101ce0be806518a20c12036c1130f763f348b3801280cf24e449e893f240a2452032c9a7135e24a490289b080bb258c4a8919312c1016621f896280af1764042401f8116007c047404b881e042433091a4805709dc78083e0803f09dc8a5400f8d8a00ac00f8029001e464c4e5402b803e003c0108b7d0e121a148b6844f0e0e182404a802b00b1003e00f8029001e275a00fc01f001e012c02b8aaf009740fc0a0804b16fa464c38486f520621d34589404ba07e05042ca874d1739007e0a0800f003e1d340a08ad1019e29c200fc04b02821d3481f80b915a9005e22f8790801f00a403289d900ca01747a1800f21ee150c2ea802900ce005c886801f1f1604ec42f406780ca01747a1856f05a2003c87b802921f2198c0598f6515a6019c43a887722560362033c3b5066e1ae42ab921280cb01747a1800f206200a403290270b36019c00b87ad003d019e78487551f6200a43b889f880cb3d0c2b782d10cbe3c249b283970e95004e7928efb002604e202ec05d02861d348208ad480bb050c3a680598052274202bd1931521012e22f80290095007e00f902680ab0b742b74051a2ce17647e681130ec604e402c829b1df6004e00986bc807700f401d808a809705f4032403f84d233ca014c029005e1104008803e805300a40a1802f0e9a02c2014c02900aa050c017801122ce0142014c02f002200a402b883c805300440178441005200fe37f87090d0a1d9452c4029805e00a4008804a805300a4017845d0022019c01f8b5d00af0eec02b403f80aa176426f805d028601b43a68441077618e49e9803e80db00a408080730b3601b439b4073805e00a47fc807300ee41b4096407780222d740df840b0d462d7a039c1010b8234d4036cf010115019e91d884080bb00440178ab480ab00bc00880551579016e03b802680ab00bc008805480af422452c40559856296201fc02f00da110423287091eee00a40878011027200fc2cd8f0916c100fe02a8b008073064c0c68082805f00a40b9810f005e0b7c0b7839f027e) (ReplayFast.packedGroup 6 0x97c65a40079cfa09946a240058056001c00283030012002c29e848d02b600342598051007d00360098019002e5012005c00900160012004c02b000a0c0c37280af0011002e2c3891e8013004c000833b1be1001600380130146004c0038037001a002c002802b003a00cc17f800300520024008803d0966005402994051fe625ea00ad1cd005a4402005c0a3014e2652004c0af0dca008401740078056012401b800b000e00ac181833b0b0e247c00040078016063401d802b0a7a000c0ad853b21ce0054028801f07060104114833b03ee42fc81c90bb034e001c004802702ee496c05f8364803f004c00186e5005602bc00f83010381007e005818d007614f40ad80510006007c01fc383079d007e29e803b001606340ad805121ce000c057803f00820cec1c18cd519a2007c2b690e91999010600980af0dca000c0e0403f82b6002c07c8003060d002e372802b015e004c005803d815e1b940408012807712cc37280af0026020400984b30dca00ac057800b8606002a019c0a70146266a015c6e5002602bc0198c78803302bc00c8013001a163a00dc457089200fa00cc0190bce004c006802b0a7a056c01d81770602006c02092c50af612546578517018a02bc00580a3007a0ef46784041805602bc00c800d008a0b0c02040459be2004a020c00d019100ee01580191efa14f2015c013001a00e200ccf83003200ac0068037802602bc37281c080570034057802b006e14742c54037815e003401d80e5079d006600c8589123d006611f80190c7e004c057800d006e247a00cc23f002605e4006804f01d20062005c00b1935006603f80af03be023400c8cc2807f026428f86aa802f005c7ee403d864a007a01bc587006d00ee3f08012807302bc01b402d80f200b49f9800900421aec01491850c563be4105803e805b00e4291802d00421aec0149185096e3be40224039a7e600241bd802d00421aec8c280290076089401c403b8b8600a201cccb504ba317a018cc9b0432334a016c0210d76013401893f3007a001c01685a4806318ac29e402d8c56034407680b704061d8c0de4029807200840184027804e47cc72f4023996a317c1328cd6803f073400f80051559007e4af8add0026028c006825280330cfc05483da802b005425b9221001e00040078015096e2f6c661800f002a461425b92211bd6004c6228e871a7e04947834015802a12cc0d18727008e0f8a00ac633001f008400e800f00320054007801d0042004c011801f17a202bc0f183dd01c1008e0098251049e1894070401f801e00740098041004635f413182611b0e33e4315801e8047004c020800f003a08849da801d0026007c314862f015e03845dd8e7a803f01b40094015801e00740098041004200642ca80050026005400f8d5a8033004c8e68f0f033e108a007c00f007602bc00980410046070a007c03b003a004c02080210032164c0148faf001d00a600c85930912121401d80af096a0bf4014801d002600840068005005a0244311820d00961a7c08589a714322ebc051807a805b00642c98489007602bc00e8013008200840078677041e00b200cc03b015e00740098041004209549558019001e18ac0344029801a00a400e802105b6166201dc0210e4e169401d402992a600a4555405381ba10c2028c0dd20bd008e3158022809704ac009400f801e012c13384ea809736641368d50801f003c680402d860600d4009400b85e63802001c02d00420e7402480130006002a022c04b00a209740228d1680a311ec647404b88c2086410f825d193900fe1ca804b04ba00fa025ce471962085c716400b8092002c6db4049803a01e201fc4611a3500b6016803980be004a016c039005a002c01080790c4a095477d85968073002c011402d8016004c01c80af005a041201cc51f0132012401c8051009600fc105809700f218b421c404b88020ffc14c804a80a31ddc9db404b8016004c8fb83fc8073026400690e10a3a49c41e680391c11012601f800b00260bf403c862d0c4e012c0288053245a004c0f080491a29014e00982fd01321ddc10386aa80a302645eb86aa8097012c3bb805100a6089c1528c9e80a7391c12d8e5280a30884252404b8d1a1dba024c25d03b100fe0058079089a147c318400b8a7a004c020862b232a008401f82552556002c8bb8756807f004c29e80410c5618bc0e180f707bd00e601f803907460eb45c8403f875e0ee41df8b8880732e841db8b8a806b35ec6ad821b18f1004601a80110f1d00d640280350072004c0208191031a064c0e1862b007e08a417e8379009237b4717821d1cf901260c8818d090100fe01c8035002601040c68193038618ac0c882b70b86371412d82bf23c100e603c8035806a1fe40098191031a064c7008e750d2a096c9ed40358322064c08b403180ea2542017c1c10025008e009802f0606008a017c0c7002500b6181812a8057107c0094017862a3f8c14f401394ae25040088a59000a053a007c03f19f50016007801720b60014016801305a2110482086528027003c015845f000a004c0be83090042017c6cd83ed2356356c33b8269041636e431580888027003c009802b1ff202ec017801d210200e401a830a805f005c0078013000a00ac016802f00623d7a01ac1ef012100c605d8ff9061a18d411f92ab1f3e)) (q (ReplayFast.packedGroup 3 0x240219115247a00340008ceb1d3a4adc0fa84970252090c00585671d0e03240128e1a8023000c007839d045218fc0ce8026801f000c0028039002500360018e9e8013071c001c003009201ba001c003015e00a401080790026022401a862b255e366c6dc826b1a05000e009800d00de000c11f8008801b01bc372849b00f1001e0038e5e80170d145ed4009801e01e2003c2290c0e001c0188cc3004200a40168cd70016069c23e93890011001e1148225042e3a7c7208029005a3abc00680470cba001a006c2251d3e0084114802d1d5e00a410b8e41034e11f49c48e7d04be3a42005c029008e19740114009997a) (ReplayFast.packedGroup 1 0x980af0002029c001400181962adc000801b015e004c00280088007000c6614001800600140098001083648b40034001800a003c00880030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26065 : (runProg 6 (evenMask 217) (s26065,get4 s26065 0) p26065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h29 h30 h64 h72 h78 h86 h87 h92 h93 h102 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s26065 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4375 u23 23) u27 27) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1039 u92 92),(R Z5269 u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z2237 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4904 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1352,(R (R Z5485 u86 86) u102 102),Z1352,Z1352⟩,⟨(R u113 Z2510 113),(R Z6936 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3439,(R (R Z7733 u30 30) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u106 Z501 106),Z5041,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1659,(R Z5609 u102 102),Z1659,Z1659⟩,⟨Z2676,(R Z7186 u16 16),Z2676,Z2676⟩,Z3735⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5150 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z2021,(R Z5794 u102 102),Z2021,Z2021⟩,⟨Z2872,(R (R Z7334 u16 16) u30 30),Z2872,Z2872⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5310,Z1107,Z1107⟩,⟨(R u45 Z2309 45),(R Z6764 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7569 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4938 u23 23) u87 87),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1424,(R (R Z5520 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u49 Z2529 49),(R Z6973 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z565,(R Z5064 u78 78),Z565,Z565⟩,⟨(R Z1756 u42 42),Z5647,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2726 113),(R Z7228 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3799⟩,⟨⟨(R Z931 u86 86),(R Z5175 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z2052,Z5843,Z2052,Z2052⟩,⟨Z2957,(R (R Z7366 u16 16) u30 30),Z2957,Z2957⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4580,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5358 u27 27),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2333 45),(R Z6840 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3235 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4974 u23 23) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5549 u23 23) u87 87),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u113 Z2602 113),(R Z7005 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩,⟨⟨(R u45 Z622 45),(R (R (R (R Z5088 u23 23) u78 78) u86 86) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1862,(R Z5690 u27 27),Z1862,Z1862⟩,⟨(R (R Z2786 u86 86) u102 102),(R (R Z7271 u64 64) u128 128),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,Z3861⟩,⟨⟨Z990,(R (R Z5210 u27 27) u86 86),Z990,Z990⟩,⟨Z2080,Z6072,Z2080,Z2080⟩,⟨(R u106 Z2988 106),(R (R Z7410 u64 64) u128 128),(R u106 Z2988 106),(R u106 Z2988 106)⟩,(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4644 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1315,(R (R (R Z5426 u23 23) u86 86) u87 87),Z1315,Z1315⟩,⟨(R Z2457 u16 16),(R Z6917 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4998 u27 27),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1617,(R (R Z5579 u23 23) u87 87),Z1617,Z1617⟩,⟨Z2652,(R Z7109 u30 30),Z2652,Z2652⟩,Z3653⟩,⟨⟨Z753,(R (R (R Z5112 u23 23) u78 78) u87 87),Z753,Z753⟩,⟨(R u45 Z1892 45),(R Z5766 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2837 u87 87),(R Z7309 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3884⟩,⟨⟨Z1006,Z5238,Z1006,Z1006⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R Z6412 u92 92),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨(R u107 Z3044 107),(R (R Z7433 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R (R Z4322 u27 27) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4388 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1065 u23 23),Z5275,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),Z6660,(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7478 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4909 u27 27) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1356 u92 92),(R Z5499 u86 86),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2515 113),Z6944,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,(R Z7744 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u43 Z519 43),Z5050,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5617 u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2682 49),Z7191,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5156 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2029,(R Z5818 u102 102),Z2029,Z2029⟩,⟨Z2885,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2885,Z2885⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4480 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,(R (R (R Z5328 u23 23) u27 27) u87 87),Z1201,Z1201⟩,⟨(R u109 Z2313 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3193,(R (R Z7577 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z267,Z4951,Z267,Z267⟩,⟨Z1428,(R (R (R Z5525 u23 23) u27 27) u87 87),Z1428,Z1428⟩,⟨(R u113 Z2550 113),Z6980,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3517,(R (R Z7814 u64 64) u128 128),Z3517,Z3517⟩⟩,⟨⟨(R Z587 u16 16),(R Z5070 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1784,(R (R Z5664 u27 27) u102 102),Z1784,Z1784⟩,⟨Z2748,(R Z7238 u92 92),Z2748,Z2748⟩,Z3823⟩,⟨⟨Z936,(R Z5187 u78 78),Z936,Z936⟩,⟨(R u8 Z2056 8),Z5850,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2971 u42 42),(R Z7379 u16 16),(R Z2971 u42 42),(R Z2971 u42 42)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1278 u27 27),(R Z5393 u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3250,Z7641,Z3250,Z3250⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4978 u23 23) u87 87),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5557 u23 23) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2613 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩,⟨⟨(R u109 Z659 109),(R (R Z5095 u78 78) u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1869,(R Z5699 u27 27),Z1869,Z1869⟩,⟨Z2795,(R Z7293 u16 16),Z2795,Z2795⟩,Z3868⟩,⟨⟨Z994,(R Z5219 u86 86),Z994,Z994⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6108 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2994,(R Z7414 u30 30),Z2994,Z2994⟩,Z4240⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4696,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1322,(R (R (R Z5430 u23 23) u86 86) u87 87),Z1322,Z1322⟩,⟨Z2476,(R Z6921 u16 16),Z2476,Z2476⟩,⟨Z3359,(R (R Z7684 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z437 65),(R Z5013 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5583 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2662,(R Z7139 u30 30),Z2662,Z2662⟩,Z3665⟩,⟨⟨Z772,(R Z5117 u78 78),Z772,Z772⟩,⟨(R Z1939 u102 102),Z5772,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2841,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2841,Z2841⟩,Z3962⟩,⟨⟨Z1016,Z5244,Z1016,Z1016⟩,⟨(R u43 Z2213 43),Z6452,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3061,Z7440,Z3061,Z3061⟩,(R (R Z4340 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4408 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5290 u102 102),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u43 Z2250 43),(R Z6715 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3139 109),(R Z7502 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4917 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1403,(R (R (R Z5509 u23 23) u27 27) u87 87),Z1403,Z1403⟩,⟨(R u113 Z2519 113),(R Z6961 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u107 Z547 107),Z5055,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5629 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2708 113),Z7198,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2041,(R Z5828 u102 102),Z2041,Z2041⟩,⟨(R u49 Z2902 49),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4494 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1216,(R (R Z5338 u23 23) u87 87),Z1216,Z1216⟩,⟨(R u109 Z2320 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),(R Z7593 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z4958 u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1432,(R (R (R Z5530 u23 23) u27 27) u87 87),Z1432,Z1432⟩,⟨(R u113 Z2554 113),Z6988,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3546⟩,⟨⟨Z592,(R Z5075 u78 78),Z592,Z592⟩,⟨(R u107 Z1827 107),(R Z5670 u27 27),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2757,(R (R Z7247 u64 64) u128 128),Z2757,Z2757⟩,Z3842⟩,⟨⟨Z970,(R Z5191 u78 78),Z970,Z970⟩,⟨Z2060,Z5872,Z2060,Z2060⟩,⟨Z2976,(R Z7388 u16 16),Z2976,Z2976⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1302 u93 93),Z5414,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6901 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3261 u128 128),(R Z7647 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4983 u102 102),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1572,(R (R (R Z5563 u23 23) u87 87) u102 102),Z1572,Z1572⟩,⟨Z2628,(R (R Z7030 u64 64) u128 128),Z2628,Z2628⟩,Z3619⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1879,(R Z5705 u27 27),Z1879,Z1879⟩,⟨Z2816,(R (R Z7297 u16 16) u92 92),Z2816,Z2816⟩,Z3876⟩,⟨⟨Z998,(R (R (R Z5227 u23 23) u87 87) u102 102),Z998,Z998⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6236 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R u43 Z3016 43),(R (R Z7422 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩,Z4252⟩⟩,⟨⟨⟨Z161,Z4710,Z161,Z161⟩,⟨Z1338,(R (R (R Z5446 u27 27) u86 86) u102 102),Z1338,Z1338⟩,⟨(R u49 Z2490 49),(R Z6925 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z459,(R Z5021 u102 102),Z459,Z459⟩,⟨Z1630,(R Z5588 u27 27),Z1630,Z1630⟩,⟨Z2667,(R (R Z7171 u64 64) u128 128),Z2667,Z2667⟩,Z3677⟩,⟨⟨Z776,(R Z5124 u78 78),Z776,Z776⟩,⟨Z1965,Z5784,Z1965,Z1965⟩,⟨Z2852,(R (R Z7323 u16 16) u30 30),Z2852,Z2852⟩,(R (R Z4066 u23 23) u87 87)⟩,⟨⟨Z1022,(R Z5249 u27 27),Z1022,Z1022⟩,⟨(R u43 Z2218 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3075 u64 64),(R Z7445 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4358 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4416 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,Z5304,Z1099,Z1099⟩,⟨(R u45 Z2300 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4923 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1409 u92 92),(R (R Z5516 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2525 49),Z6969,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5637,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2718 113),(R Z7217 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3774⟩,⟨⟨Z906,(R (R Z5169 u78 78) u102 102),Z906,Z906⟩,⟨Z2048,(R Z5834 u102 102),Z2048,Z2048⟩,⟨(R Z2942 u105 105),(R (R Z7360 u16 16) u92 92),(R Z2942 u105 105),(R Z2942 u105 105)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4510 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1220 8),Z5347,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z6809 u30 30),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R Z3210 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u8 Z309 8),(R (R (R Z4967 u23 23) u27 27) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1478 29),(R (R Z5544 u23 23) u87 87),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2558 113),(R Z6996 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3560⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z5083 u78 78),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1853,(R (R Z5682 u27 27) u102 102),Z1853,Z1853⟩,⟨(R Z2782 u86 86),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3854⟩,⟨⟨(R Z985 u87 87),(R Z5196 u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u8 Z2065 8),(R Z6037 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u106 Z2984 106),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩,(R Z4207 u27 27)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4636 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R (R (R Z5421 u23 23) u86 86) u87 87),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6907 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,(R Z7654 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u8 Z369 8),Z4990,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1588 29),(R (R Z5569 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2648,(R Z7053 u16 16),Z2648,Z2648⟩,Z3637⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1887 u108 108),Z5754,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2830,(R Z7305 u16 16),Z2830,Z2830⟩,Z3880⟩,⟨⟨Z1002,(R (R Z5233 u23 23) u87 87),Z1002,Z1002⟩,⟨(R u106 Z2201 106),(R Z6313 u30 30),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u107 Z3035 107),Z7426,(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4310⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4720,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1342,(R (R Z5453 u27 27) u86 86),Z1342,Z1342⟩,⟨(R u113 Z2506 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3433,(R (R Z7726 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R Z484 u42 42),(R Z5033 u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5595 u27 27),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2672,(R Z7176 u16 16),Z2672,Z2672⟩,Z3684⟩,⟨⟨Z822,(R (R Z5135 u27 27) u78 78),Z822,Z822⟩,⟨Z2006,Z5788,Z2006,Z2006⟩,⟨(R Z2865 u64 64),(R Z7330 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4084⟩,⟨⟨Z1031,(R Z5254 u27 27),Z1031,Z1031⟩,⟨(R u43 Z2224 43),(R (R Z6533 u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z7452 u64 64) u92 92) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,(R (R Z4370 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4376 u23 23) u27 27) u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u92 92),Z5270,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z2238 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,Z7464,Z3105,Z3105⟩⟩,⟨⟨(R u1 Z195 1),(R Z4905 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R (R Z5487 u86 86) u102 102),Z1353,Z1353⟩,⟨(R u113 Z2511 113),(R Z6937 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,(R (R Z7737 u30 30) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u106 Z505 106),Z5047,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1665,Z5610,Z1665,Z1665⟩,⟨Z2677,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2677,Z2677⟩,Z3739⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5153 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z2022,Z5798,Z2022,Z2022⟩,⟨Z2876,(R Z7338 u16 16),Z2876,Z2876⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4468,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z5311,Z1108,Z1108⟩,⟨(R u45 Z2310 45),(R Z6765 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3183 u30 30),Z7570,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u8 Z261 8),Z4939,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1425,(R (R (R Z5522 u23 23) u27 27) u87 87),Z1425,Z1425⟩,⟨(R u49 Z2530 49),Z6974,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z573,(R (R Z5065 u78 78) u102 102),Z573,Z573⟩,⟨(R u106 Z1771 106),Z5649,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2734,Z7234,Z2734,Z2734⟩,Z3800⟩,⟨⟨(R Z932 u86 86),(R Z5176 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u8 Z2053 8),Z5847,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2959,(R (R Z7368 u16 16) u30 30),Z2959,Z2959⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4582,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5362 u27 27),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2337 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3236 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4975 u23 23) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u29 Z1492 29),(R (R Z5550 u23 23) u87 87),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u113 Z2603 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3595⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5089 u78 78) u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1863,(R Z5691 u27 27),Z1863,Z1863⟩,⟨Z2787,Z7288,Z2787,Z2787⟩,Z3863⟩,⟨⟨Z991,(R (R Z5214 u86 86) u102 102),Z991,Z991⟩,⟨Z2081,Z6073,Z2081,Z2081⟩,⟨(R u106 Z2989 106),Z7411,(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4648 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1316,(R (R (R Z5427 u23 23) u86 86) u87 87),Z1316,Z1316⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6918 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3351,(R (R Z7666 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4999 u27 27),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5580 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2653,Z7110,Z2653,Z2653⟩,Z3654⟩,⟨⟨Z755,(R (R (R Z5113 u23 23) u78 78) u87 87),Z755,Z755⟩,⟨Z1913,(R Z5767 u102 102),Z1913,Z1913⟩,⟨(R Z2838 u87 87),(R (R Z7310 u16 16) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3885⟩,⟨⟨Z1007,(R Z5239 u102 102),Z1007,Z1007⟩,⟨(R u106 (R Z2206 u105 105) 106),Z6420,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R u107 Z3045 107),(R Z7434 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R (R Z4324 u27 27) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z5276,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u43 Z2247 43),Z6664,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7484,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4912 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1359 u92 92),(R Z5503 u86 86),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u43 Z525 43),Z5051,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5623,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2687 49),(R Z7192 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5157 u78 78) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2032,(R Z5819 u102 102),Z2032,Z2032⟩,⟨(R Z2888 u128 128),(R (R Z7344 u16 16) u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4482 u27 27) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1212,(R (R Z5331 u23 23) u87 87),Z1212,Z1212⟩,⟨(R u109 Z2315 109),(R Z6774 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3202,(R Z7579 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z4952 u23 23) u86 86) u87 87),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1429,(R (R (R Z5527 u23 23) u27 27) u87 87),Z1429,Z1429⟩,⟨(R u113 Z2551 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3519,(R (R Z7839 u64 64) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R Z588 u16 16),(R Z5071 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5665 u27 27),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2749,Z7240,Z2749,Z2749⟩,Z3826⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5188 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2057,Z5851,Z2057,Z2057⟩,⟨(R Z2972 u42 42),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4604,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1283,(R Z5394 u102 102),Z1283,Z1283⟩,⟨(R u109 Z2358 109),(R Z6892 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3252,(R (R Z7642 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u8 Z356 8),(R Z4979 u27 27),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5558 u23 23) u87 87),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2614 113),Z7023,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3615⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5098 u78 78) u86 86),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1870,(R Z5700 u27 27),Z1870,Z1870⟩,⟨Z2801,(R Z7294 u16 16),Z2801,Z2801⟩,Z3873⟩,⟨⟨Z995,(R (R Z5222 u23 23) u87 87),Z995,Z995⟩,⟨(R (R Z2098 u72 72) u102 102),Z6148,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2999,Z7415,Z2999,Z2999⟩,Z4244⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4700,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1323,(R Z5438 u86 86),Z1323,Z1323⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6922 u16 16) u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3392,(R (R Z7687 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z440 65),Z5014,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1623 u87 87),(R (R Z5584 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2663,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2663,Z2663⟩,Z3671⟩,⟨⟨Z773,(R Z5118 u78 78),Z773,Z773⟩,⟨Z1953,Z5773,Z1953,Z1953⟩,⟨Z2844,(R Z7320 u16 16),Z2844,Z2844⟩,(R Z4052 u78 78)⟩,⟨⟨Z1018,Z5245,Z1018,Z1018⟩,⟨(R u43 Z2214 43),(R Z6456 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,Z7442,Z3067,Z3067⟩,(R Z4350 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4410 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5294,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u43 Z2251 43),Z6716,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),Z7507,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4918 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,(R (R Z5511 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u113 Z2521 113),(R Z6962 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u107 Z548 107),Z5056,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5631 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2712 113),Z7200,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5165 u78 78) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2043,(R Z5830 u102 102),Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4496 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1217 8),(R (R Z5339 u23 23) u87 87),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2325 109),(R Z6784 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3206 u128 128),(R Z7595 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R Z4961 u86 86),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1433,(R (R (R Z5531 u23 23) u27 27) u87 87),Z1433,Z1433⟩,⟨(R u113 Z2555 113),Z6990,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩,⟨⟨Z602,(R (R Z5076 u27 27) u78 78),Z602,Z602⟩,⟨(R u107 Z1828 107),(R Z5677 u27 27),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2762,(R (R Z7248 u30 30) u92 92),Z2762,Z2762⟩,Z3843⟩,⟨⟨Z971,(R Z5192 u78 78),Z971,Z971⟩,⟨(R u8 Z2062 8),Z5953,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u106 Z2978 106),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1304,Z5416,Z1304,Z1304⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6902,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3262 u128 128),(R Z7648 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u8 Z363 8),Z4984,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1575 29),(R (R (R Z5564 u23 23) u87 87) u102 102),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2645,(R (R Z7033 u64 64) u128 128),Z2645,Z2645⟩,Z3620⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1882,(R Z5706 u27 27),Z1882,Z1882⟩,⟨Z2818,(R (R Z7298 u16 16) u30 30),Z2818,Z2818⟩,Z3877⟩,⟨⟨Z999,(R (R Z5230 u23 23) u87 87),Z999,Z999⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u107 Z3028 107),Z7423,(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4268 u27 27)⟩⟩,⟨⟨⟨Z165,Z4712,Z165,Z165⟩,⟨Z1339,(R (R Z5449 u27 27) u86 86),Z1339,Z1339⟩,⟨(R u49 Z2495 49),(R Z6927 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3417,(R Z7697 u30 30),Z3417,Z3417⟩⟩,⟨⟨Z460,Z5026,Z460,Z460⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5590 u27 27) u102 102),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2668,(R Z7173 u16 16),Z2668,Z2668⟩,Z3680⟩,⟨⟨Z809,(R Z5126 u78 78),Z809,Z809⟩,⟨Z1967,Z5785,Z1967,Z1967⟩,⟨Z2853,(R Z7325 u16 16),Z2853,Z2853⟩,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z1025,(R (R Z5250 u27 27) u102 102),Z1025,Z1025⟩,⟨(R u43 Z2221 43),(R Z6497 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3076,(R Z7448 u92 92),Z3076,Z3076⟩,(R Z4360 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4420 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z5307,Z1101,Z1101⟩,⟨(R u45 Z2301 45),(R Z6732 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3179 u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z244,Z4924,Z244,Z244⟩,⟨(R Z1410 u92 92),(R (R Z5517 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2526 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u107 Z557 107),(R Z5060 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1731,Z5643,Z1731,Z1731⟩,⟨(R u113 Z2719 113),Z7223,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3784⟩,⟨⟨Z908,(R (R Z5170 u78 78) u102 102),Z908,Z908⟩,⟨Z2049,(R Z5835 u102 102),Z2049,Z2049⟩,⟨Z2946,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2946,Z2946⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4512 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1221 8),Z5349,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2329,(R Z6820 u30 30),Z2329,Z2329⟩,⟨Z3211,Z7608,Z3211,Z3211⟩⟩,⟨⟨Z341,(R (R Z4969 u23 23) u87 87),Z341,Z341⟩,⟨(R u29 Z1479 29),(R (R Z5546 u23 23) u87 87),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u49 Z2579 49),(R Z6997 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3566⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5085 u78 78),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1858,(R (R Z5684 u27 27) u102 102),Z1858,Z1858⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7257 u30 30),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3858⟩,⟨⟨Z986,Z5205,Z986,Z986⟩,⟨(R u8 Z2067 8),(R Z6040 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2985,Z7399,Z2985,Z2985⟩,(R Z4208 u27 27)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4638 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1309,(R (R (R Z5422 u23 23) u86 86) u87 87),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6913,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3326,(R Z7655 u30 30),Z3326,Z3326⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4994 u27 27) u102 102),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1604,(R (R Z5570 u23 23) u87 87),Z1604,Z1604⟩,⟨Z2649,(R Z7054 u16 16),Z2649,Z2649⟩,Z3639⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1888 u108 108),Z5757,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2834,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2834,Z2834⟩,Z3881⟩,⟨⟨Z1003,(R (R Z5234 u23 23) u87 87),Z1003,Z1003⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),Z6320,(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,⟨(R u107 Z3037 107),Z7429,(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4312⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4724,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1343,(R (R Z5473 u86 86) u102 102),Z1343,Z1343⟩,⟨(R u113 Z2507 113),Z6933,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,Z7728,Z3434,Z3434⟩⟩,⟨⟨(R u106 Z489 106),(R Z5034 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5596 u27 27),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2673,(R (R Z7178 u16 16) u92 92),Z2673,Z2673⟩,Z3688⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z5137 u27 27) u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z2017,(R Z5789 u102 102),Z2017,Z2017⟩,⟨Z2867,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2867,Z2867⟩,Z4088⟩,⟨⟨Z1034,(R Z5255 u27 27),Z1034,Z1034⟩,⟨(R u43 Z2225 43),(R Z6556 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7453 u30 30),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,(R (R Z4372 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4382 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1041 u92 92),Z5273,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z2239 107),Z6616,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),Z7466,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4906 u78 78) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1354 u92 92),(R Z5489 u86 86),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2512 113),Z6938,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,(R (R Z7739 u30 30) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z506 u78 78),Z5048,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1672 u92 92),Z5612,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2679,Z7189,Z2679,Z2679⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5154 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2025,Z5814,Z2025,Z2025⟩,⟨Z2879,(R Z7339 u16 16),Z2879,Z2879⟩,Z4112⟩⟩,⟨⟨⟨Z35,(R Z4474 u27 27),Z35,Z35⟩,⟨Z1111,(R (R (R Z5313 u23 23) u86 86) u87 87),Z1111,Z1111⟩,⟨(R u45 Z2311 45),(R Z6766 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7574,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z262 8),Z4943,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1426,(R (R (R Z5523 u23 23) u27 27) u87 87),Z1426,Z1426⟩,⟨(R u49 Z2532 49),Z6977,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,(R (R Z7807 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z579,(R Z5066 u78 78),Z579,Z579⟩,⟨(R u106 Z1772 106),Z5652,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2736,Z7236,Z2736,Z2736⟩,Z3810⟩,⟨⟨Z933,(R Z5177 u78 78),Z933,Z933⟩,⟨Z2054,Z5848,Z2054,Z2054⟩,⟨Z2968,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2968,Z2968⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4584,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5382 u102 102),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u45 Z2338 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3237,(R Z7633 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4976 u23 23) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1558,(R (R Z5555 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u113 Z2604 113),Z7012,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3596⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5090 u27 27) u78 78) u86 86),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1866,(R Z5692 u27 27),Z1866,Z1866⟩,⟨Z2789,(R (R Z7289 u64 64) u128 128),Z2789,Z2789⟩,Z3864⟩,⟨⟨Z992,(R Z5217 u86 86),Z992,Z992⟩,⟨Z2083,Z6085,Z2083,Z2083⟩,⟨(R u106 Z2991 106),Z7412,(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4236⟩⟩,⟨⟨⟨Z141,Z4656,Z141,Z141⟩,⟨Z1317,(R (R (R Z5428 u23 23) u86 86) u87 87),Z1317,Z1317⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6919 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3352,(R (R Z7681 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z414 1),(R Z5000 u27 27),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5581 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2654,(R (R Z7117 u64 64) u128 128),Z2654,Z2654⟩,Z3656⟩,⟨⟨Z756,(R (R (R Z5114 u23 23) u78 78) u87 87),Z756,Z756⟩,⟨(R u109 Z1930 109),Z5770,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2839 u87 87),(R Z7316 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3886⟩,⟨⟨Z1008,Z5242,Z1008,Z1008⟩,⟨(R u43 Z2210 43),Z6444,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3047,(R Z7435 u30 30),Z3047,Z3047⟩,(R Z4336 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4396 u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z5288 u102 102),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u43 Z2248 43),Z6692,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3134 109),(R (R Z7485 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4913 u78 78) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1397,(R Z5505 u86 86),Z1397,Z1397⟩,⟨(R u113 Z2517 113),Z6959,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u107 Z542 107),Z5053,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5624,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2688 49),(R Z7193 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5158 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2034,(R Z5820 u102 102),Z2034,Z2034⟩,⟨(R Z2891 u128 128),(R Z7349 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4484 u27 27) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1213 8),(R (R (R Z5332 u23 23) u87 87) u102 102),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 Z2316 109),(R Z6775 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3203,Z7584,Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4953 u86 86),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1430,(R (R (R Z5528 u23 23) u27 27) u87 87),Z1430,Z1430⟩,⟨(R u113 Z2552 113),(R Z6982 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,(R (R Z7845 u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨(R Z590 u16 16),(R Z5072 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5667 u27 27),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2750,Z7244,Z2750,Z2750⟩,Z3829⟩,⟨⟨(R Z959 u23 23),(R Z5189 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u8 Z2058 8),Z5866,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2973,(R Z7385 u16 16),Z2973,Z2973⟩,(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨Z87,Z4612,Z87,Z87⟩,⟨Z1284,(R Z5396 u102 102),Z1284,Z1284⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6893,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3258 u128 128),(R (R Z7643 u30 30) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u8 Z357 8),Z4981,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z5561 u23 23) u87 87) u102 102),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2616 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5099 u78 78) u86 86),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1875,(R Z5701 u27 27),Z1875,Z1875⟩,⟨Z2804,(R Z7295 u16 16),Z2804,Z2804⟩,Z3874⟩,⟨⟨Z996,(R (R (R Z5223 u23 23) u27 27) u87 87),Z996,Z996⟩,⟨(R (R Z2099 u72 72) u102 102),Z6156,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R u43 Z3005 43),Z7419,(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4246⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4704,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1327,(R Z5440 u86 86),Z1327,Z1327⟩,⟨(R Z2483 u108 108),(R (R Z6923 u16 16) u30 30),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3393,(R Z7693 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z446 65),Z5018,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5585 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2665,(R (R Z7151 u64 64) u128 128),Z2665,Z2665⟩,Z3672⟩,⟨⟨Z774,(R Z5120 u78 78),Z774,Z774⟩,⟨Z1962,Z5782,Z1962,Z1962⟩,⟨Z2846,(R Z7321 u16 16),Z2846,Z2846⟩,Z4056⟩,⟨⟨Z1019,Z5246,Z1019,Z1019⟩,⟨(R u43 Z2216 43),Z6464,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3073 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4352 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4412 u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,Z5296,Z1096,Z1096⟩,⟨(R u43 Z2252 43),(R Z6721 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3145 109),(R (R Z7511 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4919 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1407 u92 92),(R (R (R Z5513 u23 23) u87 87) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2522,Z6963,Z2522,Z2522⟩,⟨Z3464,(R Z7774 u30 30),Z3464,Z3464⟩⟩,⟨⟨(R u107 Z551 107),(R Z5057 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5634,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3765⟩,⟨⟨Z883,(R (R Z5167 u78 78) u102 102),Z883,Z883⟩,⟨Z2044,(R Z5832 u102 102),Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4142 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4504 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1218 8),(R Z5340 u27 27),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z2326 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3207 u128 128),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z300,(R Z4963 u86 86),Z300,Z300⟩,⟨(R Z1437 u27 27),(R (R Z5542 u23 23) u87 87),(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R u113 Z2556 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3553⟩,⟨⟨(R Z613 u108 108),(R Z5078 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1833,(R Z5678 u27 27),Z1833,Z1833⟩,⟨Z2771,(R Z7253 u92 92),Z2771,Z2771⟩,Z3847⟩,⟨⟨(R Z983 u87 87),(R (R Z5194 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2063,(R Z5993 u30 30),Z2063,Z2063⟩,⟨Z2979,(R Z7393 u16 16),Z2979,Z2979⟩,(R Z4205 u27 27)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4624 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1305 u93 93),(R (R (R Z5418 u23 23) u86 86) u87 87),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6904,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3263,(R Z7650 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u8 Z365 8),Z4987,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1576 29),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2646,(R (R Z7035 u64 64) u128 128),Z2646,Z2646⟩,Z3632⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1884 u108 108),(R Z5707 u27 27),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2821,(R Z7302 u16 16),Z2821,Z2821⟩,Z3878⟩,⟨⟨Z1000,(R (R Z5231 u23 23) u87 87),Z1000,Z1000⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3031 107),(R Z7424 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z4280⟩⟩,⟨⟨⟨Z181,Z4714,Z181,Z181⟩,⟨Z1340,(R (R Z5450 u27 27) u86 86),Z1340,Z1340⟩,⟨(R u49 Z2496 49),(R Z6928 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3418,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z471,(R Z5031 u102 102),Z471,Z471⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5591 u27 27),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2669,(R Z7174 u16 16),Z2669,Z2669⟩,Z3682⟩,⟨⟨Z810,(R (R (R Z5130 u27 27) u78 78) u102 102),Z810,Z810⟩,⟨Z1968,Z5786,Z1968,Z1968⟩,⟨Z2856,(R Z7327 u16 16),Z2856,Z2856⟩,(R Z4074 u27 27)⟩,⟨⟨Z1027,(R Z5251 u27 27),Z1027,Z1027⟩,⟨(R u43 Z2222 43),Z6520,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3077 u64 64),(R Z7449 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R Z4364 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4450,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5308,Z1102,Z1102⟩,⟨(R u45 Z2306 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7567,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z247,(R Z4925 u27 27),Z247,Z247⟩,⟨(R Z1411 u92 92),(R (R Z5518 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2527 49),Z6971,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5061 u27 27) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1754,Z5644,Z1754,Z1754⟩,⟨(R u113 Z2720 113),Z7225,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩,⟨⟨Z924,(R (R Z5171 u78 78) u102 102),Z924,Z924⟩,⟨Z2050,(R Z5836 u102 102),Z2050,Z2050⟩,⟨Z2947,(R (R Z7362 u16 16) u30 30),Z2947,Z2947⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4554,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1223 u23 23),Z5351,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z2331 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z344,(R (R Z4970 u23 23) u87 87),Z344,Z344⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5547 u23 23) u87 87),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u49 Z2588 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3581⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z5086 u78 78),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1859,(R (R Z5685 u27 27) u102 102),Z1859,Z1859⟩,⟨(R (R Z2784 u86 86) u102 102),(R Z7263 u30 30),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,Z3859⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5208 u23 23) u86 86) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u8 Z2068 8),Z6044,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u106 Z2986 106),(R Z7401 u92 92),(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4640 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1310,(R (R (R (R Z5423 u23 23) u86 86) u87 87) u102 102),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6915,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3327,(R Z7656 u30 30),Z3327,Z3327⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4995 u27 27),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1605,(R (R Z5577 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2650,(R Z7055 u16 16),Z2650,Z2650⟩,Z3641⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1889 u108 108),Z5758,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R Z2835 u87 87),(R Z7307 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3882⟩,⟨⟨Z1004,(R Z5235 u27 27),Z1004,Z1004⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),Z6336,(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,⟨(R u107 Z3041 107),Z7430,(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R (R (R Z4314 u23 23) u86 86) u87 87)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4728,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1350,(R (R Z5483 u86 86) u102 102),Z1350,Z1350⟩,⟨(R u113 Z2508 113),Z6934,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3436,(R (R Z7729 u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z499,(R Z5035 u102 102),Z499,Z499⟩,⟨Z1653,(R Z5597 u27 27),Z1653,Z1653⟩,⟨Z2674,(R (R Z7179 u16 16) u30 30),Z2674,Z2674⟩,Z3719⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5148 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z2018,(R Z5792 u102 102),Z2018,Z2018⟩,⟨Z2869,(R Z7332 u16 16),Z2869,Z2869⟩,(R Z4092 u102 102)⟩,⟨⟨(R Z1036 u92 92),(R Z5256 u27 27),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z2235 107),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7457 u30 30),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩,(R (R (R Z4373 u23 23) u27 27) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4384 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,Z5274,Z1042,Z1042⟩,⟨(R u107 Z2240 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3113 45),(R (R Z7467 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1355 u92 92),(R Z5491 u86 86),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2513 113),Z6942,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z512,Z5049,Z512,Z512⟩,⟨(R (R Z1673 u92 92) u128 128),Z5614,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2680,Z7190,Z2680,Z2680⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5155 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2028,Z5816,Z2028,Z2028⟩,⟨Z2882,(R Z7341 u16 16),Z2882,Z2882⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4476 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z5327 u23 23) u87 87),Z1114,Z1114⟩,⟨(R u45 Z2312 45),(R Z6767 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3191,Z7576,Z3191,Z3191⟩⟩,⟨⟨(R u8 Z263 8),(R Z4944 u102 102),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1427,(R (R (R (R Z5524 u23 23) u27 27) u87 87) u102 102),Z1427,Z1427⟩,⟨(R u113 Z2549 113),Z6978,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,Z7813,Z3506,Z3506⟩⟩,⟨⟨(R Z586 u16 16),(R Z5069 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1780 u102 102),(R Z5663 u27 27),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2745,(R (R Z7237 u64 64) u128 128),Z2745,Z2745⟩,Z3813⟩,⟨⟨(R Z934 u86 86),(R Z5184 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2055,Z5849,Z2055,Z2055⟩,⟨(R Z2970 u42 42),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4592 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,Z5389,Z1254,Z1254⟩,⟨(R u45 Z2339 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3248,Z7639,Z3248,Z3248⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4977 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5556 u23 23) u87 87),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u113 Z2605 113),Z7014,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨(R u109 Z657 109),(R (R Z5093 u78 78) u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1867,(R Z5698 u27 27),Z1867,Z1867⟩,⟨Z2792,(R (R Z7292 u64 64) u128 128),Z2792,Z2792⟩,Z3866⟩,⟨⟨Z993,(R Z5218 u86 86),Z993,Z993⟩,⟨Z2092,(R (R Z6097 u64 64) u128 128),Z2092,Z2092⟩,⟨(R u106 Z2992 106),(R Z7413 u92 92),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4238⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4666,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1321,(R (R (R Z5429 u23 23) u86 86) u87 87),Z1321,Z1321⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6920 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3357,Z7683,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z434 65),(R Z5001 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1621 u93 93),(R (R Z5582 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2659,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2659,Z2659⟩,Z3658⟩,⟨⟨Z758,(R (R Z5115 u27 27) u78 78),Z758,Z758⟩,⟨(R u109 Z1931 109),Z5771,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2840,(R Z7318 u16 16),Z2840,Z2840⟩,(R Z3942 u102 102)⟩,⟨⟨Z1009,Z5243,Z1009,Z1009⟩,⟨(R u43 Z2212 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,Z7436,Z3052,Z3052⟩,(R (R Z4338 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4404 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5289 u102 102),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2249 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3137 109),(R (R Z7488 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4914 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1400,(R Z5507 u86 86),Z1400,Z1400⟩,⟨(R u113 Z2518 113),Z6960,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z7764 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u107 Z545 107),Z5054,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1678,(R Z5628 u102 102),Z1678,Z1678⟩,⟨(R u49 Z2694 49),Z7194,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5161 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2035,(R Z5821 u102 102),Z2035,Z2035⟩,⟨(R Z2892 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4486 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1215 8),(R (R Z5335 u23 23) u87 87),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2317 109),(R Z6777 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3204,(R (R Z7587 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R Z4954 u27 27) u86 86),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1431,(R (R (R Z5529 u23 23) u27 27) u87 87),Z1431,Z1431⟩,⟨(R u113 Z2553 113),(R Z6983 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3545,(R (R Z7851 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5669 u27 27),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2754,Z7246,Z2754,Z2754⟩,Z3830⟩,⟨⟨(R Z960 u27 27),(R Z5190 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u8 Z2059 8),Z5867,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u106 Z2975 106),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1301 u93 93),Z5411,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3260 u128 128),(R Z7644 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u8 Z359 8),Z4982,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R (R Z5562 u23 23) u87 87) u102 102),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u113 Z2617 113),Z7027,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3618⟩,⟨⟨(R Z693 u16 16),(R (R Z5101 u78 78) u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1876,(R Z5702 u27 27),Z1876,Z1876⟩,⟨Z2815,(R Z7296 u16 16),Z2815,Z2815⟩,Z3875⟩,⟨⟨Z997,(R (R Z5226 u23 23) u87 87),Z997,Z997⟩,⟨(R Z2100 u72 72),(R (R Z6168 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u43 Z3011 43),Z7421,(R u43 Z3011 43),(R u43 Z3011 43)⟩,Z4248⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4708,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1333 u30 30),(R Z5442 u86 86),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z6924 u16 16),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3395,(R Z7695 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z449 65),Z5019,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1625,(R (R Z5586 u23 23) u87 87),Z1625,Z1625⟩,⟨Z2666,(R (R Z7162 u64 64) u128 128),Z2666,Z2666⟩,Z3675⟩,⟨⟨Z775,(R Z5123 u78 78),Z775,Z775⟩,⟨Z1964,Z5783,Z1964,Z1964⟩,⟨Z2850,(R (R Z7322 u16 16) u92 92),Z2850,Z2850⟩,Z4060⟩,⟨⟨Z1021,(R Z5248 u27 27),Z1021,Z1021⟩,⟨(R u43 Z2217 43),Z6488,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3074 u64 64),(R (R Z7444 u30 30) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R Z4356 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4414 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,Z5303,Z1098,Z1098⟩,⟨(R u45 Z2299 45),(R Z6722 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3153 u93 93),(R Z7526 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4920 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1408 u92 92),(R (R Z5514 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2523 49),Z6967,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3465,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z5058 u78 78) u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5636,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2714 113),Z7215,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3769⟩,⟨⟨Z894,(R (R Z5168 u78 78) u102 102),Z894,Z894⟩,⟨Z2046,(R Z5833 u102 102),Z2046,Z2046⟩,⟨(R u113 Z2937 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4144 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4508 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1219,(R Z5344 u102 102),Z1219,Z1219⟩,⟨(R u109 Z2327 109),(R Z6808 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3208 u128 128),(R Z7601 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4966 u23 23) u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u29 Z1477 29),(R (R (R Z5543 u23 23) u87 87) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2557 113),(R Z6993 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3557⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5079 u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1837,(R Z5679 u27 27),Z1837,Z1837⟩,⟨(R Z2781 u102 102),(R Z7255 u92 92),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3848⟩,⟨⟨(R Z984 u87 87),Z5195,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u8 Z2064 8),Z6036,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u106 Z2982 106),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4206 u27 27)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4632 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1306 u93 93),(R (R (R (R Z5419 u23 23) u27 27) u86 86) u87 87),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6905,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3318,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u8 Z366 8),Z4988,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1582,(R (R Z5568 u23 23) u87 87),Z1582,Z1582⟩,⟨Z2647,(R (R Z7036 u64 64) u128 128),Z2647,Z2647⟩,Z3633⟩,⟨⟨Z724,(R (R (R Z5106 u23 23) u78 78) u87 87),Z724,Z724⟩,⟨(R Z1885 u108 108),(R Z5753 u102 102),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2827,(R Z7303 u16 16),Z2827,Z2827⟩,Z3879⟩,⟨⟨Z1001,(R (R Z5232 u23 23) u87 87),Z1001,Z1001⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6304,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3033 107),(R Z7425 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R Z4284 u102 102)⟩⟩,⟨⟨⟨Z187,Z4716,Z187,Z187⟩,⟨Z1341,(R (R Z5451 u27 27) u86 86),Z1341,Z1341⟩,⟨(R u49 Z2505 49),(R Z6930 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3432,(R (R Z7711 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R Z483 u42 42),(R Z5032 u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5593 u27 27),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2671,(R Z7175 u16 16),Z2671,Z2671⟩,Z3683⟩,⟨⟨Z813,(R (R Z5133 u27 27) u78 78),Z813,Z813⟩,⟨Z2000,Z5787,Z2000,Z2000⟩,⟨(R Z2864 u64 64),(R Z7328 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4082⟩,⟨⟨Z1028,(R Z5253 u27 27),Z1028,Z1028⟩,⟨(R u43 Z2223 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3078 u64 64),(R Z7451 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4368 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5309,Z1105,Z1105⟩,⟨(R u45 Z2308 45),(R Z6748 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7568 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u8 Z249 8),Z4936,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1412,(R (R Z5519 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u49 Z2528 49),(R Z6972 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z559,(R Z5063 u78 78),Z559,Z559⟩,⟨(R Z1755 u42 42),Z5645,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2725 113),Z7227,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3794⟩,⟨⟨(R Z930 u86 86),(R Z5174 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z2051,(R Z5837 u102 102),Z2051,Z2051⟩,⟨Z2953,(R (R Z7365 u16 16) u30 30),Z2953,Z2953⟩,(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1245,(R Z5353 u27 27),Z1245,Z1245⟩,⟨(R u45 Z2332 45),(R (R Z6839 u30 30) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),Z7628,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4971 u23 23) u87 87) u102 102),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5548 u23 23) u87 87),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨Z2600,(R Z7003 u30 30),Z2600,Z2600⟩,Z3589⟩,⟨⟨Z618,(R Z5087 u78 78),Z618,Z618⟩,⟨Z1861,(R (R Z5686 u27 27) u102 102),Z1861,Z1861⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z3860⟩,⟨⟨Z989,(R Z5209 u86 86),Z989,Z989⟩,⟨(R u8 Z2069 8),(R Z6064 u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2987,Z7406,Z2987,Z2987⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4642 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1311,(R (R (R Z5424 u23 23) u86 86) u87 87),Z1311,Z1311⟩,⟨Z2435,(R (R Z6916 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3328,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4997 u27 27),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1608,(R (R Z5578 u23 23) u87 87),Z1608,Z1608⟩,⟨Z2651,(R Z7056 u16 16),Z2651,Z2651⟩,Z3652⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1890,(R Z5765 u102 102),Z1890,Z1890⟩,⟨(R Z2836 u87 87),(R Z7308 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3883⟩,⟨⟨Z1005,Z5237,Z1005,Z1005⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R Z6348 u64 64) u128 128),(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,⟨(R u107 Z3042 107),Z7432,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R (R (R Z4316 u23 23) u86 86) u87 87)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4732,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1351,(R (R Z5484 u86 86) u102 102),Z1351,Z1351⟩,⟨(R u113 Z2509 113),Z6935,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3437,(R (R Z7732 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u106 Z500 106),Z5039,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1654,Z5608,Z1654,Z1654⟩,⟨Z2675,(R Z7184 u16 16),Z2675,Z2675⟩,Z3733⟩,⟨⟨(R Z826 u78 78),(R (R Z5149 u78 78) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z2020,(R Z5793 u102 102),Z2020,Z2020⟩,⟨Z2870,(R (R Z7333 u16 16) u92 92),Z2870,Z2870⟩,Z4102⟩,⟨⟨(R Z1037 u92 92),(R Z5257 u27 27),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z2236 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z7459 u30 30),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,(R (R (R Z4374 u23 23) u27 27) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26065 ok26065)
