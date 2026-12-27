import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26364 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1143993478645350416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578930204834) (lf 6863008537417445982238) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 134704470204565) (lf 9371900858127027437632) (lf 134704470204565) (lf 134704470204565)) (lf 3326211)) (node (node (lf 11476770955) (lf 6641539518842936737816) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 918839882200645672) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522881)) (node (node (lf 12013756563) (lf 927825091357114392) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 138550948364346) (lf 106115691405471) (lf 106115691405471)) (node (lf 1135037413930598572) (lf 6494001601647080685604) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 10671579283) (lf 954863182198259740) (lf 10671579283) (lf 10671579283)) (node (lf 12248998395249496195084) (lf 7084387493895012302902) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 17114783975) (lf 837768497676632116))) (node (node (node (lf 1409359877) (lf 7527082309176361648144) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 927828389891997726) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630359) (lf 9371873843126332932172) (lf 1630359) (lf 1630359)) (lf 3408153)) (node (node (lf 95117487743115) (lf 1143997876691861528) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098977826827436180) (lf 1135023662652096552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7449927719) (lf 96766955749396) (lf 7449927719) (lf 7449927719)) (lf 3408207)) (node (node (lf 117108257235091) (lf 86864103194652) (lf 117108257235091) (lf 117108257235091)) (node (lf 21475369008) (lf 123158993305676) (lf 21475369008) (lf 21475369008)) (node (lf 7449976881) (lf 8560081975002093977638) (lf 7449976881) (lf 7449976881)) (lf 711647910458277904)) (node (node (lf 105014032031887) (lf 138546787188764) (lf 105014032031887) (lf 105014032031887)) (node (lf 12322920481182758551622) (lf 1135007169977581622) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523833459) (lf 107215269199936))) (node (node (node (lf 1006706695) (lf 7600896307069098344464) (lf 1006706695) (lf 1006706695)) (node (lf 3288703017) (lf 12214255656) (lf 3288703017) (lf 3288703017)) (node (lf 15101272217) (lf 6125057697579801018376) (lf 15101272217) (lf 15101272217)) (lf 3522847)) (node (node (lf 87420906365063) (lf 6862999526919656341528) (lf 87420906365063) (lf 87420906365063)) (node (lf 12886393012) (lf 7527082324569524437036) (lf 12886393012) (lf 12886393012)) (node (lf 7047028777) (lf 96768163708966) (lf 7047028777) (lf 7047028777)) (lf 3490139)) (node (node (lf 2080563219) (lf 112155286634524) (lf 2080563219) (lf 2080563219)) (node (lf 117111747289221) (lf 8264961099116549947444) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007157) (lf 134152364916786) (lf 2007157) (lf 2007157)) (lf 100066497314844)) (node (node (lf 55528894308389) (lf 864777994169024542) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 7600923351756606799930) (lf 1712209) (lf 1712209)) (lf 1711436586065756268) (lf 684626313029550096))) (node (node (node (lf 40133852274697) (lf 711652306021744664) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 1008905279020367912) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101272273) (lf 96766418878476) (lf 15101272273) (lf 15101272273)) (lf 3359031)) (node (node (lf 10035389090457605734408) (lf 9371765728147973521432) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1126004372998013082) (lf 139650057355316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16846250155) (lf 1556542) (lf 16846250155) (lf 16846250155)) (lf 3441009)) (node (node (lf 10330573011789929414664) (lf 15033171996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135164195684672269221896) (lf 9371810779537410097204) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104664461493) (lf 123151745089571)) (node (node (lf 1035927981061849222) (lf 112160789856286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416017) (lf 9371873833230728282170) (lf 5436416017) (lf 5436416017)) (lf 1148555360443678910) (lf 6641539514444890226704)))) (node (node (node (node (lf 1335429) (lf 102264245534736) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9297978755151535980574) (lf 1417261) (lf 1417261)) (node (lf 1098997070629994644) (lf 1008918473160097864) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178761)) (node (node (lf 13624270987) (lf 7526983234382605828120) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 1144019866924613672) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906709733) (lf 96766553096206) (lf 15906709733) (lf 15906709733)) (lf 3342661)) (node (node (lf 46731190509587) (lf 1143997876692123672) (lf 46731190509587) (lf 46731190509587)) (node (lf 140200686117023) (lf 113262583201856) (lf 140200686117023) (lf 140200686117023)) (node (lf 1135037413527748780) (lf 96768029491236) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3441021)) (node (node (lf 12550627467) (lf 102259413696540) (lf 12550627467) (lf 12550627467)) (node (lf 114912724082829) (lf 7822257256844736544822) (lf 114912724082829) (lf 114912724082829)) (lf 7852597337) (lf 837769597188259894))) (node (node (node (lf 4630683653) (lf 9371756716550672252944) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 7600977379558972555294) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510288981) (lf 9372081009808703979598) (lf 6510288981) (lf 6510288981)) (lf 3522841)) (node (node (lf 112709673787525) (lf 98966247473176) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512780695877238806) (lf 98967589650476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15638257831) (lf 104463537258516) (lf 15638257831) (lf 15638257831)) (lf 3539279)) (node (node (lf 117110136316053) (lf 819741997224149020) (lf 117110136316053) (lf 117110136316053)) (node (lf 565315) (lf 123159127523406) (lf 565315) (lf 565315)) (node (lf 1657385143260479536) (lf 127554758180906) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 819744752043212816)) (node (node (lf 104464276177038) (lf 1008918473160097820) (lf 104464276177038) (lf 104464276177038)) (node (lf 114912858300559) (lf 9298077847537477845046) (lf 114912858300559) (lf 114912858300559)) (lf 16980599027) (lf 927847081589604387))) (node (node (node (lf 4765048839) (lf 9371783738148436525072) (lf 4765048839) (lf 4765048839)) (node (lf 35737416572945) (lf 13825065000) (lf 35737416572945) (lf 35737416572945)) (node (lf 1007643) (lf 6494001586253917896712) (lf 1007643) (lf 1007643)) (lf 3326247)) (node (node (lf 113810124955783) (lf 7600869289869380583448) (lf 113810124955783) (lf 113810124955783)) (node (lf 12886376600) (lf 9371756731943835041836) (lf 12886376600) (lf 12886376600)) (node (lf 1908966) (lf 96768432144426) (lf 1908966) (lf 1908966)) (lf 3440993)) (node (node (lf 10671562903) (lf 11543085084) (lf 10671562903) (lf 10671562903)) (node (lf 1026932878448541828) (lf 837768491569725492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389566565) (lf 127556503011396) (lf 8389566565) (lf 8389566565)) (lf 139648916504604)) (node (node (lf 125906229502117) (lf 1008893184392364062) (lf 125906229502117) (lf 125906229502117)) (node (lf 53331750412361) (lf 927843783054786618) (lf 53331750412361) (lf 53331750412361)) (lf 16980549869) (lf 9297843639466133225488))) (node (node (node (lf 84122371432583) (lf 810731499300290584) (lf 84122371432583) (lf 84122371432583)) (node (lf 92487031319406406334308386) (lf 864791188308672552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1925349) (lf 134149814779916) (lf 1925349) (lf 1925349)) (lf 3522871)) (node (node (lf 97316510998665) (lf 7600896311467144855576) (lf 97316510998665) (lf 97316510998665)) (node (lf 35738356244535) (lf 112162400469046) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315742765) (lf 1933420) (lf 7315742765) (lf 7315742765)) (lf 3539313)) (node (node (lf 10268893321) (lf 837768490630152220) (lf 10268893321) (lf 10268893321)) (node (lf 1663051) (lf 1144013269854912564) (lf 1663051) (lf 1663051)) (lf 1135041812513980596) (lf 139648916504616)) (node (node (lf 26940786663433) (lf 138549069316126) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573265) (lf 9371954898024021098554) (lf 123709085573265) (lf 123709085573265)) (lf 16980385985) (lf 7600770206279531741200)))) (node (node (node (node (lf 1335431) (lf 116557896908816) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 7527109338470707314718) (lf 24741897609229) (lf 24741897609229)) (node (lf 729111) (lf 1008919572671742024) (lf 729111) (lf 729111)) (lf 3440913)) (node (node (lf 15944059559947) (lf 9371657641756916432920) (lf 15944059559947) (lf 15944059559947)) (node (lf 1387172460461588500) (lf 123151745351720) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16443613413) (lf 91269397528596) (lf 16443613413) (lf 16443613413)) (lf 3457353)) (node (node (lf 46732801155093) (lf 7822347312344609701912) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551833759) (lf 139650862661696) (lf 140200551833759) (lf 140200551833759)) (node (lf 140203773485263) (lf 127554355527716) (lf 140203773485263) (lf 140203773485263)) (lf 3359103)) (node (node (lf 156132597514252) (lf 1008908577555300380) (lf 156132597514252) (lf 156132597514252)) (node (lf 114912724033677) (lf 864791188845625398) (lf 114912724033677) (lf 114912724033677)) (lf 1693418338862825560) (lf 1135007172595253302))) (node (node (node (lf 13221568645) (lf 7600878292670588829712) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 9371873817837565493278) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288969) (lf 6493884492663606050824) (lf 6510288969) (lf 6510288969)) (lf 3473693)) (node (node (lf 918813498284261508) (lf 10201137176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388631) (lf 11543314476) (lf 12282388631) (lf 12282388631)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927)) (lf 3473749)) (node (node (lf 954862087250813074) (lf 1008893184392282140) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1630403) (lf 138553498501216) (lf 1630403) (lf 1630403)) (node (lf 7852679219) (lf 104465416306736) (lf 7852679219) (lf 7852679219)) (lf 1144003925214478352)) (node (node (lf 352291) (lf 1135023662652096540) (lf 352291) (lf 352291)) (node (lf 131405532717255) (lf 8265096208204882935862) (lf 131405532717255) (lf 131405532717255)) (lf 17114816699) (lf 1144037461594194016))) (node (node (node (lf 10134610055) (lf 1134986279256653840) (lf 10134610055) (lf 10134610055)) (node (lf 106114751766673) (lf 17046683688) (lf 106114751766673) (lf 106114751766673)) (node (lf 2056347) (lf 8560081958509419560968) (lf 2056347) (lf 2056347)) (lf 3162419)) (node (node (lf 927828394321764486) (lf 9371756720948718764056) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11585104751532957843482) (lf 102266661453876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181262891) (lf 104465416306736) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 12282159251) (lf 12080021532) (lf 12282159251) (lf 12282159251)) (node (lf 5302198343) (lf 9297996781644673400884) (lf 5302198343) (lf 5302198343)) (node (lf 7852564533) (lf 134156257230956) (lf 7852564533) (lf 7852564533)) (lf 1008895937332641822)) (node (node (lf 1026919682161262724) (lf 6641602572536254922782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436465169) (lf 1144016568389795898) (lf 5436465169) (lf 5436465169)) (lf 1720444884832141374) (lf 9663905808))) (node (node (node (lf 83572078723204) (lf 918817891967795224) (lf 83572078723204) (lf 83572078723204)) (node (lf 100617462112403) (lf 1144014369366392872) (lf 100617462112403) (lf 100617462112403)) (node (lf 1925351) (lf 93467883945996) (lf 1925351) (lf 1925351)) (lf 3522875)) (node (node (lf 936845489248256140) (lf 9371783742546483036184) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315497005) (lf 127556503011396) (lf 7315497005) (lf 7315497005)) (lf 3375481)) (node (node (lf 972861642219094152) (lf 954862082686615580) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13758980235) (lf 9298086853637220974644) (lf 13758980235) (lf 13758980235)) (lf 2023543) (lf 12214362166)) (node (node (lf 57727649128485) (lf 7084360459103108497438) (lf 57727649128485) (lf 57727649128485)) (node (lf 1008921229322190992) (lf 7600977398250670227520) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17047486656) (lf 9664004112)))) (node (node (node (node (lf 1335443) (lf 6715425569931664982032) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 864777994706092062) (lf 59926672416805) (lf 59926672416805)) (node (lf 1540295949652901910) (lf 1135030259721961544) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3178773)) (node (node (lf 42333143965709) (lf 837753097467265048) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148056213) (lf 1135019264605519912) (lf 12148056213) (lf 12148056213)) (node (lf 16443547813) (lf 127553281785876) (lf 16443547813) (lf 16443547813)) (lf 3440973)) (node (node (lf 83417800140907063963435012) (lf 9298113859841822457880) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 175926223028272) (lf 16912449608) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407344877774) (lf 8781505953182282924068) (lf 131407344877774) (lf 131407344877774)) (lf 3473791)) (node (node (lf 1288046537603203086) (lf 112155286896668) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 936861435992506508) (lf 9371810780636921724982) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523849851) (lf 1008913531397734458))) (node (node (node (lf 11074183301) (lf 9371765723749927010320) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 9371954882630858309662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973286937) (lf 1114120) (lf 5973286937) (lf 5973286937)) (lf 3408159)) (node (node (lf 1171471) (lf 123155503644696) (lf 1171471) (lf 1171471)) (node (lf 12953510069) (lf 123156845821996) (lf 12953510069) (lf 12953510069)) (node (lf 7047274537) (lf 107763145932836) (lf 7047274537) (lf 7047274537)) (lf 3424599)) (node (node (lf 1677910035) (lf 98959536488476) (lf 1677910035) (lf 1677910035)) (node (lf 97926681079912863791333380) (lf 7084369478396991160372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443662515) (lf 134152230699056) (lf 16443662515) (lf 16443662515)) (lf 819738699561877528)) (node (node (lf 1400995) (lf 10603528222) (lf 1400995) (lf 1400995)) (node (lf 1071971074416656582) (lf 9371954895824997842998) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 68727732084845) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 9298086833846011674640) (lf 13356032135) (lf 13356032135)) (node (lf 105564995944592) (lf 98960878764072) (lf 105564995944592) (lf 105564995944592)) (node (lf 193520556769360) (lf 8707908112678497615880) (lf 193520556769360) (lf 193520556769360)) (lf 3391797)) (node (node (lf 26939175854093) (lf 7600878297068635340824) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001260109995) (lf 113261777895476) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906726059) (lf 130853695766576) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 1253401) (lf 589852) (lf 1253401) (lf 1253401)) (node (lf 15503777927) (lf 7600923348458071916596) (lf 15503777927) (lf 15503777927)) (node (lf 139104664576213) (lf 8707800059272789360708) (lf 139104664576213) (lf 139104664576213)) (lf 4832387112)) (node (node (lf 100066766635142) (lf 100066161770526) (lf 100066766635142) (lf 100066766635142)) (node (lf 53331750395921) (lf 9371864826031473524794) (lf 53331750395921) (lf 53331750395921)) (lf 17114816751) (lf 1008885487810871312))) (node (node (node (lf 2885787659) (lf 1143997876691763224) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 1008908577555300392) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990891) (lf 104463000387596) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 10109040946669330530323) (lf 7822284261949826400280) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 69823216705567) (lf 112162668904506) (lf 69823216705567) (lf 69823216705567)) (node (lf 139104127590605) (lf 129757942218856) (lf 139104127590605) (lf 139104127590605)) (lf 3473785)) (node (node (lf 3959660571) (lf 837769590141796380) (lf 3959660571) (lf 3959660571)) (node (lf 59928551710733) (lf 9371900851529957670964) (lf 59928551710733) (lf 59928551710733)) (lf 974903) (lf 15033720928)) (node (node (lf 10994736873683535806474) (lf 7822230222052832739358) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327135043605) (lf 7822347334334842257472) (lf 64327135043605) (lf 64327135043605)) (lf 3260675) (lf 79169669365776))))) (node (node (node (node (node (lf 1106053) (lf 94567664025616) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 819741998432305182) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 134154915848388) (lf 9371954901322555981888) (lf 134154915848388) (lf 134154915848388)) (lf 3350935)) (node (node (lf 13624254603) (lf 6715326495137909162008) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 927847081589604392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047258149) (lf 134149814779916) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 801725406134829203) (lf 954846689523990552) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 140200686117051) (lf 139650460008506) (lf 140200686117051) (lf 140200686117051)) (node (lf 1067481769849749676) (lf 91270471270436) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375485)) (node (node (lf 10671579275) (lf 1008906378532012060) (lf 10671579275) (lf 10671579275)) (node (lf 12249124497688531386380) (lf 837769591081353270) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 17114783927) (lf 864790095440904244))) (node (node (node (lf 1409392645) (lf 7600869285471334072336) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1008893184392626206) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023575) (lf 9298113888429124780108) (lf 2023575) (lf 2023575)) (lf 3424537)) (node (node (lf 112709673787531) (lf 94568200896536) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 1144030862041055272) (lf 1499191) (lf 1499191)) (node (lf 16040927463) (lf 8560081965106489327636) (lf 16040927463) (lf 16040927463)) (lf 3440975)) (node (node (lf 117110136283283) (lf 774706000279355420) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581247) (lf 138552156323916) (lf 1581247) (lf 1581247)) (node (lf 7449944113) (lf 104464745218086) (lf 7449944113) (lf 7449944113)) (lf 79167521841168)) (node (node (lf 87421510402190) (lf 139646433034268) (lf 87421510402190) (lf 87421510402190)) (node (lf 12322785372643846045710) (lf 1144014369366540342) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 8523833451) (lf 918839882200645667))) (node (node (node (lf 2617319431) (lf 7822257235954015617040) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605713) (lf 12482723880) (lf 35737416605713) (lf 35737416605713)) (node (lf 123159866671256) (lf 6493992579054663139336) (lf 123159866671256) (lf 123159866671256)) (lf 3178789)) (node (node (lf 113809185431687) (lf 7084360455804573614104) (lf 113809185431687) (lf 113809185431687)) (node (lf 105565331554456) (lf 7600869300864496861228) (lf 105565331554456) (lf 105565331554456)) (node (lf 7047028777) (lf 1359910) (lf 7047028777) (lf 7047028777)) (lf 3318163)) (node (node (lf 2080563207) (lf 123151745089564) (lf 2080563207) (lf 2080563207)) (node (lf 125908377182341) (lf 9297978767246163886132) (lf 125908377182341) (lf 125908377182341)) (node (lf 8389566579) (lf 107764890763326) (lf 8389566579) (lf 8389566579)) (lf 107214597963804)) (node (node (lf 88255274414891845003001860) (lf 86866250760222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535523156041) (lf 7822284280641524072506) (lf 44535523156041) (lf 44535523156041)) (lf 208915598835820) (lf 7526956208386795044880))) (node (node (node (lf 40134926016521) (lf 83565568294936) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284424723) (lf 1135006070465789992) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101264080) (lf 1146892) (lf 15101264080) (lf 15101264080)) (lf 3408183)) (node (node (lf 114908697059469) (lf 7084387477402337886232) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126002723126591642) (lf 102266795671606) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772246187) (lf 1605700) (lf 15772246187) (lf 15772246187)) (lf 3457393)) (node (node (lf 1261056275853262856) (lf 16912449564) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 99135754527523827993837576) (lf 918833285130944564) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 139104664330421) (lf 123156241842216)) (node (node (lf 26940786663461) (lf 113260301500446) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 8265096210403906191418) (lf 6510223377) (lf 6510223377)) (lf 17114833121) (lf 6715326490739862650896)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 9371765731446508404766) (lf 26941055131685) (lf 26941055131685)) (node (lf 134154714382484) (lf 1135019264605519944) (lf 134154714382484) (lf 134154714382484)) (lf 3178765)) (node (node (lf 11476885643) (lf 7600770210677578252312) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 112155286896680) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443580645) (lf 1163278) (lf 16443580645) (lf 16443580645)) (lf 3375433)) (node (node (lf 15944596496389) (lf 7600977376260437671960) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015911309471) (lf 116561118134336) (lf 105015911309471) (lf 105015911309471)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 837756402512576650) (lf 918836583665713180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 130305886871749) (lf 8264979114614571089974) (lf 130305886871749) (lf 130305886871749)) (lf 1693418338862825560) (lf 878307492667850806))) (node (node (node (lf 9463472261) (lf 6863008529720864587792) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 9298077834343338311710) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973385289) (lf 9372081013107238862932) (lf 5973385289) (lf 5973385289)) (lf 3375389)) (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503480342) (lf 100067101294636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577847527) (lf 129752305074196) (lf 16577847527) (lf 16577847527)) (lf 3375445)) (node (node (lf 117110136283269) (lf 86866250678300) (lf 117110136283269) (lf 117110136283269)) (node (lf 581699) (lf 139651802185806) (lf 581699) (lf 581699)) (node (lf 1657385143260282928) (lf 129753781469226) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 837759150552727568)) (node (node (lf 855771350710796430) (lf 1135019264605519900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 131405666967751) (lf 9371864823832450269238) (lf 131405666967751) (lf 131405666967751)) (lf 16980598971) (lf 927847081589628992))) (node (node (node (lf 9597689991) (lf 864770298124697616) (lf 9597689991) (lf 9597689991)) (node (lf 4362477609) (lf 14227767336) (lf 4362477609) (lf 4362477609)) (node (lf 190223699492890) (lf 8560036922513145774088) (lf 190223699492890) (lf 190223699492890)) (lf 3162411)) (node (node (lf 711647915559436422) (lf 7822230218754297856024) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1531963) (lf 9371864818334892130348) (lf 1531963) (lf 1531963)) (node (lf 1908964) (lf 1392682) (lf 1908964) (lf 1908964)) (lf 3473761)) (node (node (lf 10268893319) (lf 810742494416699420) (lf 10268893319) (lf 10268893319)) (node (lf 1026937276495052932) (lf 7527109350565335220276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389566549) (lf 127557308317776) (lf 8389566549) (lf 8389566549)) (lf 139651063988252)) (node (node (lf 810742502000967812) (lf 1134993975837786142) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436465225) (lf 954865381221662778) (lf 5436465225) (lf 5436465225)) (lf 139105000128748) (lf 9371630615761105649680))) (node (node (node (lf 84122371432581) (lf 819738698689249304) (lf 84122371432581) (lf 84122371432581)) (node (lf 92487031301390908245950482) (lf 100060390408232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (lf 3359035)) (node (node (lf 114908697043081) (lf 7822257240352062128152) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738356244511) (lf 113261912113206) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315693613) (lf 1949806) (lf 7315693613) (lf 7315693613)) (lf 3178869)) (node (node (lf 10268876937) (lf 98960878764060) (lf 10268876937) (lf 10268876937)) (node (lf 5302231115) (lf 7600977391653600460852) (lf 5302231115) (lf 5302231115)) (lf 1135041812513849524) (lf 12080930868)) (node (node (lf 57727649128487) (lf 139648580960286) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085556881) (lf 9372080998813587701818) (lf 123709085556881) (lf 123709085556881)) (lf 17047716064) (lf 8264852992934283558928)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 7600896314765679738910) (lf 59926403964965) (lf 59926403964965)) (node (lf 974919) (lf 1135020364117164104) (lf 974919) (lf 974919)) (lf 3457297)) (node (node (lf 42333143932939) (lf 10200875032) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170917) (lf 138546787188776) (lf 12148170917) (lf 12148170917)) (node (lf 15906676933) (lf 96766955749396) (lf 15906676933) (lf 15906676933)) (lf 3490121)) (node (node (lf 29139004465157) (lf 9298086838244058185752) (lf 29139004465157) (lf 29139004465157)) (node (lf 864796144299327646) (lf 13690830920) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140203773452495) (lf 129753378816036) (lf 140203773452495) (lf 140203773452495)) (lf 3383707)) (node (node (lf 1279038238836817932) (lf 1135009369000722460) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306155323533) (lf 7527136373262611120182) (lf 130306155323533) (lf 130306155323533)) (lf 206716105719896) (lf 1144014371850010678))) (node (node (node (lf 10000375941) (lf 7822239221555506102288) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 8265096195010743402526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794713) (lf 8559919828922833928200) (lf 794713) (lf 794713)) (lf 3490077)) (node (node (lf 918828891648401546) (lf 112160387203096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12282290327) (lf 112161729380396) (lf 12282290327) (lf 12282290327)) (node (lf 15503777959) (lf 96768029491236) (lf 15503777959) (lf 15503777959)) (lf 3490133)) (node (node (lf 954862087049461892) (lf 1134993975837704220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1663171) (lf 139653010145376) (lf 1663171) (lf 1663171)) (node (lf 8255332403) (lf 127555160834096) (lf 8255332403) (lf 8255332403)) (lf 1144021517400522768)) (node (node (lf 417827) (lf 1135030259721961500) (lf 417827) (lf 417827)) (node (lf 113813078204559) (lf 9298113876334496874550) (lf 113813078204559) (lf 113813078204559)) (lf 16846315707) (lf 684626310076760080))) (node (node (node (lf 11208351879) (lf 1143993478645612560) (lf 11208351879) (lf 11208351879)) (node (lf 105564995944592) (lf 819754091852234792) (lf 105564995944592) (lf 105564995944592)) (node (lf 16778870938) (lf 104462731952136) (lf 16778870938) (lf 16778870938)) (lf 3195187)) (node (node (lf 927828394254614662) (lf 6863008534118911098904) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11585104749883086422042) (lf 105565196386356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16040960235) (lf 114361021104176) (lf 16040960235) (lf 16040960235)) (lf 3162467)) (node (node (lf 10671546503) (lf 12214255644) (lf 10671546503) (lf 10671546503)) (node (lf 6912811079) (lf 9371783757939645825076) (lf 6912811079) (lf 6912811079)) (node (lf 7852433461) (lf 8560226103384309628990) (lf 7852433461) (lf 7852433461)) (lf 1008913529518686238)) (node (node (lf 8412526040113556504708) (lf 6862963501421172195358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750395977) (lf 7600977394952135344186) (lf 53331750395977) (lf 53331750395977)) (lf 1720444884832075838) (lf 810727101253779472))) (node (node (node (lf 83572548509830) (lf 927825091356753944) (lf 83572548509830) (lf 83572548509830)) (node (lf 133602945179827) (lf 864793387331960872) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990887) (lf 96766418878476) (lf 1990887) (lf 1990887)) (lf 3244351)) (node (node (lf 936845489248256136) (lf 864774696171208728) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 69823350956063) (lf 139650191573046) (lf 69823350956063) (lf 69823350956063)) (node (lf 68726792233005) (lf 127557308317776) (lf 68726792233005) (lf 68726792233005)) (lf 3408249)) (node (node (lf 1269787) (lf 1008905279020367900) (lf 1269787) (lf 1269787)) (node (lf 13893197963) (lf 9371873829932193398836) (lf 13893197963) (lf 13893197963)) (lf 974963) (lf 12483584058)) (node (node (lf 57727112224777) (lf 810734799177547806) (lf 57727112224777) (lf 57727112224777)) (node (lf 123159329751184) (lf 7822338327135587500096) (lf 123159329751184) (lf 123159329751184)) (lf 16913268928) (lf 810727101253877776)))) (node (node (node (node (lf 1597587) (lf 6862999522521609830416) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 7527136360068471586846) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777863) (lf 1144052852273938504) (lf 1777863) (lf 1777863)) (lf 3277077)) (node (node (lf 42334217707533) (lf 83567715876888) (lf 42334217707533) (lf 42334217707533)) (node (lf 16443154597) (lf 1144026463994478632) (lf 16443154597) (lf 16443154597)) (node (lf 15369543845) (lf 134150351650836) (lf 15369543845) (lf 15369543845)) (lf 3457357)) (node (node (lf 83418980840614172431630340) (lf 9298167903037351002136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 21475369022) (lf 17046683720) (lf 21475369022) (lf 21475369022)) (node (lf 139654017663182) (lf 8707908128071660404772) (lf 139654017663182) (lf 139654017663182)) (lf 3506559)) (node (node (lf 1288063580369010710) (lf 113254932742172) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1062963875027697804) (lf 918834384642572342) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389615731) (lf 1135009369000722467))) (node (node (node (lf 13221666949) (lf 7084387473004291375120) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 9372080983420424912926) (lf 1450033) (lf 1450033)) (node (lf 729113) (lf 104462731952136) (lf 729113) (lf 729113)) (lf 3440927)) (node (node (lf 43432789811215) (lf 138548666662936) (lf 43432789811215) (lf 43432789811215)) (node (lf 12282405017) (lf 138550008840236) (lf 12282405017) (lf 12282405017)) (node (lf 860261) (lf 114360215797796) (lf 860261) (lf 860261)) (lf 3490135)) (node (node (lf 2080579607) (lf 100059182333980) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115941660810297348) (lf 819754093060210740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577880243) (lf 8781505959779352690736) (lf 16577880243) (lf 16577880243)) (lf 10939072540)) (node (node (lf 1466531) (lf 810734797835272222) (lf 1466531) (lf 1466531)) (node (lf 936862535504150670) (lf 9372080996614564446262) (lf 936862535504150670) (lf 936862535504150670)) (lf 1711436586065756268) (lf 6641512492847125954576))) (node (node (node (lf 7305658333200028598407) (lf 9298113855443775946768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12886352016) (lf 918833285130780712) (lf 12886352016) (lf 12886352016)) (node (lf 23623114840) (lf 78074720927756) (lf 23623114840) (lf 23623114840)) (lf 3424565)) (node (node (lf 26939175854089) (lf 7822239225953552613400) (lf 26939175854089) (lf 26939175854089)) (node (lf 855786745484361882) (lf 116560312827956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16846282987) (lf 1458226) (lf 16846282987) (lf 16846282987)) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 13690830876) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1035941177349128326) (lf 7822284277342989189172) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104664576181) (lf 13086818344)) (node (node (lf 126456052375714) (lf 102265185058846) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436448785) (lf 7822347331036307374138) (lf 5436448785) (lf 5436448785)) (lf 17114816703) (lf 1143993478645252112))) (node (node (node (lf 5033517067) (lf 711652306692849688) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 1135009369000722472) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925283) (lf 107761535320076) (lf 1925283) (lf 1925283)) (lf 3440961)) (node (node (lf 10403094675) (lf 8265006119719660945432) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672799) (lf 113262180548666) (lf 69823216672799) (lf 69823216672799)) (node (lf 139104127590573) (lf 130857453863016) (lf 139104127590573) (lf 139104127590573)) (lf 3506553)) (node (node (lf 2080595987) (lf 100060390408220) (lf 2080595987) (lf 2080595987)) (node (lf 44535388872717) (lf 9298167918430513791028) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 15033172035)) (node (node (lf 102815948431499) (lf 8264952079822667284510) (lf 102815948431499) (lf 102815948431499)) (node (lf 1531287650886656068) (lf 9371873836529263165504) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3285391) (lf 918813493921382416))))) (node (node (node (node (node (lf 1138821) (lf 98965710602256) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 7527091324072197799966) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118761551593620) (lf 9372081002112122585152) (lf 118761551593620) (lf 118761551593620)) (lf 3514795)) (node (node (lf 10403045515) (lf 6862900447727854010392) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 954868679756480552) (lf 1482805) (lf 1482805)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 1220629) (lf 1008889885857742872) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 12885491776) (lf 106115691372703) (lf 106115691372703)) (node (lf 1135037413930401964) (lf 8560036937906308562980) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391869)) (node (node (lf 12550660251) (lf 1135007169977434140) (lf 12550660251) (lf 12550660251)) (node (lf 114912724082885) (lf 7527109351664846848054) (lf 114912724082885) (lf 114912724082885)) (lf 16577781943) (lf 878307492533633076))) (node (node (node (lf 4630618117) (lf 8264952072126085890064) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 1134993975838048286) (lf 130303739125925) (lf 130303739125925)) (node (lf 135254427353238) (lf 9372081008709192351820) (lf 135254427353238) (lf 135254427353238)) (lf 3473689)) (node (node (lf 112711552835723) (lf 6862963498122637312024) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638307680295) (lf 1135030259721961512) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577798375) (lf 8707655917696434176020) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 99516071190661) (lf 10603446300) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575601) (lf 139651667968076) (lf 12953575601) (lf 12953575601)) (node (lf 7315726385) (lf 127554489745446) (lf 7315726385) (lf 7315726385)) (lf 79169333821456)) (node (node (lf 104464276209814) (lf 927853678659469340) (lf 104464276209814) (lf 104464276209814)) (node (lf 12322920481182758551566) (lf 7600977392753112088630) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8523833403) (lf 918839882200670272))) (node (node (node (lf 4764803079) (lf 8264979093723850162192) (lf 4764803079) (lf 4764803079)) (node (lf 4362477613) (lf 12885426216) (lf 4362477613) (lf 4362477613)) (node (lf 1007691) (lf 90169080578056) (lf 1007691) (lf 1007691)) (lf 3260709)) (node (node (lf 113810124972175) (lf 810731500642664472) (lf 113810124972175) (lf 113810124972175)) (node (lf 12215287960) (lf 8264952087519248678956) (lf 12215287960) (lf 12215287960)) (node (lf 15638249700) (lf 114360350015526) (lf 15638249700) (lf 15638249700)) (lf 3375457)) (node (node (lf 3691241495) (lf 138546786926620) (lf 3691241495) (lf 3691241495)) (node (lf 1026937276964839618) (lf 9371765743541136310324) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852679253) (lf 129755123646526) (lf 7852679253) (lf 7852679253)) (lf 123156241842204)) (node (node (lf 88255274414894044026257412) (lf 918821190502776862) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 53331750412365) (lf 8265006138411358617658) (lf 53331750412365) (lf 53331750412365)) (lf 16980599029) (lf 7600743184681767469072))) (node (node (node (lf 40134926082057) (lf 774702701744455704) (lf 40134926082057) (lf 40134926082057)) (node (lf 63225878470707) (lf 1144013269854748712) (lf 63225878470707) (lf 63225878470707)) (node (lf 106994141370981130044981282) (lf 114358605185036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 114908697059465) (lf 837753098406936600) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227823600260169882) (lf 105565330604086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941613) (lf 1704016) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 1261056275853246472) (lf 17046683676) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 99135754527527676485877768) (lf 954862082686779444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 134705544077493) (lf 123151745310760)) (node (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573325) (lf 9298113878533520130106) (lf 123709085573325) (lf 123709085573325)) (lf 17114833089) (lf 6862900443329807499280)))) (node (node (node (node (lf 1138823) (lf 9664266256) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 7084387480700872769566) (lf 26941055131661) (lf 26941055131661)) (node (lf 729159) (lf 1144026463994478664) (lf 729159) (lf 729159)) (lf 3293453)) (node (node (lf 13624500363) (lf 8264852997332330070040) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 113254932742184) (lf 64324987297813) (lf 64324987297813)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477)) (lf 3408201)) (node (node (lf 29139004497941) (lf 9298077831044803428376) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551866551) (lf 123158187999296) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449927759) (lf 97867541135396) (lf 7449927759) (lf 7449927759)) (lf 3506557)) (node (node (lf 1279038238836817932) (lf 927843783054671900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130305886871693) (lf 9297996782744185028662) (lf 130305886871693) (lf 130305886871693)) (lf 206716105818216) (lf 1008906383028650038))) (node (node (node (lf 10000343173) (lf 819734301850910736) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 8265069173412979130398) (lf 130303739076749) (lf 130303739076749)) (node (lf 729173) (lf 76974940848136) (lf 729173) (lf 729173)) (lf 3391773)) (node (node (lf 112711552835717) (lf 102264782405656) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292339) (lf 102266124582956) (lf 12819292339) (lf 12819292339)) (node (lf 16040911047) (lf 134150351650836) (lf 16040911047) (lf 16040911047)) (lf 3391829)) (node (node (lf 810731505810817156) (lf 918821190502694940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 614467) (lf 138552693194836) (lf 614467) (lf 614467)) (node (lf 1657385142991847472) (lf 130853293113386) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 864780748316999696)) (node (node (lf 303139) (lf 1144026463994478620) (lf 303139) (lf 303139)) (node (lf 114912858267791) (lf 7822347328837284118582) (lf 114912858267791) (lf 114912858267791)) (lf 17114816755) (lf 1135023662652096547))) (node (node (node (lf 11208302727) (lf 7527136352371890192400) (lf 11208302727) (lf 11208302727)) (node (lf 3288670225) (lf 15033172008) (lf 3288670225) (lf 3288670225)) (node (lf 2056395) (lf 9002758780282980319240) (lf 2056395) (lf 2056395)) (lf 3326251)) (node (node (lf 927820697673220230) (lf 8264952076524132401176) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638576115755) (lf 9371954890327439704108) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315742763) (lf 129753781469226) (lf 7315742763) (lf 7315742763)) (lf 3490145)) (node (node (lf 12282175639) (lf 94562832187420) (lf 12282175639) (lf 12282175639)) (node (lf 8412670172895966150788) (lf 7600896326860307644468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389566517) (lf 129757942218856) (lf 8389566517) (lf 8389566517)) (lf 954849988058570782)) (node (node (lf 1026919682631049378) (lf 1144001175226744862) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535523123217) (lf 1008908577555415098) (lf 44535523123217) (lf 44535523123217)) (lf 2089087) (lf 79167521783824))) (node (node (node (lf 684626317392527492) (lf 837753097467166744) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 92487031319405306755432466) (lf 1008906378532012072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1876163) (lf 6494001588452941152268) (lf 1876163) (lf 1876163)) (lf 3391803)) (node (node (lf 792713258540826760) (lf 8264979098121896673304) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 69823350956091) (lf 116560447045686) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389501005) (lf 1998964) (lf 8389501005) (lf 8389501005)) (lf 3277173)) (node (node (lf 14563877013) (lf 918833285130780700) (lf 14563877013) (lf 14563877013)) (node (lf 13893214411) (lf 9298077846437966217268) (lf 13893214411) (lf 13893214411)) (lf 1103514964915290292) (lf 12214255651)) (node (node (lf 57727112241161) (lf 6715425577628246376478) (lf 57727112241161) (lf 57727112241161)) (node (lf 123159329751244) (lf 918839882200711232) (lf 123159329751244) (lf 123159329751244)) (lf 17047716032) (lf 9297870661063897497616)))) (node (node (node (node (lf 1204363) (lf 138548129792016) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 8264979101420431556638) (lf 59926403964941) (lf 59926403964941)) (node (lf 581655) (lf 1144027563506122824) (lf 581655) (lf 581655)) (lf 3522833)) (node (node (lf 15944059559941) (lf 810731499300388888) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148170901) (lf 139646433034280) (lf 12148170901) (lf 12148170901)) (node (lf 15906676901) (lf 1212436) (lf 15906676901) (lf 15906676901)) (lf 3375437)) (node (node (lf 46731190509573) (lf 9371873814539030609944) (lf 46731190509573) (lf 46731190509573)) (node (lf 1144019871287689398) (lf 14227767368) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1144045712696983758) (lf 130852890460196) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3408255)) (node (node (lf 156132597465100) (lf 1144016568389681180) (lf 156132597465100) (lf 156132597465100)) (node (lf 130305886822541) (lf 7600923349557583544374) (lf 130305886822541) (lf 130305886822541)) (lf 206715971502168) (lf 927843788759089210))) (node (node (node (lf 11074117765) (lf 8264961079325340647440) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907596) (lf 9298113863140357341214) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510288921) (lf 78074452492296) (lf 6510288921) (lf 6510288921)) (lf 3522845)) (node (node (lf 918828891447050372) (lf 113259898847256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577388711) (lf 113261241024556) (lf 16577388711) (lf 16577388711)) (node (lf 9076870068535266164902) (lf 1343524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539285)) (node (node (lf 954862087250813060) (lf 1144001175226662940) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1613893) (lf 139654889193596) (lf 1613893) (lf 1613893)) (node (lf 16577896691) (lf 129754184122416) (lf 16577896691) (lf 16577896691)) (lf 10939990040)) (node (node (lf 1351843) (lf 1144037459110920220) (lf 1351843) (lf 1351843)) (node (lf 131405532717199) (lf 9371900852629469298742) (lf 131405532717199) (lf 131405532717199)) (lf 16846250171) (lf 5829855753602429288464))) (node (node (node (lf 13355835527) (lf 8265060158517142978576) (lf 13355835527) (lf 13355835527)) (node (lf 12886352044) (lf 837768490630152232) (lf 12886352044) (lf 12886352044)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 1187857) (lf 819738699897421848) (lf 1187857) (lf 1187857)) (node (lf 94905178124557991190806554) (lf 12080185396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16846266603) (lf 127555160834096) (lf 16846266603) (lf 16846266603)) (lf 3260771)) (node (node (lf 12282224791) (lf 12482723868) (lf 12282224791) (lf 12282224791)) (node (lf 15503843527) (lf 864790089333997620) (lf 15503843527) (lf 15503843527)) (node (lf 68727329169461) (lf 8707800055974254477374) (lf 68727329169461) (lf 68727329169461)) (lf 102265520603176)) (node (node (lf 10847144904496058220550) (lf 9371720695450234617886) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436448841) (lf 8265060181606887161914) (lf 5436448841) (lf 5436448841)) (lf 1720444884563640382) (lf 819734300642738192))) (node (node (node (lf 83572548509828) (lf 1008889885857382424) (lf 83572548509828) (lf 83572548509828)) (node (lf 102816485367955) (lf 102259413696552) (lf 102816485367955) (lf 102816485367955)) (node (lf 1892547) (lf 8560081960708442816524) (lf 1892547) (lf 1892547)) (lf 3350935)) (node (node (lf 936845489248239752) (lf 7527136356769936703512) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638576148511) (lf 105565599039546) (lf 34638576148511) (lf 34638576148511)) (node (lf 139104127639757) (lf 130855843250256) (lf 139104127639757) (lf 139104127639757)) (lf 3424633)) (node (node (lf 2080612379) (lf 1135006070465789980) (lf 2080612379) (lf 2080612379)) (node (lf 8634004080183119200394) (lf 8265096207105371308084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1040503) (lf 12886237248)) (node (node (lf 57727649128457) (lf 7527082316872943042590) (lf 57727649128457) (lf 57727649128457)) (node (lf 123159329734800) (lf 8265060184905422045248) (lf 123159329734800) (lf 123159329734800)) (lf 3162371) (lf 819734300642836496)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084360451406527102992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7600923336363444011038) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023641) (lf 8265069198701746569292) (lf 2023641) (lf 2023641)) (lf 3293461)) (node (node (lf 42334217805837) (lf 1008889885857480728) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443154581) (lf 1135020364117164072) (lf 16443154581) (lf 16443154581)) (node (lf 7449944167) (lf 90169885884436) (lf 7449944167) (lf 7449944167)) (lf 3490125)) (node (node (lf 83418980840616371454885892) (lf 9371954879332323426328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175926223028272) (lf 113263388508236) (lf 175926223028272) (lf 175926223028272)) (node (lf 139654017630414) (lf 93469628776486) (lf 139654017630414) (lf 139654017630414)) (lf 3539327)) (node (node (lf 1288063580369010702) (lf 116553870278684) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1062962225558880396) (lf 927841584031531062) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8389615723) (lf 1135009371618508858))) (node (node (node (lf 13221798021) (lf 837748700360425488) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 11543085096) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 114358336749576) (lf 15101272277) (lf 15101272277)) (lf 3473695)) (node (node (lf 87420906365067) (lf 139648178307096) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953510041) (lf 139649520484396) (lf 12953510041) (lf 12953510041)) (node (lf 860233) (lf 127554355527716) (lf 860233) (lf 860233)) (lf 3359067)) (node (node (lf 1677910023) (lf 102258474024988) (lf 1677910023) (lf 1677910023)) (node (lf 97926681115943859833552900) (lf 7600878312461798129716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846315699) (lf 8707908134668730171440) (lf 16846315699) (lf 16846315699)) (lf 13086556188)) (node (node (lf 1351717) (lf 819741997224230942) (lf 1351717) (lf 1351717)) (node (lf 1071971074416656526) (lf 864793387868880954) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 208915598884980) (lf 6715299469142098378768))) (node (node (node (lf 1122313) (lf 9371954874934276915216) (lf 1122313) (lf 1122313)) (node (lf 105564995944592) (lf 927840484519739432) (lf 105564995944592) (lf 105564995944592)) (node (lf 23623114832) (lf 81373255860236) (lf 23623114832) (lf 23623114832)) (lf 3506485)) (node (node (lf 26939175837705) (lf 8264961083723387158552) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126004372998078634) (lf 123157382692916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040943819) (lf 104465550524466) (lf 16040943819) (lf 16040943819)) (lf 3375473)) (node (node (lf 10330573011789929414664) (lf 13825064988) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729259970569) (lf 8265006135112823734324) (lf 57729259970569) (lf 57729259970569)) (lf 134706483601589) (lf 112161125400616)) (node (node (lf 126455045701766) (lf 105563719991326) (lf 126455045701766) (lf 126455045701766)) (node (lf 6510223433) (lf 8265069188806141919290) (lf 6510223433) (lf 6510223433)) (lf 17114783935) (lf 711647908646338576))) (node (node (node (lf 9597722763) (lf 6346391613663047041048) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 1144016568389681192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (lf 3473729)) (node (node (lf 12013707411) (lf 9371810764144247308312) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070832541726) (lf 116560715481146) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 139104127393965) (lf 134155988795496) (lf 139104127393965) (lf 139104127393965)) (lf 3539321)) (node (node (lf 2080595979) (lf 918834384642424860) (lf 2080595979) (lf 2080595979)) (node (lf 59928551661581) (lf 9371954894725486215220) (lf 59928551661581) (lf 59928551661581)) (lf 17114783987) (lf 16912449571)) (node (node (lf 129205167038635) (lf 9297969747952281223198) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522401300) (lf 8265096213702441074752) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293443) (lf 1008885487810969616))))) (node (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 8264961087021922041886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 134154915848340) (lf 927853678659469384) (lf 134154915848340) (lf 134154915848340)) (lf 3547567)) (node (node (lf 11476787339) (lf 711652308840333336) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 1008911876090232872) (lf 29140480991253) (lf 29140480991253)) (node (lf 7315693605) (lf 9003074034455920082956) (lf 7315693605) (lf 7315693605)) (lf 3260741)) (node (node (lf 15944596496403) (lf 1134990677303164952) (lf 15944596496403) (lf 15944596496403)) (node (lf 140200686117047) (lf 112163071557696) (lf 140200686117047) (lf 140200686117047)) (node (lf 9298226494919463764140) (lf 93469494558756) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479)) (node (node (lf 12550627475) (lf 1144014369366392860) (lf 12550627475) (lf 12550627475)) (node (lf 130306155323595) (lf 7600896327959819272246) (lf 130306155323595) (lf 130306155323595)) (lf 1144050111280365750) (lf 1008905283517022260))) (node (node (node (lf 2483200005) (lf 9297969740255699828752) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125901) (lf 1144001175227007006) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 9298113889528636407886) (lf 1777753) (lf 1777753)) (lf 3490073)) (node (node (lf 95117487743109) (lf 9371720692151699734552) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512784544503578646) (lf 1144052852273938472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15638257863) (lf 97866467393556) (lf 15638257863) (lf 15638257863)) (lf 3490127)) (node (node (lf 117108257235077) (lf 810734797835190300) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581233) (lf 116562057658446) (lf 1581233) (lf 1581233)) (node (lf 1657385143260479568) (lf 96768432144426) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 810737552788455440)) (node (node (lf 104464276209806) (lf 954875276826345500) (lf 104464276209806) (lf 104464276209806)) (node (lf 12322920481182758518798) (lf 7822338321638029361206) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 17114833147) (lf 918841539252813888))) (node (node (node (lf 4764852231) (lf 9297996761853464100880) (lf 4764852231) (lf 4764852231)) (node (lf 3288702993) (lf 589864) (lf 3288702993) (lf 3288702993)) (node (lf 614427) (lf 8560027915313891016712) (lf 614427) (lf 614427)) (lf 3211559)) (node (node (lf 113810124955787) (lf 7527082313574408159256) (lf 113810124955787) (lf 113810124955787)) (node (lf 12886392984) (lf 9297969755648862617644) (lf 12886392984) (lf 12886392984)) (node (lf 15638249700) (lf 127554489745446) (lf 15638249700) (lf 15638249700)) (lf 3408225)) (node (node (lf 10268893331) (lf 139646432772124) (lf 10268893331) (lf 10268893331)) (node (lf 954875284410613892) (lf 7084387492795500675124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7852679221) (lf 134153170223166) (lf 7852679221) (lf 7852679221)) (lf 123158389325852)) (node (node (lf 99517413499013) (lf 954849988058611742) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465229) (lf 918836583665827898) (lf 5436465229) (lf 5436465229)) (lf 16980599021) (lf 7822104113566684741648))) (node (node (node (lf 79791760605864921497911300) (lf 10200776728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92484965266054652776169490) (lf 837769590141796392) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581)) (lf 3506487)) (node (node (lf 114910844559503) (lf 7527109335172172431384) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564735) (lf 12214403126) (lf 1564735) (lf 1564735)) (node (lf 8389501035) (lf 1900648) (lf 8389501035) (lf 8389501035)) (lf 3506545)) (node (node (lf 10268893333) (lf 819754091852234780) (lf 10268893333) (lf 10268893333)) (node (lf 99135754527527676485861384) (lf 1135006070465953844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1135041812513980628) (lf 123158389325864)) (node (node (lf 57727112241189) (lf 123155906297886) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858316945) (lf 9298167921729048674362) (lf 114912858316945) (lf 114912858316945)) (lf 17114603713) (lf 711647910793822224)))) (node (node (node (node (lf 1204359) (lf 112159850332176) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 837756396941819934) (lf 59926672416811) (lf 59926672416811)) (node (lf 974937) (lf 954876376337989704) (lf 974937) (lf 974937)) (lf 3408145)) (node (node (lf 1155085) (lf 9297870665461944008728) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703188) (lf 116553870278696) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445)) (lf 3424585)) (node (node (lf 46731190542357) (lf 9371864807339775852568) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551866527) (lf 138551351017536) (lf 140200551866527) (lf 140200551866527)) (node (lf 8523735119) (lf 104464611000356) (lf 8523735119) (lf 8523735119)) (lf 3539325)) (node (node (lf 156132597514260) (lf 954865381221548060) (lf 156132597514260) (lf 156132597514260)) (node (lf 130306155323589) (lf 9371783759039157452854) (lf 130306155323589) (lf 130306155323589)) (lf 206716105818200) (lf 1008913531129298998))) (node (node (node (lf 11074084997) (lf 7527091316375616405520) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 9298086841542593069086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973385241) (lf 6124949611188743929864) (lf 5973385241) (lf 5973385241)) (lf 3440925)) (node (node (lf 774698310208405636) (lf 105563317338136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388647) (lf 105564659515436) (lf 12282388647) (lf 12282388647)) (node (lf 16040911015) (lf 9003074038853966594068) (lf 16040911015) (lf 16040911015)) (lf 3424597)) (node (node (lf 954846693886673028) (lf 927828389891653660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1614019) (lf 139652204838996) (lf 1614019) (lf 1614019)) (node (lf 1657384043480219696) (lf 8781505956480817807402) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 878307490117713936)) (node (node (lf 319523) (lf 1008919572671741980) (lf 319523) (lf 319523)) (node (lf 131405666967695) (lf 9298086854736732602422) (lf 131405666967695) (lf 131405666967695)) (lf 17114816747) (lf 1135023662652096579))) (node (node (node (lf 13355786375) (lf 7600923328666862616592) (lf 13355786375) (lf 13355786375)) (node (lf 4362477585) (lf 16912449576) (lf 4362477585) (lf 4362477585)) (node (lf 1663131) (lf 96766150443016) (lf 1663131) (lf 1663131)) (lf 3457325)) (node (node (lf 927828394321764490) (lf 9297969744653746339864) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11585104751532957909018) (lf 100067638165556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8255299691) (lf 1441840) (lf 8255299691) (lf 8255299691)) (lf 3514795)) (node (node (lf 10671546515) (lf 1144008871808172060) (lf 10671546515) (lf 10671546515)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 7852564565) (lf 134155988795496) (lf 7852564565) (lf 7852564565)) (lf 954849988058832926)) (node (node (lf 1026915284114751620) (lf 94568603549726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510223439) (lf 1135009369000837178) (lf 6510223439) (lf 6510223439)) (lf 1720444884832141422) (lf 774698303697944592))) (node (node (node (lf 79174032212100) (lf 83567715778584) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619602099) (lf 1135007169977434152) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876131) (lf 8560036924712169029644) (lf 1876131) (lf 1876131)) (lf 3506491)) (node (node (lf 936828446616682632) (lf 9297996766251510611992) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738356211743) (lf 123157516910646) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389500973) (lf 114362363281476) (lf 8389500973) (lf 8389500973)) (lf 3252619)) (node (node (lf 14563877001) (lf 927840484519739420) (lf 14563877001) (lf 14563877001)) (node (lf 15772262603) (lf 9371864822732938641460) (lf 15772262603) (lf 15772262603)) (lf 1135041811574325428) (lf 12215148598)) (node (node (lf 26940786647049) (lf 6862999530218191224862) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912791199888) (lf 927847081589669952) (lf 114912791199888) (lf 114912791199888)) (lf 139654889996480) (lf 9371657637358869921808)))) (node (node (node (node (lf 1597579) (lf 139647641436176) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9297996769550045495326) (lf 26941055082509) (lf 26941055082509)) (node (lf 974871) (lf 1135023662652096584) (lf 974871) (lf 974871)) (lf 3391763)) (node (node (lf 24740957921293) (lf 819738698689347608) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154611) (lf 954875276826345512) (lf 16443154611) (lf 16443154611)) (node (lf 16443547845) (lf 104463537258516) (lf 16443547845) (lf 16443547845)) (lf 3391821)) (node (node (lf 46732801187861) (lf 8265096191712208519192) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 15033172040) (lf 1581121) (lf 1581121)) (node (lf 139654017663206) (lf 134151425392676) (lf 139654017663206) (lf 139654017663206)) (lf 3441023)) (node (node (lf 1302559) (lf 918839882200645660) (lf 1302559) (lf 1302559)) (node (lf 1062963875027697860) (lf 7822284278442500816950) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2056315) (lf 1008908582051905594))) (node (node (node (lf 13221601413) (lf 9297978747454954586128) (lf 13221601413) (lf 13221601413)) (node (lf 1062944631225090188) (lf 9298167906335885885470) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729161) (lf 96766150443016) (lf 729161) (lf 729161)) (lf 3359007)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653868811560468630) (lf 116559775957036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 860263) (lf 104464611000356) (lf 860263) (lf 860263)) (lf 3359063)) (node (node (lf 1237015) (lf 327708) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 6863008549512073887796) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846332147) (lf 130853695766576) (lf 16846332147) (lf 16846332147)) (lf 819738698689306648)) (node (node (lf 1368227) (lf 1144052852273938460) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 9298167919530025418806) (lf 131405532684431) (lf 131405532684431)) (lf 2072701) (lf 684626310882066448))) (node (node (node (lf 11208417415) (lf 9298077826646756917264) (lf 11208417415) (lf 11208417415)) (node (lf 11879678096) (lf 864790088797028392) (lf 11879678096) (lf 11879678096)) (node (lf 193520556769360) (lf 127552476479496) (lf 193520556769360) (lf 193520556769360)) (lf 3309875)) (node (node (lf 9346855575561) (lf 7527091320773662916632) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816351084699) (lf 112162266251316) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906726091) (lf 129754184122416) (lf 15906726091) (lf 15906726091)) (lf 3309923)) (node (node (lf 12282159239) (lf 12885426204) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 7527136372163099492404) (lf 13893165191) (lf 13893165191)) (node (lf 112434676543674628493180980) (lf 8781587032269226901566) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 4832165923)) (node (node (lf 127005875298439) (lf 98966650126366) (lf 127005875298439) (lf 127005875298439)) (node (lf 6510223437) (lf 9298077849736501100602) (lf 6510223437) (lf 6510223437)) (lf 17114816759) (lf 837748699420655632))) (node (node (node (lf 1006739467) (lf 1134990677302804504) (lf 1006739467) (lf 1006739467)) (node (lf 133603213615283) (lf 918836583665713192) (lf 133603213615283) (lf 133603213615283)) (node (lf 1892515) (lf 8707655913298387664908) (lf 1892515) (lf 1892515)) (lf 3375425)) (node (node (lf 3422724115) (lf 7600923333064909127704) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705591) (lf 12482838586) (lf 69823216705591) (lf 69823216705591)) (node (lf 139104127639725) (lf 134154378182736) (lf 139104127639725) (lf 139104127639725)) (lf 3449251)) (node (node (lf 1946378251) (lf 1144013269854748700) (lf 1946378251) (lf 1946378251)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (lf 974951) (lf 15033172003)) (node (node (lf 1400875) (lf 7600869293167915466782) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 9371864829330008408128) (lf 1744981) (lf 1744981)) (lf 3227907) (lf 837748699420753936)))) (node (node (node (node (lf 872488965) (lf 810727102596153360) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 918821190503039006) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1777815) (lf 9298086866831360507980) (lf 1777815) (lf 1777815)) (lf 3375385)) (node (node (lf 81000834017446539126980612) (lf 1134990677302902808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322458773) (lf 1144027563506122792) (lf 134702322458773) (lf 134702322458773)) (node (lf 7047274535) (lf 93468420816916) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 99516071190675) (lf 9372080980121890029592) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926223028272) (lf 116561923440716) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449976937) (lf 96768163708966) (lf 7449976937) (lf 7449976937)) (lf 711647908310794256)) (node (node (lf 1288063580368977934) (lf 123151745351708) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1062963875027648652) (lf 954863182198407222) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8389615675) (lf 1135009369000796218))) (node (node (node (lf 7231862348606289805445) (lf 7527109330774125920272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055115281) (lf 12080021544) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368537) (lf 127552476479496) (lf 14564368537) (lf 14564368537)) (lf 3490079)) (node (node (lf 113809185431691) (lf 6715425574329711493144) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953493657) (lf 6862999537914772619308) (lf 12953493657) (lf 12953493657)) (node (lf 860201) (lf 134151425392676) (lf 860201) (lf 860201)) (lf 3391835)) (node (node (lf 3691192343) (lf 4832165916) (lf 3691192343) (lf 3691192343)) (node (lf 125908377247941) (lf 7822239241346715402292) (lf 125908377247941) (lf 125908377247941)) (node (lf 1126035163149394098) (lf 129754318340146) (lf 1126035163149394098) (lf 1126035163149394098)) (lf 1335324)) (node (node (lf 29140078370853) (lf 837756396002148382) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071970524325265550) (lf 7527136375461634375738) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 208915598884972) (lf 6862873421732043227152))) (node (node (node (lf 22541666230281) (lf 9372080975723843518480) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 954862082686615592) (lf 1466419) (lf 1466419)) (node (lf 193520556769360) (lf 93467883945996) (lf 193520556769360) (lf 193520556769360)) (lf 3522869)) (node (node (lf 10035389090457605750796) (lf 9297978751853001097240) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1126004372998078618) (lf 138550545711156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040943787) (lf 127555295051826) (lf 16040943787) (lf 16040943787)) (lf 3408241)) (node (node (lf 1261056275853262868) (lf 14227767324) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 99135754527527676485877828) (lf 9298023803242437673012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104664461525) (lf 113260637044776)) (node (node (lf 1035927981061849222) (lf 10603790366) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750363153) (lf 9298086856935755857978) (lf 53331750363153) (lf 53331750363153)) (lf 17114718399) (lf 86871082516496))) (node (node (node (lf 10403029131) (lf 86871619387416) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 105557948629032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819)) (lf 3506497)) (node (node (lf 12013723795) (lf 918817891968155672) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405495) (lf 123157785346106) (lf 106115691405495) (lf 106115691405495)) (node (lf 1135037413930598604) (lf 130857722298476) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3187075)) (node (node (lf 3959676955) (lf 927841584031383580) (lf 3959676955) (lf 3959676955)) (node (lf 12249124497688531386436) (lf 9372080995515052818484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16577880247) (lf 17046986878)) (node (node (lf 837764100167843978) (lf 9371756724247253647390) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1531287650886656020) (lf 9298113881832055013440) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 3318163) (lf 1134986279256391696))))))
set_option maxRecDepth 524288 in
private def p26364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c728815e9de71694778c2f91af93b5621d8ed49ddf10ec0878eed8a963bae1ff8ee99d7a163a773c5991dc13b960878ec2824704ac091801c9dc705540d5c18503553b862a68e089dbf12f41b24edd82f23a1a76dc09903193b661b684529c0710cc6b385531c053b5e22485d09dab057c769cde50b1d3b4608b85531c153b3e38386f29d9b18cc367870c8d5b16642ba842d0a961ab2765c10f0276383a764c59f1d8f15342de4e8b9d16162a6becd7d03353b162648ce69d87152c1ff4e4f8876152c7274ec18aea0bb47134ebf8c7e066a6fccdf906391ab61ff86ad0d661c1c36786f30e2a1c342c585cf0a3e16ea75ecd8d0de53aee035806900393ae62ba8e109c1310cc7044663854e0b3c331866d8e0e19b2330c7130cc13ade379858e9b8f371c3304eb59c621bc235bc7130d6e106272fc57d0b0212026fec2ef1bfa397a71cce39063d3ace2248e2c9d6310fc2034eaf8a46164a340c6830d013ab638c86a58dca1a92755c10f0a96383a754c06102c53a9e087815e9d070bec7414ea58132319a6b6c5791ad93a8e219845a9d4315e42d282f70ba238cc22d4e9f85d20c6a74ec2611af13a6e25e8e9989da353274bc30f1add3a5609484069d2710dc748c4bd0b253a3e218845787ba115a746c08300393a2e20983649d1316647164e87821a063a720c48f039937ce0ba859905f2063c6f98e409d0b0c14742804b03513a161828e451bde060400e4e838b3239c67388d649d0310c41ef84589cff108c73ec3011add39ee714813b0da2066c320c6830c8139e61f584628ccb1bdc3324e77886a38a40af8e758d9239ce37b86229ce335ec7164e6f9bfa066a736c7070e0a16fa735c67f0d9e1b3422d4df99bf21c42723ce470c6d39a61d785189ccf00cc0968e65802a02d271bc5ad0a7d18fe31f8e370639398e2d8830f0bc139861a784249cbf051470d4e5d811e03b272dc6cf0d99396621a8e579c76116a72ac179031d394e0c78e518c5a18826fac175027636066fa819a80eb36040af407380e6000c03a4e4f821e382a726c26f05b5392e2cf85bc9c9309bc16f4e478e261b12722c30502aa0692721c45b0d8a1c4c720c6370e22361271fc6cf0c66063a71ec183017a068a707c42f1c1d19a634186689c770c6c71cc6cd1c6f1b3c33f4e35828e052c00e4e338d8a38c638987109c5f15ec17885d09c5b15ec17d85d09c570c2c0aa8d6e9c5310d422d4e278ba21c443898e258cee0c6a711c17f0b3e38860a2826105ea0b3c33687070c72066a70fc7070e0938766c783fe9c370bac0bf819a9c331c2435783fe9c2f1ab4346c7070d191abe37b86ae9c2b10a4709c3ff1b1e359a708c5991bee174438287070e29383e1ff815f1c1b1ab438386209b0b36140cd4e0b87fe1abc37b862f031d38262de845b0d4f1a9c3824e078d9e18fa702cd87031d18b6383862c9c07163c700c6cd0d9e1bea6ffc2ef1ae237f618d8dfb8c6e37e638986769bef16642de4df5831e18dc6f9c7130c5537c60a48d6e9bdf060c0d24ded8876058a6f5c4b3096210926f4c4df0a2d077e0db84b303bd375e0db82c1056a10942598dd69bcf11e423d81010501379637d8de38d9e189a6f0c6510c85377e26c8081044e081205bc08b08a502ce0598005016d377626c82009bb7125c2b44dd9948228fc1378a428c8b186c36d86449baf01640ee4dd5810e080a19ec32906fa0cf26e9c1bb052e14e413f4dd1816a0e342294dcf81fa00cc096433b86520fe419d49ed85d60ba44f64dcd8912131a6e5c03b080204ca0efc05903bd37260c481870039371e38986f08beb17d40004dc5830e0b7a6e1c4950a010e2e1c584528c331864328c6ff0ca118a60b186078c0e18a21a6c32f0699370602c84248ddb1b6c3764dbf80a607726dec1d903b6003423882069b7706d401e849b03a11b6625184c68c9b1934301c4650c061b6226bc33100aa0edc256835a89ab13fc26a84d708a5195626c82028c9703dc13345fb8bf61952305c64b0c1536e6197803d09360d2230ec32f007a126c1a545ff823617fc30e464b8dfe192a6dbc4d90a051c0632386538e02194a306c6c30c1936d629c8280890f06d401e849b039d009e2438027038936ce26f82028a1310f423145058a0a11a42844db18e2618da068c4190c761bdc35c40cf819e00340684daf8086127c0ea4dad811a114a042c0850112114a6d5c08709b2081a6d4c5751b4f164c6d2c31f1b471bd437b867a9b4312f425f89c29b3f1be46cec6e50d21366e25e8886899712f44f944c98996119c2644d99887a1092623c1eb03c6311a6cbc081044202ba6cac4df0a31364e2da85b3090136466bb81ab09bb060c00e44db89ba136c2294d8f8d8e363638386ac9b171abc37b862e9b13063422c8d878c5a1a9e38386c68c0b18143534d85882e17426c1c5ab0b95147626f82068a371474238851a9b0318dc389861e9aff05fc2d2819d1afb17446bdc63f0d9e1c6a6bcc179059d0b76271845285b70b7422882da9aef053c0c081aa9aeb122c26244f989ea13e42404d73849e0f6c04c80de9ae305d46b444f789ee13ec2404d6f830a06926b6c261054d35ae21d858e9ad30bbc6b24d678852116a6b2c1450335358e1f18d61886a115a041c07f0106114a6afc47b08d200e40e94d5d81fa09fa6adc0330161) (q (ReplayFast.packedGroup 6 0x14fa7f3c3a11fcb11142e74fe39b6238c4759ceb31e353f8638a8e1f1c953f7e21d8f708b6b0b7c16d85b51ba93f762cc8fdb8aea173a7ecc2d908a53f5e7168eb51f293f567e28de51e953f4e00a812c9fa311cc2b34e179c2e0fea6d9c0871b653f3e31d86a31f213f3620a81629f9716947e4c5750ba13da62a08f68876b136c1da83749f8f0df42954fc5827e058a7e1c35107453f0601883469d1712f47454fbf89221402372c1570dc93ef609d817503313eee6c783fa9f73116c0ba86c51b6206627dbc33707fa0dfc7dac69b0d613ece3308d6c9c3b154c70e4627866e189c1fe4fb18742149c302c6050dcd1a361af868d06fd3e967d285e09dbf0d4476f4faf829e00727d6c5751f5716642e84fa98346061418a4fa79e1e16f27d2c50b074d3c5624b83488adf3af41fd43b986da0ee22b5c56f08d615aa75bc42f0a960ffc7078d8d082e3ada70ece1d08b11c4e78a81628d77043c75383370e2517f62fe86ba9f4712341a44f9b8a3e0e8279ece730d7210ec79e8ea69c1b38340ae4f999f36162a7a6c6b91e9a3e6419a854108153e862a58f949f3f00f424d81d29f3b380422f4f9b88260d7a7ccc4bd0b293d3634786b9097a3a861af84130b253a161b583a09bbb18b47434dbd8d3e0e826d7c403080e04ac1a44d7f8806311e01d83488e2738341fe47078a1e0e821a2c48d06891bfe016803108091bde0ab86f5809e1092377c10508111b960a8801c8db70f1c276837f07421a7c34a46d782aa3a1236ac17f1e991b4e2198ea08d9f0be46bf46c1837236f235fc1b91bb90cf6242833c8d0707a4623464b8366192a0d6c1ed1b5d009e0d6802684d706cc1354269836609a2136c1b304d9099e0d9826683ab06bc0ea41f9836207e219cc329067107160d681c4838706b40e146718d0619c232fc6830cbd112e367844a8c031b3c30046338d9e18ca349c6cf0d2517de37785f68d371b9434d464f8dca193a309c6e50c25106637b84188d731bdc37a465b8dee196a30bc7070c2d03e638380f88d2f1c1c34b46598e0e1962344c7130d7119ae389866a8ceb19d4344461b8db6186a35ec6ff0d7917d637f85f488cb1b5423246bd8da6119235dc6d708c9112e360844a8d731af422546178d7e112a20cc6b90831180635d841881f3185c07c40018c0200022fcc5f9000117de2fb80009de315d4158c5a502fe3bc207fc2970a7203fc158827e9f2f05240d24f958af235aa6eac1b91ba936fe0db8dbe9b5706e46d54db5837636d2771c4af1b2914760dc851c83a706d40e941d1836a07421a2c32f06890d2e197834a839b06d40e641cf836a073a0e5c1b5039507860db81e083ff06e40ff41dd836e07720edc1b703b507660db81d886eb0ccc1ba4347865e0d1a1a4c32f06910d6e198835a840f06e4103420183720802102c1b90409080e0dc8202850306ec140428383760a0a13fc1bb04fd09f60dd827c9abb06ec6ae4e3786163b8a2bec57d1c6d377e0dc8dde9f27051c0b84f918332111c1d14e75827e358621a81631cea35827c7c4350c52359a7c6c36d073518a631486d09f173ad42c74f898916159c7c3c473098d3cfe0888f3e86c7130c1b146918aaa1a427bcc5551e6138660ba8e828d3b1b3c34e46cd8d661c32346c68d0d2d1a462de81171c31189e70b835e8c4738a436686c90d9e1bdc37d86231eb10d8e032843b1ef2105c20981630c4a189c37286cf0d221bec1b185951f0b0cd42a084029f071b94209869106c9164675e8590817b02f4060801c9dcb10ec7724f59887601942618f589f03052474b4f7f8af2163a7bec59f1c113dee729815a9ef310ec2618f770b26105437c86fb0dca1b3c348862706c6056c19a810508093dde21d806509863dd60b18f739bca164a7b8c5750b32153476785bc9edf1bcc2c54f6d8276066a7b5c10f1ca939060da8e409ed30414203463785d639bc20886369ecf28f47b2c4c91ec712fc6734f6188a2172a347c6f70d1d3d7e73a815a9ebb19ec18d4f5b8da2395431ac6830c693d6679e81629d8316947604f578aea16941768f558b261bc4388c7130e2217427a9c2ed1cad3d4670085929e9f169417b857b0ba1390e2d28d7d82f20be47218411081e35f274ec5a505ee3a727a6c4330b4a0be47214f4b8af2164a794c43f1e513d26054801c9e8f02640c84f45821a3d0e78683209e83043479fc5531c1d18de18f86770cf61c4c37b86370dea066c79ec4170b253cee190818f1e7318b433c46118d1e1bdc3084f3786a20d9279ac6f50dee1b82799c24b063d3cc608b8e0a9e5f045c0c74f2d8516063a361c6570bfb000436185fc9e5705d473d4f298ac63a52793c2db1e4b06246d9c1b91b653c8e09d815e8cff3a8c36686cf0cfe3c8612583209e3f017c0b14f1d820a063a78dc2fb1ac93c660b8814d05813c5e21081709e2b0d94789cd9d0c493c462c9850f1e073c0c37c46b38d9e1aca30ac6830c29392602a80cc8d3f1c4c34f46558b5639220b2c1b90ca9056e0b2841102b53c3e224818e9e1b057c785ce730cf53c2621681171e0f154c1ff4f058d020c82781c52d0dc71b943714f01827e39da753c42f1d4d3bfe7518efd8d9a1b3c33f83209c7738ec7514e399c723a8a77dc10f031d3b3e2c787059d9e1c1277cc2eb02760c6c6fd8e1a9def387c33c4ef5821a) (ReplayFast.packedGroup 6 0x18b40ca513f89be0802680c1ed1a0144f621984bf1ea2116a89dd07b1db938fe12081bf196519761478e3f0cb944e604190fd015d44de20181329da310b47685135818a1462899c495039944c60198132a25f02740c944a5894a161a896c5cd215144ae2a688ee8b6b06142da5129861202f2893c3d708b144961938ccea247020405851218072102a88fc039007a101288ecf5108b1446e237800908fe04b42b484068947128c26284690a3144662199077a0ee116a885c6b91ce6442a7cec43307ba3e7474842a9835e06cc1544ac7958e13bc2768ac0958f2db42788ac6a22f06241015115a22a18ea789c43b097a01840b18f1306cd44561a88418a22710ec0af506f887641ba885c43b22163e527f3c50f06a23f9a888c4450741443e35c8e92a21b0d44300510b9ed2057a883c59909da10f428483c106d63fec38a86971c3e0dfc7c285ba9abb10f488285391aba441a2dac5b5034d44262488568a207100c8818406a20f15a424b8404a20b101c20180fd220700ec0964d7b85f635ec78d51018b3243fe2c78eb50b9d43f60198037080902f687980bca0130b8480482da817b02f426ed0f30352069c0a984dc9ac30f7c6b050fb9d1e231287cc301030a0b7a87bc185034d43d67ca8e011c51030e1ab80c30775426e66d8c95050e32d2334cf4f0cd2426a879c181029e0692878c5551c2943be18081a6a1db053c73e50eb8b1e1c142e150e98276024204ac4fd0739000604a8000a1cf3c2408b8261213943963638e28a1c700ac05850e1878a437e1b583a49fd310b47f450dd9ada199e3339018a1b7061c13f4fb78a7a09fa7d7c1531f5d1c1e1ea836b06a21c1a7cdc3d506d63e6c7db4e9d9d3a19b438a8f4e920710b421b8902a1b304fc09d8928930f15e42ba89868c0318042c94ee98a963ba22c8c42d0b220ffa86bc1751ed94356276859f0b7d434e2ba8eee9dd33ba41fd4d6d828a35b2868c4790a05433e1ba84528ccf381c33350cd8a9a3df26b6c2f51ad9112e225870ca197034c1f480caa19316bc2f0509da13a0a3a6d5c22f1b5608e2863c5790aea2eea848c54d2121430686090c9218e349a864c20b042e31c2863c21118e5430668490c11a0d431610582191a55430e1098d34a183083463550bf807242f624c81d2a17742ec4ec82f915c542ee17b82fb13b5245e219891680eb04ec03a8f6c9ac301846b050b99d6a164a48bc42d0876245a253c4a7094a109285bcebd07fd3ed61c18fb507fd42868508cec9b1f363c22c50b58aea15e441c50b3827e057a858c5531dd542be19b83fca15b154c4134f8b8a9a16647c585d0a1573e742c750a98aea15e447050a78aea15e45dc50a588761ae47398593082e057a851c0050405428666d82891969427e11381648cd319a438e4eed885a3bb232fc65f0df94276359865ca1370bdc6b649198aa6153448c5099883e069284bcf95212b3ad47a750938a962d0a848cecf1d91423e2bc8eee991315e47c58f4e98b705e40c84c3598b630d406e8c88a11b0f8c22e503f886640fa845cea32113361c8155087821a057a779c575027605d47794d8f8e221b12452c6d5114904d66c78f08826304d40038130a10b043c73b50838a96163a840c54b0b7919d67258e1f0c710ce670f85bc8123043473b40018132024419c8675000141fe01a80aea0fb359c3638d8d1dc93c9613785b120ca160c16d8f250bc1370e26c8dc29c0b043c0ba8e051c5141ee6c38e28a0f31ae47ca50779fc61b12199c33308a541d62a6858e9f433e847008d66a0e70d4405d83a6a0e30fec19a83989af735ec2ea506f80c212f47ea4d6585ea05fc3628db11ac941b6271808d040541ae33386651c0e3ace38b8eb28cab061432a5069806a074a833c5750b1d419613790638b620b7a830c05f20bf40d437d8de302c5405e05d90170749417605d81989f1f017c7c74e7580be39d282dc5130a22120282cc4930691031e0c180c70345405625e84370aea0dac1a8850f074241343514f1b82ea3c6a2e9c50f0b3238c480a85d301720b9c0d4505782ea066a82ac35b0849414e38185baa0a316441fd504f8d461c5c7f3504d8d72164a825c56b2093155408b8cac8c03180437d501ba0360662823c48b1aea411623985688ce30b3c338870ea087190437e5041a05640fe6c3845aa07b14dc2b4503b80fa02ba81cc6b90b1d40de2d885e0a06b12fc2ca50338d8e3e9e3168e1f1f4d40c620384050a820cd47cc502f888a0e0a816c6b90d1e3e62801c4ed20060dfa815c175031d40a63868e5b08b9409e01b8346a04b0d44742502381860072810c4c31e95407e1d380db0a5914fe13d853e9f5715ec7d5449b89360d3280ec6a50d95406e20a83a2a0330bd40bf8d64a02f111c0cc50159c621a7c2cc850f0b9e104c1d3501385ce142c2f05011827e3a9a807c3110349403635287190ba91b3e05d86cea01700dc1a450098a7a3572803c3a11d5a173a802ce731f9d0d863478360a00711142dd4fcd8872150420583351f9a0d82800c583062217827ffc3830d3618c27fec04b00d93fee2cc8ff18aea3fc27c8c0bb1f213fe60368ff7801e04b27fac15f1fe7105c2c74ff18a1e173a7f7c03100560e7a1cbc335072d3fb61cb803706950e063168697031a111c1c04feb806602ba7f4cf090aa63ba2139c57f04e6))) (q (q (ReplayFast.packedGroup 6 0x3dd216ac1b103660b520e9c03903a503f607e82809da715d47698fc88a0711bc23d85029da712fc85c416188763b4c0b0523f9b72312a91ec1d903b6015c6f5523b9f46411c6255239a03229c291bc43d080e3c548cf43498dfe0d2291ac6e50849058621d813b02c148ce0468206a1a311ac868523185f62bba917ce311f9148b691682f905ea2ee2916cbe905f62e2a915c05f1fab12fc7ea4a8f897e2a3a620c4bf188148a607e829504fd418621d813b20c1489e07e82de9d8710b476152258752114a911c6b90b29125624a81d0a443136427f44898912131423884fea43f1364103521d82763b5290dc3e906e9486623484790ad1485e9089108a42b15e42ba8a70a313167c2cc8a7c8453126411491888acf48442b350538b3e466c82952138922124c205521188d611e427f520f9c4629e2811c54d23f9074e24a81d2817f02fc811520d83f60b82905c49903a13e2e2ba8f8aa413378c7915079a0f21c222b3c4910acd3ace31d8eb2856315d4158520789860cdc2b74fbb8866154c7dd52058d4e392a901c54b0a9a2cfa900c1c7047147fe17c8fcaa3fb10cc22d86c90d7239cc7fa51fb818a069a7ddc3d3066e3eec22c51f9893215a28adc3f5077943268ad90c909fd36b62d88dad05c147de0308fcca3eb15042e551f38dfe05c28f8c24b049e1ffa8f7c54d239e47b6382858ca3d71b8c33e51e98a9646ea158c13b0561479e25e904ca3cb154c8dd47f9897a12fc3fc51e3863639bc33c84491c3e3b1a79fd0b1082e3cfa8f0d0d523bf3bdc18e51dd80060014065463f8c7e067a8edc24b049e1eda8ecc2f30e2210446d4463782fe18da8ebc24b048a28f28eacef7064138961798e25239736c471891caa3a70bcc73784491c4d40be81785bea3a30a0415b43558b0a0d546cc47118aea0bcc18f8ebf0cee112438851cf8a9a473627685c2a3970bcc8e4cfc908923db26fcc2ed1bf215f28e3c43b0b253dd621d8f74a38b05fc8e1c2eb2339470625e9051886e0cdc2a99050a37f1c142dd51b986d60d448dc51bd8af215d45cc4b5f96be15342a58b5a96bf2d7c2a98bfe9f27081423481d286630cc42124f178b4e020a050c0a1014e00726a3c43f02423e4a2b7c42d0add350e13a8103828e040a654cca91a860fe46a34f1188363c5a621c4bd188536f62878f110a5a10346de86dc9e2315d47884e179c2e0d7a2fdc54f0a8a09b4232c5fb08c916362c6840f0b2946ee21691ba9e07154c216824b097e3c0c81a51bb897a0cdc2b7c56f0b2946e62ba85a50a1e401a8dbc245063138462ba854b1c2142c621d8111216146d62a583371c9646ce36683faa363106c2314d9f880e467c2a083350b2a367c1af51af87d2118c20d841f0776113c0d1489b897e12f444d4013836e004a8b8c1b722e146b62bc913ca20315d48804e2182fe3882843c13f210d46ae21d8f1e9d2310c47484fd588763f5270ec4331c39189e215862698130f3c604414f829e068a861c20b218541961869064a35310ec7a54fc588763f128d3c5991c5d34060408d00a34b00bc0e549038876240a8d1c08703fd403e0aa900e8cab0c2c32a433d804a0cf229dc53b08f211cc28c853d0bc146860a48e7ca33f10f420250bf853e42fa2bec5a505da3f2213bc2770af9466621686909a0b045c682466f859e19bc3368e070e2a46628cec63f0339466e2cf817f0d110ed6229808907693b3e2ba8ecf1bed1b6e1b586da8d233de42248690a08306140d14d0588524102628c3bf07d9312e21e84028d070cbc23e846d087e101420181290ad1079e0f38c510d0634140f78c4aa33305fc6c2c2f91b0934861988d0b8b064662628c1e718a2342c0f28d20a333053421251979b8e35b27cdc5751c050dce05f837307751aae1a88439066e043c1fe86270d561a7c7cd5195848e13bc295519385ea3caa719ce291c663d3a84ac43b212a3d2a069c003000a034a8c8c20305c5427e0dd81b905c5094e040909e835b06bc0d640e981d2094a8c7c471040539ae735831ea29700d48a5518d810207fa8c5c48f231300d40e744a98952076a8c3c53104d946160f882171479460e0bf8f6ca30311c4281517f895237328bec4cd03f13dd609d8f74838b37840e2517b895e076a8bcc2fb15e145de02981d8a2eb0bcc17d8ae4a2e7009c6f0864aa2e312a4009516f809a07628b6c50f149145ae4dc8a4d14a24464520401383ba004c2404d7d8b3e35f28b2c04322c945a618b85f0a2cf16dc2f55165894207528b1c4af1b7d39a626984af1cd145862208e78a2bf14e413f515d87ae4572604c3c7079630228aec3cf07ba301a8adc4d309fd456621883c908b1455e5758f4f15f545560aa83050351454e21b84bd205943fe28787070af6403269ac43f00d6049c0b84cff98e6342410e8d3499f712fc25e8a9099b333fc66c852519f534061118035016931262ba90fe988712fc49f4c41897a29620f3c1e703e207ac0fa8c4083cf310c0f981e71891310e6808c429a5334a4688820b1a65451e6888c7d042e34ca695c02d00e131c6695914718e2084c6355147842a451a695cc7f1a26084469551518006003c097514f88660f5c855514d83ce07ac6844e5f8022004c72f514b892a073a30ac6150da1038604c80e0a29312640e65147843a341a8a2c2f513ad450e0418feaa283) (ReplayFast.packedGroup 6 0x17cc0a0849d0a1210f41f483c123c63e0c4d0899305d61ebc7ae4f838a9a4aa47c18988a3c7050424e8509078205d48ea91e324f70bac8f7d2a712e1478e5ef8b3f179d47561bb854d19da485c350c4ed19d10506350814112a13e1634b8e1f23a617e42e141418d42050424e854702ea142421e83c11f0a15042038c4b020a0cd40c786310c6a1a6c38784ed23a716fc222837ea0731b8c3854b3f86a212f459f4f85988216343798e1f23991a8635089b0967f10dc21e8595167d1a8618b92cb028230ac7c2926b093a05048e986a123aa148c8f746a18a121a841f4928f049e201a350c5090782153479a86f30d42163427684bd173a3a14206841321d53e160a0849d061a160c81b85470a123e140ba8ef51e6a19e4190903907d20eac6cc814d23b540e61868583206e10f48e7870d0c66063c0828407208a486428c4f859f06256279ace1f239d30ae2a691e318560c6a77ac175027610ec77a4c2b8cf6104494a4141a59a05025bcc4d708492d966b887af0c75050624e8b310a1210f41e0896302ea37fc4d881410f5a20dc1f48ba1175e10dc25e87af06a22cfe6cf862f1e3926c618b85ec92e305d421e831b1cde19e433d84170c5a1ae42c78f69031d050624e8509061a160c81b814112e20fa440a4971893a14240ba83c1087a2c6421b84bd0f5e19ec3178321031e092c0828d9f06a22a723d7c4bd086e1ae42ca84131d250506285817502822c623d6c0990322154631686792531024e04984111f09127624e85510ad62b6c2a68cec893b12742a88be516ee0bac0bf89b11bfe4b1c9548ce117660ab633c82ad0c5a3cb466d45518ad615442a58cec8aa3127456f842d0aa64a9496789928a8f0c5c2f9449da5b612742a38dff0aa22d9459f92d316f20c342c1903707aa13b425e850b0a4e1ba43408f2114bd15462b592db093a15342648a8f19f9151e4ce8f8312e1127696d8c170f5e1eb45bb89b1086e37fc5d9809318560c342c190370a162a84125927b1e69050604c824f03223cd437186308227132467e409382ea15d417990391f0a0c6c71385470aa205040a186770cf219ec2d18e310c5a1ae42ea818f0322164c24e811301254b6e216856b25b6152c96e86910992310467e52dd8ad64b6c2a584c9188633f296dd2dd25b5024e04985fca5bb2b7c967c42d0aa64b3a96dc9a123ca25d27ffc0991ffe3d1a889ce5322254b664a892d7821e22a296ac31705914b4e2ba82f30b32389a968c56b19d94b3e0ba8f30a59b0c5c965c4550be54b262a98adea58f2f94962c2eb06354b0e173831ea58340545fc52bf85d60bbc59b469389da10dc25e86929b4f305c5d98437097a15e46d3463f85de051405d863e9b7b0dac1258dbc8d271a4c86a4a8f897a2a3a95ec4bf097a29fa2fdc0f70bf54aee12584bf1b794ad619b92b48e230bcc38846b1866e12f435852b9897a4aa495bc4bf14e94ad621683faa56710540cd47118aea1c44208929ea563092452652af8b060c3481b46b1886e1ac2948c0b925214ab62bc90eaa3a70bbc0a291e2a0730bcc2ba91d30636104481c867aa55715842ad84809b4f0bbc6d34637849e12f431b52a982fe0bac95292a7882239ba952c2eb02fe0c6c73792950cf54a8e1a288f89f3313c463346b187f61ac46c68d9d0de63e62950c4bf0b194a7e6d2858ea53b0bac7258ef7063536b62d88dad05c24a6e2718374a533093c1905297849e4752829c4ed06d6414a94ac6b91fe5478617591e0868b0cdc1a25293897a33e28d9c3510d19386e38486b90e0636c42c584171c351a768d985c28d270d441b583d50e061c34385869f0d3a1a4c37183a307063cdc29780b9011e0174948c23b01d94a3e57891d5159d4a3625e91a8a5171534944c54b15b54a1e33d8320a50b10f420352578a9a495a313c4bd215e189c6c6841325071bcc74952818aea300293fc43d21fa48da93ec6f11d2549ee8f583209f0b15d48e945958d721a3c2ca8f8506bd49e61278850a4ef132467952758cf60c7a802c06101760d448028dec9daf10ec2ba82f31dad47568ea91ce8d531a843548e1f0c823b1c22481989f0712f48f74cef86a2367a1a2ccef068a33ca312cf751f061892939c6f30d2e0dfa938c3e9018549be789817d0bf30cd42a08c4a82fb10ec03084bd02c637942c6417b87d2142208cc5c30e121ae42ca811906d6414c25e8bbc823312f45f74047808e05ec0be85f90c3604620d6c6b91ce619948d48f95222637b415382ab0a6203dc0d64701848a2ae2136c24b149906b613687010359194e18d8e6f0cf2112473646478c8e194c136526d8b021782935c2ef15dd47266d88e31239149a62bc843b0cee19ec33086b91ce60a9c7ca828b02bd3cd625e83d50a59300e2c68f350a4d2f166018bc505e62fa2601c2eb05f2300a933c46f08fe15a2932c0f5075e03b2931cb0d24c30bac57f525f806a482a822c467208919c63388e4aa4bb11b423e8568a4b737ac0f0433188ea11f42c38330a4b311b423a84c4894f129c26252578a962de2775c42d1dd549561738fca9763388c5d852538096032a928ce310ba9126e01e849aa49f12fc9254cf1897a0cdc678524d86d6185c38a524b8aea169417c8f54a49348ac5c552478532491601c81d0a48741ac17d82a69daf163c3788db11c623b5c7b6524180be)) (q (ReplayFast.packedGroup 6 0x10ec8388105080e15042b290ab0d412cfe137906505b606e46e445b98a120f042dc84ed1f0a19e48ed83208b7314241e0843d1bfe050415682e705d62cfc21d9071020a101c2a085b9215715c427690ea8b73041421e8407052e16e2838cf231ca240aa2dcc43d050a101c93f85650536318c8648cb519b6325404e917319d10ab60ba8e6f063619dc33c867b0c5a387c7c286b903221aa42dc82ac967f05d46ff850907820fa4839814105ce0bac83888e9167e2392838c50907d241c2839c8d9167e2352838c583206e09bc21e9071053a04ac83282db1b5e06240dc8ee308da1b9415b5071887a101c2b286a1a1921a82802c43323963fce362845a9e0705d40c881990642023c9484141828226c26d3ce4b0e061c348cd86b306d241c2677c4bd19dd3696055839e90b736942c6417d897e12f4545414182fa2b7c0a0817d1b4e216c2cf928b1c122b726d3c85b1df2167c0be814115ba22a4704843f12a215042038c27820a422a42dc85b02fa2b420a0c17d02824a240be885b184d32362cf91df0b790ee61f291b10771309e5688ad50b3e10dc25e8e1b0b790506284814102fa216c6098ad707d60f94568880515b205fc60bc24f01764672609c2eb15a1216e0be885b159e37fc4a84bd787ca118a42dc85b061a338242dc54705de05f442d8ace96cb3724229485b85ce160c81b850b10b605f40a0928b15ae142421e83c107d60f9456a87af100a2b643519072934b0cfc625485b82fa216c25e858d0dfa1a04190824b147d216e0be8ad48c7f093c05d83210cee19ec6d886b90d5206621b0c3610d9105f60be85468c6f10cc855417d828205f431f89a516ca11048b0846307ca2f5c25e8c130ad6216c31b8be50aa6044a42dc85b108e154c9544c1382fa18fc0a089a516ca4584220846307ca2f5c1e087af0cf64b1494c884697af2f3c93c8851182602ec8e24b6596ca10dc25e8bd7182e4aa42c688ef17ca1bec0889208982f154c48c8ef917c92f5e5b28509087a0f041f587af0cf64b144238ff311dd2d965e78ef9120d26965eb817f05d64b14737867b082e1ae47498c0a8c7f05f496a844116ca458423183c107ca26942b58c170c7e12f48028c8d0cf6093c35c8da70aa6163260bc30d0b0640dc2858c17097a044c2a9885b184e093c1a880bb0c09305e60b8f03152526964d2863f0f5e19ec802c4bd191a093c18f82ef15e1323621b883710b215e4611c145221918fe93c8851182618fc5d049a5861a160c0a69037084a142c26b91f1184612f43d789a4984713244288c13152602ec25f8c8c96cb4b540be8141184611045b285088c0b14b430283a696cb0f0460584bd0f5e1b848028ba916ca26aa802c3c1061a160c81b850b0a5a092c54c4ff3827649ba611cc23259e26aa7c8c0bb086e15e41778145222a067a6bac13b200905f62a6817d19da41146ba92b919cd3c1678286fc9e233c44284843d07820fac1f28f91049e0c8433b86790cf636c434f8e1f0d721ebc2e1858d0d522f2428f90169f2310f43df883d108210ec79184bd06a204146cf465f897a339a32ec6810d6905f62a6817d25a1196e45a83cb1161097e1f5921a82fb196c61582ef05ce153432e825f02f90a3e1908da32541097e28483c1087a097c4bd8dfb0fa9097e21e85090b0605341d590371b3212b41ad86f700b205c415b810504be310c147865f0b1905f632e865b028214240be88669e23188473986071c3e19ec37e85c3064214942c6417d827630ac177854d1e2225ec0be87d49e2304ec1e08c2b05ce160c81b850b12b60f943e8824f24de0c844cd86771b621a7c80b49a58dc214b232ec65d18551aa62088ff28cbb14241f483eb0782196c0a082e705de25f421e8583206e142c4cc89a50f5e0d44351870923c60e8232dc54d02824b440ba91ef02ea37fc2a68ef50cb60b9c3548f110a120f0421e865d07ca0eac5cd8dfb8f5e093c94343ab8b06053481b83ab084919766ff81750a9a19747c88411086e2e7412780bb064237ec0cc4f919bfe153412783210cee19ec6d8869f0d721ebc2c78b9d082e104c7c851e3888a3b1a788c5090a9a3c448eac3e5101d3c4628483c1087a1974418c82d167e20c232ec583029a40dc21284ad06b61bdc02c8f11056e041412f865c8d530b9c2a681751dea37fc32d8509078210f45d286a9206e160c12788d506421ebc33d46a98a120f0477a850b23c64754208840d086e240405d86a9074d47561e0843d23a9478e1f288b2a3ab3bd42a6824f064219dc33d8db10d3e1ae43d7858f1202105c80b4ba58a120f043e183e50f822cfc3e2465b8a120f041f583e91f062e94186865a974b2e6c59f8ba48cb714241f483eb087a160c0a69037084a34d4256923706b6041402c818f056e18bc12f865b051d3e0e47f8b3f12150de61758e3a855b1a241bc85be828305041568b67093b12f476242ad82820ddc6208ce709da12246744141828212748f1849d1f0605040ba91d5055a10cc22d8e3b0d8e0bac3168f47108d47560ba854d18564aa4930843308b61b1c31681910132202224ecf83028212744b1854d25524a5c3eb449d893a3e0c0a0817523aa49ec3d68846a3c7478c4d9843308b61b4434092c51325478e2a692a912a9376e2028ddb080d0ab66ff817517ce2edc17592a906360ab46704f83862e) (ReplayFast.packedGroup 6 0x67415d825d02fe0bac6fe8981088204a48cf8407092e0d240b881371cdd0976013819d0282021415d897905de0f044c5893d09da194a08dd16102360716284864a823707146fe898f22c2046a0e2d16104b906760138085088205040ce916108c60f940e2854b05764a742a581751bfe20ac31f8b86838b110423183e522c237fc0ba82bb055204a4203854103890aa64198b89181e2eb20e2c44108c60f941e091611bfe4a744158b8917062e1c8cf8437097a0d4405d83351202454c20b8fce833b37fc0ba808502820714216854b05760aa40ce855d0c6220ac8da882c833b37fc17184ed033a170c5338709097e488a171cdff05c50aa60a08085038a152c0ba82bb1bfe0f0415484830abb2e1441782eb1c96093c8ef44838a9618c4358882c85530f042a582bb1bfe0fa415482e3a53a2e12154c54b0d622e0c8298b9c838b37fc0ba80850282071415482e3174e18c441942e3888205641428129233e101c24b85410aba0d246a38283253a17fa154cdff04ba14245c4819d174d09761f4811b17122e9c5cf86931759046e2208159050a04a491b84070992001c37f911f0aba0a0c08d41c5810a067e15d8140804f02140ac8141050a0b8c01380470576254a023c54b085a15e417781451efe3ba477686f1065200a46d886610d6e35a40cf82a9008d009e171854b085a0b2c042814102ea37fc70581150212009c8b08ced09060c5c0e2825d048a333a241c2cb04120712133c65f14d5071614282970536132466d8cb519ce099c24181c4804f050417181751bfe0fdc2a5842d1c160424013464389de319a013c2cb19da0a142b382970536336c65a8ce904ce194432184ef004d0b8e171864512bd194e12584bf063e47ac29746458c8a0b8e0a08085062e142409482e30bda467c2d8838508a609240c385090252467c1c783910882101c15d82cb1bfe0a146e9829b19b632546748c63196a03dc133821d1bc2009a325c981134e0bbc0a284ed0ca5191604281411bfe0aec57642e3810a05041428159059604a4220919f080e125c1a482bb1a8e374c2ff8248838707ec171411b99b630e464a8cb519ce03dc010848303e6046c32281c28bff37fc66d8c39192a192c07b80210aa317fc32b43b984860c721b9c5cd13610ab67558964810b0ab418b85ed010a09266218ec4810b09240a0819702ea37fc2a880851df2393c5c48bcb097a0dcc42183e11aea49dc1f28bda86e72f2c1f5837324ee0f2c5ed40858aa2092432d8175032e1f1c231841b0dce0db41dc83bb0bb2021422980cb001e062a373c6e70a962e943dc47c7920605d41f286e70a962e943df87c11c9612f470d46e791d6244460787c68cb715446ff824912060fac32d88db11a6152c6d388311c95196e2a883eb0282065c1b9865b19c90dce73c841f083a106c1f5836d0772144c93883730bbe1764229818b04e21b9a418c08f0e1a18cc62d4551849215440ba86059c9e16e62648a8f19cd15466ff82490282181443984630aa2236c3de88d50a960f8425e88308aa3107420d830d0aa240dc1b685130b720eea439cdff078222ac2c1830d206e142c3dc824f064219f4371889b0a5921be04b81908c0b37fc124814107d639e4302855111b6235446c854b097a0f2c418ccf71f1233ca302ce7908360fac1b683b90a260eec2ef88ab0b73107c20e826f1b7e0ada2a8c41f083a0c3413790370aa20ada124c2490c0a14241f5813b078216e2302c2491df210ec09d850907ca0fac1e0843d028205d48388e6f020a0b9c203919f0a820cbc1a088310c0a3c42418cdff02ea04ec418926f0c7e2e72302c58304de40dc16d8b3f1dc6055c15b42498a120f941f583c10492181443987b310da02ec12791c48c0b21cc43787b301760d4412784bd1f221814435850b255d09261248140981f093c05d91c2974b093c45682eb191924062c586f10de61a7c70f83a3088a16f22a8cee305b509260ba850907d610f41bb8ba50492154494e8f10849337fc0ba850907820f948398583061a40dc137850b049204dc6cc82b7095a01641ad424982ea14241bb83eb174a10f412485518a82101c08285512055092628483e50782224c12483210cee19ec6d8869f0d72405c2c684bd12010ab615689b097370914190448989de170a156c489055a256a244c2ad09da1222374c05301951b9e0ee82b6891333a42448f63126d1b7e87e80b08d430dfc2fc85ba8b731f449378958855b05d415685b90d42393c58f46a18b7222ca318c4ed01320f6c0c886310c6a1a6c387902e833b05d417591e121aa08ec381870d1b6218cc0ce81910172023c07845b9855a16e40ba8e4f0d421eb440846a182ea04ec73782e71c9e3be46ff84ed0d422bf436f83e919ca0f5458a46df8dbe0f541e38c0e8dbf2bb42c190370a162a3c29346a182761b7436f86e70dd236c43168de30d4123fe1e190248d431a046f6805d1e05186608d861904d516e615688b723d222c2156c2ad087a14246ff8175028216e409d843b1df239bc83882e7020a101c2b2855d0d4210f42028335065e0f041f792370012416c47f883f1e262f1a47fc3ef078240dc8ea85831e262e6a350c3c107d210f458e8cef162516e628483c1087a05d42dc87c3049e0c8433d87af11fd16e61e083e91f050ab628483c1087a050415682e70b72)))) (q (q (ReplayFast.packedGroup 6 0xf041f4855d02ea17fc11585e30b1117fe54a8a8d151615d4179850f0baa1c6438d86a51c0e4acc74245898576263c0ba8ba3049617fa049c19904424584049806b02d648da049c19902323ca411091610bc6110423183c107d215740ba8f19020a240c049824b0b11024e3ab87591516024c52c458985e61c448ec858912e1240e54a824b1e7515764d1893f188626646de899a823f047c2ae422184422c5a1d8cf1d080d088611089111c7508860cc822100d201ac481811917120aec115814d0b060c341d590370b5610fc69084251b9212b41ad83b108a508861108b91162a25ec88c89a297232e741158199029a10fc5c88170973b0aec0cc4b91820a422c4ac422184422e264ac8b159d461b146d88d7115cd088608c81991206088415d822b962a25649678ad484430534186858307560aec219843f1a8e34d41108d2102e2132411543ab837606dc15b422b861a160c81b842509ae041411580ef01da0f0411d8efd08bd08ae1868583206e109425684d70b56023c78b80ab003a072c02c82b704f613e42e5855f0902095426d80f303ce05cc1e08d89127d08861868583206e053421f842509ae05c40828d211a6a16ac1d580ef01e6023c78b80b5045608842e582e105b605cc5c485590abe06ec82d915c971313242198d89188633ca1d5c43f061a0eac1f64b3f81da03d405c83c107452a3e18d85751c4e2a0633c862d1e1d269e2ba913c933b0bbc571498f849612fc8ec490395ee0de458b41999162066408c898f0bc63894481498f823210ec0cc85e3122225640ba8075020a043c4398b1492230bcc58d490388762da44d1810d20e121ce2b1928490b7150494248338ab214fa3d2c24b097e216a3d1c4bf049614b2300c1bb03720b6a27ac5630b95066658b88b1033204ec4ac809115a9066630088b1027606648428958833304643d19005027613d40ba8ea31e5639dc36286c905de04146d88e730332058c05c805d162a158c2058d830f4a0e3c1ca80ee8f4b36e42cd8ae689eb26744d185631b061e9427e84f5129a0914419897b05de39aa419c26f20ca0c3488b82da8f4b158c6c184e5133238a41eb86c50d8e1b246d886971ce63c8c082840b066a36e41bf859b088e35a44bd47a39df22bda300c433087624122cdc26f054104664398119106645842f94567820a3952286c54d0d723dfa19ec62d2055030e0618dc88233009c583833d0a9646ec19e8119004e13b42a584c914fe12fc67e856719f10cf60138119161507069508f350de5066e3668f08823317cc0cd80270a120fa408c88f517da2fc425e843706a207045c981450c0107064888b57120614245f683e917e20d4421b84bd0f461e941e083f7029a34d45408997246e40d40ba81050de61be431686591c3e367437181930522170c2de835f06ca0cf40e081ef09ce166c342852d0a1a1af2488c50917da0fa45f88351086e12f41e0843d0252367a481c43d0a821534203812916ad04660138119086e2c1208cc027033617cc2f688af0a120f041f489030232263c4d384ed097a2a3c093923b12212a3e21e8407208e24424d3cb9109da4ab24c7c50907d20f04094919f066a263c8a986990e12400a4c7cb9117de13b41b592731efd046628483c10b06263c27684bd02320c3481b850b1805046628484ed07d20462488c91119f9263e53f84ed206a3e143794911a42e33e2481c43d0a8215342038c4b066a24440948b5512062d62488c8f311ee240e2768437097a0dac8d948db9a8e0072248c4930922100a421c54d1efd20ce421819b804e2c3c01388db1066066c0ba8e4f1cf210f4585419b906605d4727883311b6009c4818b0b1066236c01385ed0a120f0421e8175087604ec4888b05097a1ebc31d86e10332066c293852f01720b9c285823b206e15c42c98f750df601746f180ed02be041493f491189da2c1a481cb0b0876142421e83c107d22bd44818105080e150472587090f5e2fb4276811892073954480ce511e4523ae186906504de3c9c81b46018af2180246dc02725962c3246ccecd0b7d21ce0138b0e9087009c4574833804e255a418c57915c920be17a8e7a8faf41ec62d47d588e214023e3c3dd079e2f22375c6b10df51b9e76484c323d91a7627283350d391ac672d8ea28d27152c7be46279d120ce438a45fb8c4629122d1c3d50c4d0d4e21681450af2130c903864b2496180437886f306a619847188d8d054e3f2485785a30bf519be21690828cb710b42a58f7f0ca71c14725464b886e4082232c46504d5191618e8f39032115760c38d4285c712fc537419f8cf6105c887402785c6067c013855c8bff0bbc0a28ebe8abb37fc578419f833e0b8c2a38027117604ec2ae85fe8c7f132466a45ff864219ec7398ea7165a142421e8b1907821eba2aec24b149d15461f5850889071af4375446d813a06421a4c2eb1cad0b8e0138962855301a405080f084bb05fc33741c58a96392a0cec0f70aa10506236801c8237159419f840a804f009c2a3408586da0f9c1cd4047820a4292013c19d004e02140ac8141050a046c02382bb12f2152c94e411b833a009c042844102820aec08d81c508c60f9412e817f05d637f44bf8c170fa909760e280850882118c1f28141004e067415d811b12f226343eb8f91131107160a08085033a0aec0e28141010a) (q (ReplayFast.packedGroup 6 0xbb46b78aac9b7b13646ea4da7886642426cfd0191c8e3a8a6c4c5e71ad22af26bac5b7004e273c2a5842d1aea2ab47158f8115562af47bf8eb5234d35d62a58d751c9536162db8aaf004e273c55984ed1b122adc2a58d850de6387c72585bb155a16647c08abc9b132acc2db8d891556367c2a0854d155204a494285f29b3f15e427690eb086e2ac26c4c5b7155e009c4e782bb1c562aa45568ec90a9a35d638486b91ae936162a58d75a54228f26b4c5e9157615d46ba8ab70a1235a41f28ab1156a12f47fd8cf70e2d35a62f48abb1aea2adc6b48ab309da25242828ab31aae200a6bac5e91576152c21682bd155635d44e791a119122ab26bac5751d121c5c35c858b097a2ac26b4c5090aa20fa455991071569355e0598ea49aab043c6fa47138d3e36c43894d538d8e387c544453f8afe14fa6a1c42b215d053e0c0814e89c7138c9194cf7886e4132678c437206133be1e3901499cb0f4480f4c8d8032446a615c43b1fe9305e21b902c8d570f1c3554c0fa40a116a595c0bb1655300e0bf8e311b6216946c24c019aae355428f8d5297fb12bc6f446e9810e1ba219cc3390cf1125611a8495045d2fee10d8c6a97f315542444bf18d8a1172200c40117e12fde85f81d30b950d3e1ee834e97eb0f8c73a4bf3886a41da5f8cfbf07392f6e2198f06979710cc8e48ff2895712ac2c3455d8aba156c24085610ab9117e1f1845e974b49443624527897a149a1cfc39d073e0db41f943bd86da0ef25ccc4fd0b952e5e35385be972b0bac6154b93a4062ecc2a98b42933b0bac4ce4a898b3e266e27785be932f0d04202483180e6115e26481e6808f10cc25e845707ba1b240238f4c8f570dbc101471381761c4a3d4c0611d151c4e80b8415074d14be27782470a5d17ee2a5858a893b364c22943c98176406a1b0c5531e123af42c6422187920d848ac4119893a04648b082210e250d4e844845884430d4c1608093174a12f41a98437023212748b0814d04420f044cd84590be21b242c185fb161604d456945fb886e10fc7308a8884432e9425e84c904410d4e24e811922c217ea1a7c3cf17dd046624e809302320d3c5d2843706a62fd422085e308c62fdc1e083e90aea2fc41a8850f23ce413a1a9cba5106212740498119172e2e4c22085e308c646f41e083e906a647045e54353893a2e4c2208ba50232178c23183c107d2024c5cb8831132e12f45cc901517f21ea45ca87ab06a52e668de84371732308c5fd4b97974a20c424e809302322e4c22085e308c60f041f48b9723ca2f2e9608c00972f2e5c80a82bb16b12e5e15d8b6097272e94418834f012617ec5ae91e517f92a0e0a58e8c932f10dc5348145150520c608c8093093a0d3c21f8ba510622fd42f1850917ee0f041f485750f5e2fc435187171fcd20c65d28093106217c428483c107d22c4480a8b0890630464049834f0bc62c321a7c34f08aa2e942fd809310622e4c5f98997026b04d46b34b93812611542fd8ba5069e20c47dd8b0a91eb130c2c9483188662d5c5ad83d3066e116436486b90d1e295c2618ea0869f2e94049834f106223d45c9483188662e941e9845901260d3c36486b9097a20c42c9434f893a2e943ac843f029a10cc2c18425069e12f422d86c907ba2a2621f8594950b143c8068e84948b10cc2a990b7254123f622c8e0125410d4e17d835291ef130c2d2871a91eb15e47ce48f3899233c22fdc093161a17ec8d68093148917ee24e82bb0bf523ae25f8f4a8e27024c58645fb81262b9224ecbcb1336024c08c85fb093a178c1f58509160a2c2c087813b0e2615d47bb8a448e27132454484bd00ca326461f91511a550ffe08783fe8bf717ec2f8470782763d022fdc093161a024c4cd8ba50bf61c1c71486c70d9218b435c84bd23521c4c5cb47078bf62e944cd80930e0d1c4e087902a8e0f160c2218175099212f43838a8717fa01940878c3f19321bdc69547079c52188c3638a850c5a3bea2fdc1190126266c24e8ba50592158c16385830bf6360c27e88ea8bf710ec09d81750bf62a1c03281630c3e36c49318f6c8d77002400c812c893b024c08c8713093a23d447983d5097a178c47e86bb11ee0fa428492a28d7715d421b84bd07aa0dac1a8850f0e0e3ec480386a309ca165c35c91f50b1512760498b070126266c3898bdb093a2c1409d86bb0876132454183d5097a0fa467946bb88763ddc35d9280977f10ec25f8f731d4d12764cd871317b604ec08c8093087a2e946018bf70aea3bc45df849d181e2d5a24ec43b021a12747914c03974a300c3894c0f8ac6312c6c184931b5d300e049813b17b610ec28483e9087a0d8c541ca89150615d420c4bdb8bc604625e5c093115d1c4e0498713115d2eb604180b4974f1504833471381262e9421d813b097a17ec5438bf51eee01941ea84130e252e960498b0488331c1c1a884190d452e7e6dc840a973b0d042054b918222154c8fe4b898ae2404a58ac3dd07ae2fb2545c49306992a061098cca9337024c4ab49999c4e25c6540831a92230f7421b8f4c9207160c475449d9bca3a4a049c49d01251d6622a85f08eaf101478a84068e3715d47aa4711815613f404245ff8072072a2c4c575239649f22aec27309f2172a115c2b7095e004a110c3dd19e506666ff8b828127088408c8199012645842f1844108c6) (ReplayFast.packedGroup 6 0x3ce425c811d0aae3e0c53f40e986ba03a461c5005841200d4801c29903950cee014833a9d5303dc8c34c6798ce318a666ca8119d133260598c628f8700c482c47b39996084465a409b8f86026c04e87b28f871f0c04b887098cf33a410a8cca841b333c631820d19953186630821b042a3322630cccd041a335a62fcc6118ce083c62f4625827610ec25e83e100c218947544eb78af23adc0d6463f8c7e3aa275bc13f24d119060878eb68c7b04fc88543a58c821c7431e86a50176143c1d2403d807a44827fac53b05012cf6807845120010f361a883cd074d16a659e8f4f169909ce2d4827287fb043c1fe4ba5974a38a2020c041027a05727f9c54b1c25266674b830f0b62108c4cc81a69fcf04348114fe5830a114a7ecc2d71fb13ed62238fb4831b043c0c64fc3879a3f0a7e7c45103453f367e6810502b53f267668df69f673b340c94fb185b60b840c3915e81cb052471e80e51d753ea673992749f230ebc28d4e8989323a227c4c1850b620c3c17045d58aea17527c2c1db22f649b27c1c59f02f20ba474f86770cf219ac31682d1042a06427afcf5f08b53626082928480ff01fc0584a83946a2a0a6c2c1bb03720b926bac9f3066e27e2693c0270fc5344e2cf85791d8e424438184111f652a0e54189fc957302240664a358a9a154c51a4ab798c2035c61b4ab5a47a079a4cec99d13b20ba44ed4a838a9627e23eac58308491bd60a586f487ff119c3ea435b87fe2042027c04f06b51a2e94592c9165913860a38a8287ff152c85641a1834248921d6c09315710d8e127831e868b12fc92040939562024c45184e115760d1455b843d06c50d1604988a3156212f421c854b0b1a1bcc6c683ff1291024e1a2809310050d168b0834481270eb45558d89155e1a2c2f18abd05e22ac41278093156e10b4370c4bd1b511a2e1d68aab08823624557846307822aec2f68d851aea009c73c8ab7139e2ac440187af1f02093c33d8aad05d20c621d6c4410d1639e41d68ab11006018c51e468b9b12361455d84e18bd213821d6c44108c60f0473c83e51562200c55a8437097a0d441b2868b0d1e38c437083ad1576178c2f48abd155e143c127852c875b16dc7fd8abd0bce0eb45578027139d341e68390c52186349a683cd091a26083c6834f75818a4552366c54b1c961b347614f73803a37249064f5580d205a482a471387a21c4a6ebcdd724793d4e0a490409d1b143c7468ffa9d0b1a7c7188e850826173a353c6a708b135e62cf8d78877b0f941de4999876a17821d6c44102aa160c188868d1bde118c21283ad1c9107762bd82f11331016602c81dc8ce3167c3384f4d88663d4a110c43106a208827a5c6ff0ead3d0637f923695672acc2c19163056d3cee909840b072a402a6a0c41f05663502166cce1059a332a6ebc2b31bad35060ef81e100ae109268bc0af00fe068a686c00d000a01ba653ccb5199e078c66142898512327468b828b1a190a266a08ca7051232b26a0c28d050e350279cc53104d53aa621c8ea89e630bec87f40e581ca06040d14f27829603040d14f178af6490a789c49720153c46126824b10153c1e007801501993b8e0028ee2952f2a6454b86ad15353c0e117818ba43e08e207dc0fb03153bb650488eb13953b8e04384949d7f272c27689c48833155420c4ebd8af2369a75ac575229d3a96219911c9d4315342bc8636838315340e04e018a9a18da1a9c43306a52e4e2198fb88c2b382c30a80de94bf17347508a5f086615c422d86c90d7231042c94b79886612f47478e010b15297e15e85e70bca297c5bd8b4308662de436486b911d6298a5bcce8f16cd297e2e68ea116f20af42f28f7d0a962e4c8d68a5e96f3052418481a508a2178421f8b789d432b742f38ae0828306d40a081d0891f123c0e84e6987320e7473485e10bd53a5621f812723e53a3675683a69d1702a407a4e89853e49126f0c041003e035c0334d69810e081a65cc0dd1871048e091928480db012c036800501992fee65c8bfa8c7f104420a83648b1310fc74a44e1955e28f412a91d7097e18fa049c5cd012617b46b484e11145024e55885e9155e14241e0843d0aea10dc25e858911461ebc38b857d155a16ac6f089cf01260bcc401824f1b5137860a481851bc2410422985d50752143c55a45898a120f0421e85750b121ebc4e787170afa2ab47158aab05e217542878ab507d241bc40144e1887a2ac41b1c3631479081627082049ceb1a7c71883a49caf18b470f8e569cc318ac3818e579caa392c42dc10510b5391e9028d6699ff0a6c9054cbf80ee027a65cccb919fe085c63f4cb9843a08646394bfb9a262fec67f4c8f997e323c1fc8cb89c4b37ac82a4e1b8af60aaa1e4c69f1b620f22705c3d908b9381e07d812c9bfb05247d4868c9adf0c5c08c4ab38b0617821d2c3a7074a104c7f24a85818a46ba346c1490351165608b8c5c883305e479842ef85de05140ba8ebe868b165455e8ab315620f5425e868d1146106455a83e90689106621b83d50aea46e41a88419155a2a1409b813b05ce35bc4e7468d95621104677846307d22ad22cac5950bc62aea2cacab309da37f455b8509087a0f041f48ab515620d441b58437097a1a3419a859518961c242a085c29bfb2acc2a591bb15610d165588ab30a120d1455b4de9849e3bf48464de185ce))) (q (q (ReplayFast.packedGroup 6 0x179c15e90ac97cb169c5f289e8891b1234245840297cb12e44ce8bff057a40fc2d685a70b62165c0ba902b1e5e041485b8be51c422eca5ffc5a70626267425c85ad1a0a2ffc61390b68973396425c90c3133a169c2d8810d1c5239dc363813b0c5a3b7450b4e598b4e3fb42f38b3089730c4c72c899d218612e42f390628973169c2d8845121ca18b476e8e290d9239cc25c900f1719430e2d388baa15b2f9c51b8e21176d418e2d38b309fdb0c4c72cc5a7161d304e1f1883693db001c037499d8b4e2b7a189c5a7133a2b7c2288c130626176c7cb431d85d238ea189c5b1133a0c744f6831706263382609c31d215927b64f692bf13dd0c76228900f063928d656e8ad10d262b6a18ec31d133a254218ecfed18260a8c4ce8597063a18b43368e1f1af207142de8a3502b2395462d819d81ee008c0ce8f38946b387c0e28027110227e472c8e5713f50c76609899d0cf20c5c4eb8119146a0c727f6c5b1133a2b42609c5b1133a304c4eb4a35849e20124ced0631fda11444ce900f21d616c451a90c3218a04142cb8ec6a1d73fb40138fed0b6243140828451133a403c51a859721d63b1e2a68ec70e1a1c246f186b9185543ae44290218a9a4082862c451133a403c51a8c95218a04342d890e790fe0bac45650c588a226748078fed004e2492861c86d05d6218285ec5a70be542ce21e8dda946b3fb4013899d146a3fb42a68451201e16c42cb8ec70e121ae495089be946b11444ce900f0b4e16c42d682eb216603f485b856b146a33b285bc43f1bb542ce1758451133a403c0a6858305ce169c18b90b3056d3ece0bc8fb31c9542ce8598ced0ad610fc6eb50b38a8228d485090af887e36ec201499d933a0b9c22881a5029242b618b82c2933b16c44ce433986724a6283ac5970c5a387c0c78f690b793fb62d885a716023fb417590638bb633827f6cfed0b4e27a27ffc22f21822aea7f6c451201e0c5c2ed81a502920b0a7acc3e506da3fb47c64f4194a20bec4dc4a8b80622a2a78bcdb91d12100a28bc46708d2145a1d9c3b308a53ba635c8e731eb13b8e007801501952dde5bb833716cd3ab612788129c2706148314d418a964ad206fc24701bd108e2118d4080fb01f47714dd58852384a217c43b21650ff621783fc9b8710f47a045cf844a370a2d9c5b30b9d009e2db80269b7f00bc67f422d845a452a046c08d25351ea66df84711ba90ca621b87a880030ca400045a3885a168a47ac42d1dd1236621b88f4906710ec83a469b828a3c5a2e7c57f10650f362e78ead079919d633a90188c2b0f6430a43838706111c22288d91e8d0e0e04c83831ffe1a6c224870b0b7d42ae0ba886e9a6b052469a80bca13b00ac81d508991a2043c4bb453f8b6614fa801c0392005421619183148bbf177c7c85083a346420a66cccd919af335c290852319f1335e66b851f19a9420e0d3818303fd41ee1f9839a82db43cc01c907b1c0e04cc0b68dbb19fe100a83dc03921e63e5c0964f8788d63e1a746c301018a43da66ed0f304fa337211ec23d1dfd0e9605d8e8d074a105482e40df812e037a839c4bf048214b2835c54b2201414e8cf829d18951a8e35187171c151ade2bc813f0d6d0a7e201829f0809413e92e812d081541365fd8a3c88130cbc005801b025a49742045041821a47f2709c10f1c2540d673184231d2d088602e82209e6f130479b4ddd9bba1b1a819c5c917f540c60c290ee8eb749643ad8ce6a05f16947f8502d86123e5a3adc4bd097e1d6a812c6791d3d408e83d8f6aa043395431a870f1c95407e2a58cfca0373cf43175017a3da392a80ac32f0016006c8cf8c4b0ac604b2225c59f06d6112a809c10f0d993dbe8cf90bf189533962de8e1f1edd182e1e88437097a0d44672409f8b3e316c72a85bf004601e404f860b22f93c2e21d8e9f1e1642ca7f9c5ab0665194e337854b0ca50cce0c28332999b10cc7f94673999a32d22fbc5f70ce5240648081948db70d4419b86daa01b44f420b8e76a00f38a40869032a00b0e440584ff995e646b45284e0da35a290a4adc4ed12b517ee21584bd0bf533966728f369a8710ac7068d42985b0a646ad822e81b303646164fe192b2256c19b895e9f5b3eb44498061148d3eb602f806311613e0e7d6854b1fc1180e22a85ea835f06bc25086029e4b130c38d4f1f8cca386a75bc53b04fd3aa625f83cf1d49399671488a29ca33adc33d4e0b86a20f2c28791111fb518fe03084bd07c23a4c37c86fb1b3a378c31f45578f5e1a8a139c55b04e509762d2825c8907120c2ab4a7f94fe382a712c3031e49385e0a2906b1c3537060ba8e6e8897112c86a4d87885a152c9564d81806639940974d57a23e42f2633cdc11c490f0e215833707860d4470b4bdb81aa355a540c1751b011a162a9868494ff361c7a342dd85ba0b92376c02d1ff11a1e2a990e68d0b3c2408b909c8ccf3dac30dce511d4d14c62b38406868f00ec1a344b9886a421a242c13f1e3d0cee0a28667054d08a60ed917703b211d400184dc836304445ed403da29200f40e54029950200a465a411d87223e8a014c0290412121c67140e9887e100a014c4e5150232d463380351996083c66784cd036208240e5918b04520a146738ced200a32541498cdb0a6203dc01483f9090a0ca4104832701d20cec34286870ca21af430d86ed1d52) (ReplayFast.packedGroup 6 0x25fc1e1898081a736fc67f80d301d930c668e820b1a3d30be7338f3a97973b2c466461b82ea04ec30d818c958b2b140f581e918652b1661781f518dd2afe6188c6d03da31d24e8c02b0169252e5268a5111262f2c4dc413388e616148e84019958a2b244a58abf1c862742004c009003204ca615c1171e12362c8974be5801e000c0994be3887e2f0a5bacb7514c907fe96c8ada834700ac84e8d16811707fc8d1808b03452f0e7cf8d5708052e567518b8a97132b4417b8ace8203001c0808dd09703005400380ae96eb390c4dd4b47980618aa24cc49920d12a1e0df89c89203043421d890094af119c7e84a358a2a3362519c5d71c0e433a506cabb048e209a4fcc29b22911b6618184c70db2160481b49e3860633824e3c061138527061928ce0933b2cf48b181a892af12f454947fb939a272c35689c68ecb0b6c7db82e08ec32a6c2768aa68ceb16ac5cc4671889e061c6e5839c8c770f8c1eb87fa8c7311ac0e846279482290c17b8a508c3f3d0452045fd857e01ca131c2631371143686a83d72051098e5218a410b6e065c31389430a1a37fc54382f504c637d433842638eca1d846ff8a870af20bd40bf859f028a19d42a1854912ae1bc430f862b0e0616fc80c86390c7619b43328d7905a2098c26682bf113a3f148d4810b18b60aac03c8043093f127c2fe49579b62460c338c2bf1139189e6cf8a408a1b189c28689568c4f189c49c8a6314a626ec52a817f0ce23a0c532467194a626ec6ff85e714ad189e4f1867114ce26fc49e8dff14e615342f391890c4e29f2338c671137a3b243818e3123fe29c42f38b9514d119c671189211c46153413081791d3a19c44e682e90bce27024abc95714c114364ce850d13c729ec4e590dd14dd1436219854d08b6303c364850d14cd26764dd8a551b3e294a4abca6d154a483c4e448f9a1aa1ebc38448e399de278a465cd3515f903be70f91cf15a100c622780a907ce03141cc803101dd231e75186cb0dc6092c89e87a3171238e2461cf5b1acd1cd678285928403080c83682010312114a2edcc6118bd17662b884131f4916b66258c47250915a61878e12810f021c06644b999a630f406e8c64869b000c1a643d988ce46021e9c3d307ba2c4a1e9c3d307b22032110c30923f503f625e90168037006c3b588c3003603f44ab88e30442179c3bc4221a2761cd200dc9570036088425c88e3092f2d1c76e422181fa179c00d88c3097228cc471401b81fa179c46188e30972255c00d8221092e232c2a5920521f5125e0bc8e290d8e18b477d8ada844323348098b74803703f42f38add1186088407e830912ae12e4471817908a2176400d90990bb5006e2d388c3003603f418484b911c616b4228844d0f7644a421981a5133a1a9c20f91090ad2125c46390fd073917660bc8a0d07c6109c22c86c70d9218b470f868f1ce6063c72588a9020a47dc56a4221918622a45e18b8101fa255c25c88e30b6217642f3822113f6404c4fc804713e508860bc844d0b2e04ec51a8add11f238242ed8b93031e06442a0841b01720414047840b077e2b54076833504422b625e1c5ad0b4e12e44ab88e302f2230c4eb88a9100a04ec51f805f2356393c7bd8e7315b6041436490b31c522b725d8d145159d2e0619380fc917f44cc65a4881887a440a166c2cd19b50cbe4409019117d006e00d800b065e413a5afc2f511552d6e0018ff69467433445c48f98c5a1b1c7518adc918712e44ab88e301fa23e45ad85e708a240b42d685a7057a28cc46190b6946728cc08b86cc94672ec45194b5b8972238c86688f8941b0f8c50648f98972255c47188f902f216b42d38ea30d261b1c316818f020a42dc56d4b3989923362353c3d70d4e435247cc8f901f9283622e90750d8d23e62f38adc9187041481047859512435404f478388523de22edd07521c9175e0028fd28b5f47e491f431398ce0ada07ec5a70b62255c25c88e302f20c4c2d685af08a2175c2ed88c311f21e143c18b5b216e10fc83a810501fa18e4363818f141a18d47cb870f13e2392c86a90190a822d5c59c89a5029a2e025adc5a711f72d7c96848f98b5a169c76491990e1a18cc72a8105216e2c2a461c9570972238c0bc83130b2e230c47c88fb168e063a47cc8c312ae12e447183130b5a169c76491990e1a18cc76e8e5511f2041485948c38bb6175c4ab84b911c605e418985ad0b5e169c2d888c30f0a1e0c7278b5b217a10f48599075020a03f4310818f085e18d459c870f1c9643542a08b57220626940a88b8189022d766f582b691f7043477088fa968f18d43878ec8941b3a8c5ae48e38972255c18985ad0b4e16c42cb8be3168e15342de870d0e1218cc35986b91e122f0c5f28a0d0b62114480785db17023e5c7ca88e297cb2d1c77a81751c42238a5f1c5b115a212e44ab85ad0b4e16c4228859717ca30ac81685e7142a15340ba85bd0e1a18cc3598f0917c6388678e90b698572f942d885970a9a16f438687091bc61ae4710810d185538862f388ec97cb165c770495792ae2f926ebc4330a9a1bac7bf4bff88b21b1c70f8ec892af254425c8957219a25825f2c5b112a9255e2f3831312ad20be0bf882e933b11440d290f3083e440a25cc5a712c6114425c899d205a3fb24cec5a717ca0c4c4ce84b917fe2c3a613cdd7056d2ffe2d385b10b2e)) (q (ReplayFast.packedGroup 6 0xba445646638f8e2f343e383cb17b9085647788e911ca1b6c473409f842a027a21cc3cb0871032608b81fe818f031c064801c8a23043476344cd88820c4459e868d09ae342a24fc0c100b50aae1d78e4884cb05e43d6410b8b4e144c28884f72556172a03cce97083e39e2021c579027e05e42cf8e9f05d23c2c33186770cf219ec085810704ca1984335862d1c3e1ae473982ab05a2316c72585bf23523f1402180790a92133424f47619d2e0614187903521ee107c73c83b48e9b0f84351868f0e991d3e25f91ab082e471a3a6c43b00c23b7a325ca891dee2e6a30acdc70c9517de89182308be700bc11745af813218521f8d15b07e112167398484870713b41ed83828abb113422782de88db05e423643d18a9a33921d2c3d1074914764cd90392329108e2118ce0879b143c1e64423864a333a1bcc99b1d9a21ba185c575097a16ba0bbc5750c7d039e6b2845e803f007c22a8b1f02ee108c1bc874d0be62c2c2fb80e70aba3d9a073c5a70596039c40883e3118e292a073c4fd0b4e40041888149015638f480781a90a3a113c1cd839d01ce0c2a322c097048619123a6c01f15da0c742118b0a86f3007c2118b0b06f2279230ec68b19d917de5978f4d1615108e0bb801f084617dc15e8149061206a42f2861d219a0afc52f461d976646b455045f7803e05dc15e8ea30d8a36c42fb8aec8847007c0bb861d057a108c5da461d857a187234ac47b003918763698aec86171874119417782ee22dc71486d10d020c2c585417782ee007c45b913b05722b6a0cec6c50d8e19ac3168e1f033917de80c89e489bf02b4900401f803e137a2aecea30da21a045cd44df96163a8c368868106173c84525401f803e0af40bbcaed235a292a00fc95f15fa1d8445b869508aa007c0bb81551c6e0c2c52e85ef05fb09bc2d88ab282ef2c2c4f280271659007e34a8e2b0b561d8445b869508aa2c7c00f8e290d8a36c42f892af061a41943008e4d02e6137c4f2813b0eb604642ae88110a264174593401f8ec222dc34a82a302621d642e6830d15b638a43648e730d8e18b421a810d192e06540af8f5f1e46063c17e801f027204f43a7874d02ee17da551d1ab082e44f254cc3cf1ce92a36363845a94bb2cb456d928b200d1d8645b86950ec238ac57e4761857227948748ada8def028c7a4469595da22dc71486c90d7210d44758a4a8c8f0e4411c461985e210d473545a18b4207a43239164884746b4551429f87823a920cec1791af2392c72a8c5b1e5a067207bc0f70c3103ae21e855101d60a7c68e40eb864e03aa0bec17d09e22a620bec4f302f90a7630f8ce081d703ac28483e90782179c2a885e9087a0a7487e84230dae14145fd8695057248f236bc2390dae08ba211c43d053a1bfc87e84c90aa217a40f38c6f084608e436bc4912441108e282904c853b154491b87610dae14241f485e908460a7490c86f6853b154491b829d0ec128ce8c68bfa8847154491b87610dae15942118ff700e1108e28483e90bce119c3b08565099203ac21e8423147d275618280bc8ec310f428483e90bce15442d6846708d214542488b38853f36e414f46f7a07a28ca34acac115922aec34a8ac28daf10f428485e70eb617a42a882bf1a2e332c6058ab901d60fa468e8327057a318436b8b7f16de13b461146d798162ae436b89fd16da2d9c5b88f3116851b5e21e8d1d0a120f0436b91071ff62d8c3d787168daf29745b584ed183d16be67b86a28847079c2118c67056a311a075c551050a1b5c2d780eb0bd2302c55c850907d20f0437b817d1a991bde2a68599087a1a542dd87090d721ebc9508a8c8daf03ac2d785510a120fa4276817d09da15342cc858d0de238c47f88c0702c310dc7b840eb8b5e15442f48285157214241f483c10bce10f42a680eb09da2b2c6108c0d1a3a1d8495086f91b3a10e468f890e81d710f428485510bce17a41428ab9156a0c9c2d7854d1a2e1d6c68e8c591b8603ac37f86d7020a017415e8d2b04722fec37b88a713aa15c40b04c59887a15441428d1d0bce17a455c8c0b064e307c9498a94956b179c21e8551050a34742f48c0b1a2e2ae43ad850907d20c9c1628ccb18c2308c55a87609847307c54a8a9f242a29c44e68437097a308a60fc4bf1a7a31640f78d1a959713bc2768aca981710f4823848d0b591a862cc8e2d1cda1c5234ac50f0b3213b41b58e850d2a1c0c35044398872019479b45af8a120fa42f385510bd216bc6128c0b183e15d435186b911b22a622d7c5e90aa2179c28483e9050a2ae426485af04a2146c66c45af9aae024c2f48551050a16bc55c83271b1649fc5fd4d8b9cce2fea2d7c50907d210f46dc911f0b5e467c62584790a6e28ca6abc50907d2179c2f48d57154e2a746778a929aaf10f42a882851a3a13242f48ab9097e347c04984f1037e346a68fc4c90a1210f4128823901d60af455a4d1da23e3c5c9058b9e9a2f11bc93385ac99970c8c69a4c758b4a49348174ab9887a485c24885ac8a7b11040a481708767015422983b3157109f613f827d0a7a3f92637d0c1045e28f2636c1bb036a0a22632c4351ebd318621f816b1e95317e87e8bac988f14d42c34c3d82de3d52619d17722de03b20f0c1e113a3000c00680b49303106c20e84b492ff332c1058cce84eb09d46e2497d810227421e1c97d12f6) (ReplayFast.packedGroup 6 0xcce2848371087a39e41f48329004e0f040918a131422283c2b2833286e32664194c011087a0c5c0aa85ed0a321f52172c037200908a617d8e1683cb113c6d641b7887e2e9208ec037023906b609f81ac82db0a640b6419986ee2f6a0abc3e1065103f621d86b6808706dc1144011862e0044021811913d200440918317008604642848551078210f40ab8a0101fa280a0abc1e50022048c18b8043023214241f48551078215e40ab82e91a2606642c48da10a82405a0cccab9181627d42658e9882af0664508837f142503f647c8a048087004409189071a4e37fc3f687e50e3e1c84174804302ae23fc3d287dc802310f418b81e502923a5400885510eae04a41604011920e20540f28683062e17b40088123120e0b94415882d1032153407e42e585ca20f440f82e91a250b962bc84371012424440241e583ca0b945788123186e2c02172c8bb03cb079409185090aa20f0421e82e506e22b8c57388f915d10dc62848551078210f461b863d0c5e1a6438486ef15f10b9621e82e511a6235c47c88d485cb15e466088e70bba23920f2c123120e332c091890703ca10f440388b70c7a3d720f2c7bf19821ef2091cab705ca048c15d814d1c56142421e83170aa20fa408c84db1e2e2ae46058da10bda160c9578d0b176a12b40278d1118ae353469281e51d7d055e3e480270f69048e1728e2b0a120c5c55b855107d204642f692af0a16048c5158a25078e28ba091c2e51c562adc2a8850907d20c5c08c85ed255e142c4d2830d0b621d6c1e0843d06e202343008bdd0312055c37290cb02461bfc87e854101da08ec19086770cf219ec34f8e1f0d72170c2de8d6b088a104c1d084ed14510dc655c8c0b06e126964448887078e222a1b8c37109da33e44d28d9a956f241c55b88149333241c4cc42e5862e338c1728c47023227a2623c907188d338e1728027186b13246d08ce696bb000c0ec4ab7920e0b944ccc0270fbd23fe2a0854d0b121f821bfce9306d60dfc37945dd91fe4a0a199c62f0d321c2437742e5862e0b947c085ec85cb0c5c17289990bd90b96284843d17ae0fac2f6833305c9036661a8ab701b60362172c5b1030a38ac74b830f034e35740a9808705c9137621e82390462020436f4011825210f40a4853d1d2a01bc00886f50096177426e42ab967a403c188842503060aac0d449a58a22132a483c0d5062e093c24ec25b199d0dc64fa851111110b7604186de80eb10ec0ba8ed705e615046c4807482a310f488288810a7e26940c3815105b90cfe21b89068627467c9428313067e41141b842dd85ba16145ae437183120dc424e4313887a4a1485989970afe14e4372831299971f2441b8c37108d2e9e1798a8f06363704082867b08224a1435c8ba69983395c8124c67887a37ea62cc2ef15e1311e3f68dff106d159e42385670fd906660cc8a0e9847212441e8c23108130de21e8c368acf4b1495486790a8218b42b3928491ff13b447f4c378c7a19ec74f4c27897e3c8433d885b8d72429442d858c984715943514c219f3e3dba199c30f030a16c41998ed9159523fe3168e1f239a16fc2a08d891e1d159621e83cb0f5d155e2c685250b850f1e1e3843d0aae23fa288c54d0a2204342248fa722261bcc354408d88a60234170438b871e312a1b7c5ab0ac613d41c58c4a866706142d8845306de0dc41878d85066610f460f8faf003a06ac02a8d991cbe15944d24999830a2662262c48d0989307e0958996980f0f2c1d343579db20d5c6e44bdd84de0c342c1869780b20ada28cc31102aa2cf426b81a889b710f47a58f18846743f488f8232876f3bf47144127887e342c6908583029a297418884ad07560aec34b84db0a320edc1ab8d771b2236d409384068d2f053461345f989ee13d21bfc4ed0d2e387c1bf85f923992f361278816976b05ec63342dd9b260b742404a3598960fa41f585ad20b23e8c233846914692ece33a8ad6974b049c4cb4b3985b6436c1704a8da4d605d409d8e6e950340ac540862d08222a32565cf071aed25c61c18b6e8cc32ce445d461980e630e226dcde709b50f161e28bb321c1168671486c91ce61b147188661086a15ec178813f0c323c0470d8e2f174a0a9c0b181070b410ec60b983b0881f25c4713831b082e103c78644d58922135234ac1491c7a06142d58acb1e4e114c34a83749767407422e4b39a2762b7a377d1cd0a8213b42df91d31e1e0cd43774b2f96a6392c5bf4b2d871e08e2092c11f1ea60614060909f02492c9e0608125829238f43ad8124872f0f941cb4b1f9c560b0a092cebb003a049429e4b0b83fa08c257ece1911552b6e1788aee90ab027442a4acb818a3d4a308c825106a3a7442244c1862e0bc48ba89d886f70dec7e3442b8af635ea1b3cd7513e903861ed842b00c6130419b80e10c220d9a322c645012501662128deb00b12b0e1788fa920212b0608b9088956b0fac6d2455b85e222aa0e1c1570dca37240e140d18af63c6c0a280d084ef156c13b4aa182aa0c442c18295056d0bf618882fc8d7b1af43044a8987ca3e3217ec15505fa38da1fccc9519c60fe46764a5d8b060c4485e85e083db330466a81ed186d00ae0158d0d0161292e007814720a92796118925f046903261fb80c892bf092c4dc46918fda1a443f048b785d220223e3cecd0b851eb608b90f08db7))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc2ea400186e601e40e28027033e2cd400084cd02b500060008027024610b45808af1149e085617488eb1b463cca0e2c001004e048c45d8b0116323dac25e901a8003000403cc317023201e20adc2bb13f900064d880270002205401389e90b621d8203cc001102a009e0138078823f067c45440798246152c000842d033e004408f807902b60854266825f22c209940e2870d0d660aec1b383fa84cb0aec4f7425f8246000408f807902b6085426687de842b048c000811f00f2056c320825f10fe160c320854b085a05541888a8507561d6c8078b3d035202f4227850b0a3202e4212846104ca08540e287030e1a1c2434f86b30d7222c46a085fb1216104c603426581520e6434e839a84bf19043dc415b85d6056c12f854b15c6405c25f84bd14d5097e8b085791b0e194c2768af882b7201c2bc8653101101e608f81230c82152c000819f00f204e47c082bb0fc245844fa89bb239a1c1495041399c5621fa03cc64100f23e0409c916102b6152c50291cd0e121ae495089bc82b7361c27689e08273190403c8f810fbd01e63dc887f0a9610b403c88ab1efe1bcc70f91cd1165047e0008123033e047c09c815b04be45845928123033e099438686b31a820aec5b442658a960aec597425f857620a209cc19f062e0aac18a81390af2194c58141399072282c5a287931bfa43cc593411f8246152c000842d033e04e408f815b84be048a08fc11f1efe1bf4340831b13d60b9c6f84139833e04e471582bb13fd04e60918e2b04c9047e41c8a0b168a1e4c7a9811f164d0006127815b0272048c0cf8c590efa2b7c00082bb11750c6627787c72155056e0138139824626c409c89e9049e056c266842d15e215e439a84bd16310a3e25f8a7a82b722ec3be8000827b043c09e41399362048c127815b0a9604e414789b88273152c00892d10576093c7c0854b085a04e418c8ae282b7190443f815b0633152c2cf833882b719040ad88ac85d71904455865b1159056e0c2900f049e10b42a581390c8222aa09cc579027104f670784171dd504e6782858e8003043c2168f430642105c09c813d0cf219ec775862d1b1a39cc79e854f032a0ff40ad835d00010aae32090a90ca623c2132c8910c8228ea12fc6411179067e008819f03bb4b3c2dc419f802207742dc8361097a12fc0cf85e31529067e00885b91e121abc3848361097e10b40cf828504be099434891611396473c4e24265850a0c5c2f684cd0581097e14280110ad616e42a98117026232b20eec01100e9067e00885b9253219747844123802216e203ac575009f3fa42dc401180222e9c0cf80110246013c76080750fca2844507817b19de284a03ac0111d82013c03a81491d2a48dc0828a8f05ce20243ad87731a69067e00881230b9a013c03a8ec122c210f45eb8c2282470044760804f02462bda008c0110bc60c5c12f8119009e0774429884905d64b140cf8dc084bf097c00882ab04ca01d4008843d0292178c2848e95078248dc090836f150a1cc442987330f5e031c33d868d05ce2f3418c436f80ea14241e080110bc6052474a843d07de2c6c3ad87af0cf61dfc52880bd04964b0a155c25f002201d48b085e3102d013e1558ba7009e30d21b4c98f147d0ca6287852d0dba0c7e34f8e311c150aae12f80110bc60c5c02782650232205a132c5e313d5097e00885e303bb048c58d4089862e0b02027c0110b5601d421e8ff3029206147158df11ea63e0474a84530a120b9c05c85df034202241b483c1009e097c1ba83b3070a0e1c2128405080604142a08559094a15c466c823b063e4a7c33b840d086e1a7c1d18a8f1829013e238847b08f2161c2128055009e236a03ac32904ca3b0403a81dd13b60ca413292d5002221cc09581050ac6405415585ad08de0dbc05e82e7081d0dbe0ee832904ca3b042ba83708557077419482651d8215d42a8837083bb0f1c21e801125aa158c2018d8309260ca413280750aea21cc08290151b5e19d40498b9b081e077433d82e70d721804749836f14050996194801104ca178c1558ef9184e2732155c01106fe178c581426586fe4b540088873025604142b19015087a178c22582651b5e142423783c1146a02f411d82e7063e19e433d862d0f5e39545e8426580224b542f1844b164a0dfc194843d0ac6100c19a8873020a09944248e550c5a19e4155426581320f6c13283810de618843a78a7c889700442f18551102e00442f18329184e048c54a437fa5aa0044439812b087a158c2018d8320b20f1c00892d50bc60ca443981050ac619d41bf80930cf62e6a194c44b09b60ca227cd1db1bf222b226dcec11159112e1948ba710fe0f1e00892d50ac6360c21e840310e604ac1e3905886df09cc439812b0ac610f46c1836f09f206246e4858506b248d21e3c18506dd0e8631f880486ff10ec739885b1e4612f45134371901218fc57b43338d4622d2194c0110bc622f2155cbcd0641048e1f08c6680230c5c0088329055617b40918119099a27a2091c3170bda0aac00883290246241c266856685570ca400883170bda0aac08c89e90b0610f40aa851908490aae0088317120e048c28483290bda160c21e87c9108e3be43f6815505550ca60138509078210f4194837107d239e419981791cae1bcc1bf8a1f089628821bfc4bd0f5e163431785410a61) (q (ReplayFast.packedGroup 6 0x9c21d8001042a04ec7568f44827b0224008802704be195409e8ea30d8e1b24316826d0496290c7b58e550b7204144888a4684db3bfc09ec00104da02240008317024a297428580110b4e097c32a8027055616e409e85411732009c0878001064219e433e862d1b1a1b8c7b5819507fa0dec5ea42ab8112000418b812514ba004412f85a709ea139428583210cfa1b8c67d85288553056416442659d461b1c3168e87004d097e013815925a9093e581913b15c1091657f8ec1166508f601381ad8a82158c6ea85b8821704fc728831a8113009c0ac8317058d009e0448027057608f2044c10b1d461b146d880891ae206b211ec23d02160224122843306922b4211ec011048a0224127810b1d461b2c37186c90d720da457092af0a1628fc3d1823d25420f5c7b38541176509160448175004e042c75186d10d021b1c31692cf0642422c0c8823b020a023c00885b9087e3ac42028dbb0b92091411c8f668113042c75186d10d020c84044895e849f042c127908b020a042c75186c51b6235c43648acf259e2bb44888ae6849f02244ec8089021607e675186c90d7215e474889de81f703ec229410b821607e46b780011025085600089e683f3000404489e68217000406a831725621272044c10b0111075625f836082b73b442dc412b812e2152093d059047102260138089025604946f4815b05760524188801b024e06a487980c5038b3fd455941279d461b1c6c68001062e201478481271021056e013815b063a06b633f8a4082b737a40ad880905762b443b9875b1d461b1c6c68e3b1e120b9c465415b9c1a2b8a095c0271f020492044c02700020c5c0448e2b0256049c2dc82bb201e05cc7688adc81130004577802702b600042bc808900223ca457f8e9f0cf61ae42dc842d19f6164a0cfc6b91d262c5a0adc02700023e04599412b80022cca092c00122d1048e7f48adc823f19542f74027804e000445c823d1125009e4518027021700042e6916881c3143c54c4027823e0384013810b1ade21fa085d1db0866439c7354027823e22f400880270b0603840aa8001062e297409283110756169c45482730eb6042c45a83cf0245049675186c71b1a18b43648f090b7222b472a8105122222c2013c027023f22f42d88001023e35bc45c87b907c6048e4638892823f21fc71580e101cb22ac8d68892804f009c070c0011171009e75186d10d02009a024c12b1739009e18d86db115500462a38001862e000408c80010246263c17980110b72355402480270576224a013c123000200442dc8027131e2902024c1230002263c0cf8a3e804f0bcc0ba842b0d3639c417784cf0a660122000c001088206b401380e122c2118c1f489df11c62782070c0e1035a009c4ef40e181ca00040d680270aea3a4c37e86810fbe0d8c15d84c0800306b401380011d82276a000c1ad004e277c0d681d5000200442dc81ad004e21fc08785a313c1000600080e50b5606b401380e112be05da072c1ad004e056a070c0110b7206b40138001173213f42a085611eb204f444540278022009c22084630b72047c0708a850eb64584072812502f216942be82ed0e2a19b430b82d505a20cb4268807b0afa1c7434087170d720bb421685750b26419c8db84bb096e0712092c3c117922f1c1b592bb14e9039621684bd1eae458454285751d261ae4351879517a603942d181050a79038608f80110b72038409241c58a8a19340fc4125885a20242d282ed0ff21c6a070c24f1bf2047c57b824f1bf2047c00880270b72110423183c104522bec5eb8af901c2290a08fc001004e0c5c715811f024a0b0208fc1c5023e20320e2c11f004e37c417380110b7210b418b84bd1b523c443f8411f804e3d4c05c8df105ce00442dc842d049e08543708001049e15d41b1929f0cfa150430986751ae62c4a013c11f1d822bdc0e2811f002216e40cf8e2b004e2b9a0e2c11f116105de1e58228823f047c54280110b7205dc76081c5097a3cf43518afa838b00442dc8177027a1504087811f150a000425e85a3038a3cf404986a30cea2c720bbc11f150a15d474986b90665047e00885b90aea000408f810f1d8204f42a0817704be12f40e28e930b463cf404986f3107e1a8c6c684fd173221041fe844d072d097e0bb811f002216e400081d5027a150408786750b46203a0bbc177023d08a625e8328842b024c32283b9089248bc33b41c58aea071208fc4f9023e000432a80110b7210b48ed855b0dc1047e08f8575033e0e820eac575012607167498da3173506b6000819f0022048c2dc842d035a11048b084630bc60f041f48b25038a27fc5138a31097a0cdc1a8835f1b3a0aec37c89cd11d6282a0e2c0010bc600442dc842d033e07145b48125152a2f4415d821517450716008800122c206bc2dc85e311e62c92092c5ab024906be7e083470a7906b60d685e3000106b64f58001035a178c00885b9117a3dac333862f082e443c58d41ad8002178c0918a85002216e40d681af11e22f445f084bd0d560f2c5ec83eb24ed06be00083170caa0b1a0d6c19f062e2c7c5a941238002178c091415b833e275a091cbcd062e1272068cf8709490126215822909423acc35c8575085a163c2c980d10a9e07ac1958049035e19240ea4079855203ca013cec1085a15d41788ac3202206b430387170dfa) (ReplayFast.packedGroup 6 0x65e0cb8ae0852345840758b6f0b7247a45b441978bda22f40cb82d5057a16e414882e922c216e408b8ec3085a363435786f30e12210c8e78baa85d342d47f442d581d6205a0cbc02702ea056c01381971816339c16a84bd18350b561c184bd1819065e2208bd701aa065c0678b2b19150b0625e8cf085570d5c21241bd98063982013c1bd055617a456e81bd055617a44f38027037a0aac2f482c1021a38ac182832721e60b544098f7516662bfc5268b29087615d425f90b9205d0b560ac8c95199e04b4019802d1972318a07fc5ab0602061416f8e7d21da107c07f910285570aa4013424b8a1e2c22122c00115e906f60138245037a2b740138245037a144459841bd837a0b544fe89ff055603ac3f085750b3210ec0ac89f300c2132c67283830e9a0f842a089f513ee4a141f2824a85ab06f428889e8837b06f416a8ade829f19042dc40cd81d64a1444085d716b603340a742d5858239140b986051c8a05cc18290f31c5605540de8159110215046da843d15c237dc3868633031e0414859857f0d2d0aae86985b8837b14440de429190be431c7f482aa837b0b04722817302b62cd4160830521e605540d48e2b02b2220490c8d690a82043421d90670de618b432c81950522023c0de83271ffd0b060ac82c4855703ac2dc426f8af2013a136c5b90262412a132c51b19d5092e3768c54848b009c0fb8243832600045b085111809064e0008fdf161d009e0138193048609144f382bd15ba2ccc12591a115fd092e74e8aee848b009c0c9810a8487009c45c81938326090a114c4bd086e0f842ba83cd0d460d44114868f01b60d920c9c5e90002277412281930b7217a4125425f8aa6068625e85908327068412281491d2a11042f480010eb61dd457a817904be2c245428bd710162c1c91b8099020a04840c980c70c561a34718925484bf40bc38b87190d1e1a943718b050a1e33bc3058b0722c2202a0d0c5e9000209140d085b9049715d40008fe915a506866f8844108c63d4c2d583c10bd2068458287af0d462c22122c5e9023d090e2f48010804f009c1d642378f2e1e343d88e9d0f0d08ce6e48764833f10dc25e83d081bb0b8c1b0402781ba17ac0cf802683ef0004569419f857a17b2013c8a9004e004443f8e4502aa0c140c181810352067c45d854d1bee1c0c3868e310d663c242dc843d081214244408c8d2432081c456902f064e22d41f280c7157208ca0cfc91f11e2153476487090d7204e695088a0804f04e415e8e2b004d037606e819f15de2ccc56e8e9d15fd067e0cf80dd117246844f3419f81ba042e0008b0c81bb03740cf810b04560524220833103ee2b3c578854d1bee1c2435c92a1148107de1218b8915be166475c8fab0a82152c38a85b90c5a19b470f9285189616fc08284e515a205e4168819303ee023c6dd8236848715d40a48e9d1fd216e42848e9507822c0474e81490a9a3ae46fb82e70e061a3487987730ba6031c57d422b95e608565708b350af22c0c84884371635067e06e88bd024b0494455413d8a9a3ae2092c8a91d3a22b208fc0011621037606e85ed01d615ac2dc8ced0aa62a0c2a591a1119d03762f680dd0217275c4f489eb1ee210dc4ef40dd860206148d090311cfa43cc20f81530eca021c5eb8089917622cc1c187b8804f00044ee4011915e00060138317021604ec0ba808900023a8c36386c90da204643168e730d0206446f6832101ba2e6c40140018002009c085813b02ea39bc93081250022047c0448902802300440008027062e042c09d8175011210ec08c8e6f05e62f14566885d012e090c30d89011e8616e45be81050ac6360c79d8c62823f00040138a8d0217047c75186d10d02042c044819e823f0854085c13d02163a8c36886811736047c75186c70c5a1b240448027155a3dac72a85b9020a2444558411f9d461b443408b9b1d461b2473986b90112009c08f82fd155646a47e283b703ea28f208fc2cb050a02240138001062e2af42d0811f1555042e09e82850112009c000831702160914115877b0eee2bfc1258aef04be16dc3808a5d0642142c33c867b0cfa18b435c86e31ed62c5c74984bd0aee15cc294858d09d613a4241425f800209141158aff0c962cc2125c00115fe009c74f867b0d724a3458b4245821602240c285b1047b3e2483684528217042c00082448217000418b811f0596009c0008aef16662b6c085422b81120eb209ec089024a04f475186d10d02067a09ec22b1d461b443408b9b027908ae01380911c76099409b82e702e606920cfcb9b139d04f60448aa8824b0224013843b00022b7438083211e8a19ec20b819e8113097c013843b027a0d2470285b9024a02240238af6827b097c75186d10d020c8409e895e811302242c1824b0022097c11e8273004e09bc9579065061a0b6c7b081fd09f608942cd81051cee04dc115425f804e097c00083170232204c3128b1684bf04f410a424b862e04f412f824b0232275a125c25f04963a8c3648e73004e09b409d8ded100a018456a426d84be04f44eb425f84963a8c36886810d8e18b4362869f011204942c180110b4e009c09e809121d238ec086913b04ca47f4190841505ce31940ca8173088e150411d85e100ba037404787df167e49940768a130cea0ed2125c00115ba000418b813d049604644f3424b827a))) (q (q (ReplayFast.packedGroup 6 0x308407580cd01661414092819b0fda28ac27881988337166427781990aea067c3f34199812e31fa092c20923422fec638832521050336075844104122f5c09280cd032f28345b3817716e10336092844117ae14241e080eb019a048609087e0824b11045eb8125032e28941858a2e832f11045eb91a1057a064c1858baf1d3a2f7a0c9cba11d3a2f3a092c0eb0a120f042208bd70b32266c3818e31019a04847f887e8824316644cd870b0dc61474297850f097a2882066c509078216644cd87030292174c15e91a11c6211045eb9156816b02d4066411f8412141408b8919195e046627784f1121903362dc82d5119e23142cc85750a9610b425e8ce4816b03ac05a82090a0a02cc43f82091842033463883051c5605548d181a8816b03ac21e80b5119e1eec2cc8bd7118a08a446440b581d610f405a87c90a9a37dc5eb87030f820c7c3e240cd9aba049418085b4816b025c1048c21087a03ac43f8bd7019a411490c90471f7e145466c8c630ce643f46cb40998112009c05a8099023204841048cc88133026400081dd15a502662a885ed087a000404c8bd7023d026621e8209012e14246318391013244e20bdc175027b3f8c315886e81bf15347e490aa816b022401380010022110405a84630b720f0406f813d13e2286c08b842d0aa6027461584f11f6904f601380890022037c05a8441027a118c000817b07d2092c132417b8b7208240598121000206bc63d817b0b2a154c6418259217e40ca0bdcb57066e2d52090c0010241037e22080b5041200048b08bd701be05240bd8b81034644c429e417ba2c211045eb8001023e025c104824704b231ca09ec0b5000223ea090c097013a213205ac4410412000461085ed027a45843ad817b01be052471e8e950496146c05a875702421a540458d1519020844696413d827a08240598441184209640a8cbfb218212446db413d888208240008bd7023e091c12c824b0a3634da08fc84f0616212a06fca1d06162862044c02701122ccc08f813d0bd2037c0a88b7f0522495c18c882882a317a406f856b0b7205d408b8553032630ac0a8885f22c230920c9c20901aa025c64d8c69170244c206fc5e9088205d407585090782037c5bf8829215625c41bc862b17ae11141e48b7281bf03ac2f4819301be217c2a684890e121ae4950880081bf14241e08209032e02ec61483e5184a14142788198817705d405d80df0c1e18b4437419781d608240cb80b30a0a190a0cbc50909de0c6467485410715064e07585e9012e217c2a6848910a61c2421b86b910860af441c413d823e17a4468811f123e153409e81510b7104f607583190f9502662e28c4a811302245be88d113fe00045b091a1057a2d142f482148113009c5998089023e02642dc813d0bd205445f582bd0d0e2eea0a8c19b17f104f608b88f10d9a17a448f40998112047c04c82bd0bd208aa04cc11f01d610f4044820911e21f2c2f48097123e15347648fb30e16041432784ef048e4a146ed821f243214e41438fbf1a7d022608f88bd234227aa013c3ad027a009c044819302a22b7404c85e915bd026604c81971be62b420cbc13b02ea041408785b901d606f4942881b0a8237dc381870d1b6238c43198fbd20ba3f747a380b9169a142c1de8b4a813305d4741859902b202640c78df50c6a0b9c3878df70b7e16dc567868b038613b456b409982ea3a0c2db8159020a043c2dc80eb250a15046fb87030e1a36c431990d703220b9c56788050386026456b419395c205460138ef5011104f60138089023e04f4085800115a6054438385b882a3043409d81590002064c6fa82e70aea3b542a0815105f22bd20a8c881000e10f420190150b5618040a890590b9504f604481590585024e308885c8113024c0138089027a0af4599814da4620ba209ec0891171024e0858089804e02242f4813d023e00040088093029a065c08c881c832f05d40008119107647fc2d282f90e2a19b416791ff0e2e1ae438a862d02ea3bc479686a8829b053412d817500022fb40cb8bbc84b7000421b84bd24962bd20a6c441029a2f5c2ba80011782300c3788e9317dd05362ba80010a1e1b3c38986f11d262ef2049c1f7012605d4177815b04b6053474a844108c616cc00085ab02321cb4397884d05ba212c1f784bd06aa13dc26285cb18fa353478a837d1a91096e2d9814d0002458427e875b0cea1cb42a0855f0aea212c21b84bd0b161ae4351825b109d0bbe0ba815b01aa16ac0a684410002118c17782dd18c60264178835517da131432f42f181aa0fba177c09309fa19d45eb8ce90abe129c673851f04c9096e544835524be120412d8b0a827b047c000813d0aea3a4c3788fe315c9065e5a38f46827b00045824089804e17b40cb8089027a15ac30e42ed8b3215d4216854b1882339209ec027027a0af457882eb85f60ba61918ce0827b04f4013427b8aea067a09ec2bd01d609ec40382fb027a201213dc50902ea38641d2863115d20f945754089915217b4451808904f60b562dc856b0262045c48c8cac8557045c356427b81d61ee2044c8bb02ea3b442dc81bd115a05d476885b905aa0bfc0ba81c301aa02220e1c43d191a10240a885411bee1c34319818f020a42cc4cb85370a6a09ec18981c305550b560ba8afd11be3acc7f1869b0d7218ac796833f1efd) (ReplayFast.packedGroup 6 0x19ac30b81150212415c1688d7900f63ce40a186c283df37bc00e401f9ed6007a0eecd5308b5068e19681a2834f41e47254157834e06a420f83b081fb13cc2e040218b3a0082033c43308b61b14024cdb102ad01162a0854b009216e2010d1ad23524a347e2842f01fa12dc01080450d7a019a0e9cb971d45055e80c8af080c30f8403086b90d1e39cc7e68156838715e47f441bd92da25d48f4896a835f17a44d541a38b3e05e434441a19fc20fea0cfc5752161024e049908080cb01946a1419b8b4a066617b8ed2832f36cc87b4195a08623aa0c9c13b02ea043c7298ea682f70fac7454177800225620b4c54b085a3b3a0b2c13b086a3ee2064c1ff019204444334161a4261402059d15d0165056e26c86bf0b560802026c04d02d20af40b7925a823304640a8cd09189e07cc69940d781ae30e20a6c0db199d035e63180d71915040e0818eba827b07340e58469214502de7d680b70f7104ae0ed81d908ce000c0e7412583b2076c006918e82430034002807081b7322c06d8c38823f08646a64119821631140fa8d10821707c40f78c5681ff32d410c8ce8818705ac69540bb8926402a059cc0918220f5460e40638166221c031887a816f203403287f08167017c4e3409989b2138c05b82068127152c8f6404f88d611e4280402780ea009c56e85e903ed009e013804f00ea030c04980ff02b204c410480990b8e17240598c2f00660e3470384528167024c0138209009e01d406180ff0132074c0ac85d70111026e0968e07244d026603a804f02b2175c01382090166399c0198e0701322fdc2d58f93005300a467440998412341c3d5809b08a5024e013804f00ea030c08680990216328408685b9012602ea085c04f00ea030c07f4099841203fc65080990412086410d8c9d18ba3e7c24c840a81ff0c9c2f840c38bd20aa205dc2091956086410d820f193a165464f8035093202046c18f92816b085c65a40b38412176c5fd8bf7013716ac1024099995617242058f3b1f3e317410b8c9c812717242a98cac80eb009c02780750bd502260b290c080eb056403a808901d6024a044c1590112024e09885b9021e3252044c20902b202242eb8feb184210f41048cb518c608743d98ce909b2124428040898412308421e92851bb6486429b8fbf22720804638407580022b4c0ac810d00ea04c464a40758412308412180eb00ea1414059808880eb0564086824301d60824610850900ea175c7f58099041230840498c4a8133056410485d71fd648647df840120da31c2049c38f01130c9c5fd4075887a467c1c78c9d1956265c10c821d0426328462e8d97193d013e04c8add0136030c15e80c300ea013c04d80990112009c10482370aea3fa404985b9037e10fc5e18323016a343c916810a816b10fc0a483311a69024e53c8e9d14d901d6027809b01320224013811900ea0af406140758412024c05a8be300e902d603a843f0b56082405a832718be08240a840b5a34216ac0a681b70ea21d4c4e480bb0482288c0bb8a2c812723748968fe90b7203fc175888c809f030c04d82bd009e05d404c8089004e024c412813d1681024e02781190186026c04c8089004e047c05a8093245a15d40bd8b8b18063bc412e86f10c5610440ca828b0b1d02d62d5811f016a082496782470b7210fc09092311381048689c8c72823f025c05ac2eb1069013e061809b057a026401380b50256082405980c30112013c4fd85751fd216e45f18a8718d5013e04c80270256082405980c3013602248d0804f16822d3c17b832318f1013e04480990aea009c09582090166013c04c809b01864684044802704122f8c5778e9d023e29e205ac09b01860af4061809b0132022405a87eb2342184205ac09915ba009c04480990186046404b8209016a281c2ba8e9d1fd228542dc85ab087e2f8c4e481bf227231aa05ac0c3013602640448027041205248d0857515de3a747f485b9087e06dc5f18a79016a047e0df8c6a823302642f5410b942a3a7450340df837e08fc65940c3813222e205dc3e706da030c76c40b5a27240ec7e7409b821602660448027013217a405a809b041202ec06f81190b72047c2828ac705da2db45b3809d16ee0f546778b7107d232148138d58823f08240598ac70a0a066410480b30ad620841ad809d190d046610480eb0166141408c8827104213bc04e8c7e81bf02ec220916117ae037c5b3830b16e1037e2cc899b0e061c34718863321563fc441140bb83ba02ec10480eb0166141408c80df10ae02747cc40df89de1a8406f4119812e318a05dc44117ae458408c80bb10b20c2c42840bb8882118c1e08bd702f602ec15e8bae823345842cc84ef13361a8438686332156037e15e859904f620b204dc8a901be026c2dc81310ad6047a04dc0df041203ac059809b0a0a046463f40df82ea056c21e80eb08c62f5c1e081210176037c48941218f9205843e040cda2722fea05ac5e9016a033409081250b7215ac0c989fd13ea47a44f941938412141456391a1057a3544849854b16a20bdc1918d44824b033403a4121819a1104104916117ae118c1e08125032e16644cd8703024238c40a491a1057a174c2d441258b72045c1558125150628942ba81a0824b045c8d082bd032615d412f40cd841203ac61080cd01661414092819b0fc22b1c0cc419b8412)) (q (ReplayFast.packedGroup 6 0x80622891492266172a0ffc2bf002107de7448dbb007244da0f2c7f30fee1fd475e87fe83670c8c0d6c06b0eb605240d480bd018a11dc23f85871879069639387310e563a74394403f857a0046000803f035a004471481a5086a06ca0d2c03f1c5606b400880010349004601f8010835b00fc0d6401f803e38a204cc407081610741a085e11ffa12e41d783f2807f00fc0ab810d013202dc632419783e2265c24084c9130100fe0cb8157007e38a43648e73154628fa0ddc1fb0ec9065e04c803f1009055e0dd818503ca00fc0ab801b0602179404c81f7211a1b1c70f81970ad207fc76c88bb239e375c46b41ff95963ada0fbc1e5007e055c2f280990f921eec6eb87bc83cb38ac0dd415782ae07948548f9d121107960ab912d1f3a22c20abc8bd03ca07dc0dd81851c6e02e42d581571db222cc0ff85ae83ef065c10081f7123e375c4704201832e06ec0c280991c6e02e40fb87cb123e3a8c77086c5089211142cb869f14fe243c76c89091f8624520fbc8bb1dce065a0f7cdd711a506ee04c81970376179422a81ef0f7e23bc8958ee107063a8c1f1844911ce1b1c364862d1c3e06442e1808f09ca0e7c472833522a507be0dd85e503dd06ee45681bb03ee3a8c36386c90c5a39540828911121107de45885751f3907be0cb90cd1175079604c87b88377065c0c7c1350b7104ce08b88c28133026401f82c8813300fc04c82c4803f0ddc363862d166e2cec023801e813300fc0c780990612179400d84550b06403c59e8e2b22aa3dd40b9850b026602e471486c70c5a3a1c71486c50d3e10d40dd83cf03c906ee0dd8b7083cb0f141d3835116c506ee5a686a716d5026604c803f058902660cb803f031e0c242f2801b08aa05542c1900f167a38ac8aa8f75026606ec04c80b90a16135c212842708b21b14363869f1c3e437c47490d5122502664738099121906ee1eb83cf121504ce3ad8155075627548aa80c1089e38ac87986f709ae10942218341073a39a42698133226906ce3648e73036506b601f81f6832f00fc454418f835a065c71486c91ce610d40c7803f00022b4c0d9d08715c906b6715803f031e065c0008ad3034b44ec57a4197800222bc0c7c03f058a00fc71591551eea02e40c7824f1c521b140708afb22762b620c7d15501723dd445e8157916a0f3c0708bf0813310cc5ff403f807e055c0dd818f032e06b433a81a50b7206cc04c41a584ee0c3c0c285ab213e3fcc0d241b39c521b2473990108133055c0c7803f032e06142d5909f03760c3c0d686750caa09dc01080010f1602642dc81a588a617e40f285810a26398a04cc10f036500fe01082c7004209140dd831102aa160c1d581570b4e17840bc8273031e008422a81971c5206b436386cb173218b437180990b7200fc08785cb034a13dc25684430849069600087a71db61cba04cc157031e169c5cc83110b0617842858155075609cc010800109ea026427284fb034a17e482d834f095e2a8415b82931e7608bc11d852a834b000458a85270f4100fe0cb8e290d8e36343168157037606b418881550b060eac2d385e102f209cc0c785b9021e06341fe808f066a1d6c01f84f71ec2069201fc31102aa160c1d584af095a2a8415b829304e2319402e803f093e07ba093cdb9024d06ee0108758831f063c0ab80210b56061411e8758836700048068a68832f0084008418f831e0084163418f80420954008815700022abc22a8e290d961b8c2f88a5d0a1644fc0c78a73036641ca0c7ce290d8e18b40bc846d003e06440c78563011e041486084870815055e96580218042080415c83e308ba1b24739803114823eb47e24031849a4492010c1f30402008401882b902ae46b43f841579c521b243fa8ee9105900c671486c91ce61ae418485e504a20ae4879803102ae46b4808928d0b72065c53a41579c520c2412882b9006243cc3638d8d0bca055c77285b9032e06ec53341978c023e242b48e8d206a3a5c87b8e7f03f60a4c3ad8d95083e01447d78467183e0284864823880630c2471486c90d7217940188157235a4a3454941579c521b242f28a6f1dd22e82018ce290d8e387c31690230b3e392c2dc85bf199e15040ab85250a42031467384a319d500861008e290d9239cc35c86c71c3e1b140f985e500620ae40cb87f50ffe28f4391872521ea266c2a485430041065e8d68806806338a436486b903e60c2415c8197006206ec533928d14e906ee71486c9235a3ba45c1403183e60c240cb908321e60ae471486c70c5a0b340dd82830a7211ac23e853b2252088401880c50352107c6d78f6b0b7101160229128843b234c8d68898832f40d40cb8f8881930fdc0644211862208420f8c55f03e102ee1ca80ba82030054080416d864605b210acac5157d084e6188d02842305544ce420f9c52443c36441f383e60802103cb8f235a29f2102c32719a907ce71486c91ce608140f98817154629420f9c2b90aea44f471486c90d7207cc9468a46840b0ae47fc8e290d8a07cc7198e0d06463a3487b80b901c2269c5244201857203920ffc24d112507ce4d38a40835745dc0ec8153035507c61a1840a83670f745de41a39266043c447419d9eea25720a1c66b086a068c0bc81150f0a0b4c08381b308c904567ad845a821312fc84a407b82f2167c540845b181e1b14363819d1b62) (ReplayFast.packedGroup 6 0x130c95b41079d4603e61f184bd182e1b2206bc023007e115403d80d705720874714813b0d9239cc8d5826281af00fc01188851c521b2473980f880f7180c01180d500c60ae403d84350fae04ec0478fb9017201cc06b407b850a041c2198d9f00f5041e5af8ce080c7008c01f80d500c61862011c107160204d408380230866116c364868f0d721b1c3168025087e0afc15e8ad1108640ac5c1810507ba0b0209ac107004600fc50b803f004a283c21f8e8f097a0f7436386c90d721a3c6788105025227bc2a68fa6820f008c083843308b61b146d890190d921a3c35c86c70c5a009421f8135057a2e8425e83dd1caa04ce0828cf0820f00fc4f480250046027e21f8049886604d2011c023160201240118025013e041c0ba80470265041e04f802301ef0ae40128047007e11545c191ad04c5027e01188ac809300fc0118885007e283c31189be804710cc0ae845b0d8a008c04f913b00920ae456f409f9176008e0ae843308b61b146d890190d8e387c316866b02f20ddc01283f70b3e316c8668f7d022a074c011854301ee3ef4083809f05a609ac32b860d03ba32fa07bc0230b3e1b1c70f862d0d8a19ac0bc809f01ee0b4a0aec03f186904d66078f69022904ce5a488e5022f377471440f9954626fa06ec8a5114d01de00789ec804b01dc2dc8d05004a03742dc8d670d921ae42148acf11d628fa06ec2bd0b7201dc68285b900ee359c363833d004a4b5c2dc40c19d1e289203bc025031e045a012c2bf004901061209124804b00942dc8d670d9239cc02091ad2022224a020c2b9008216e470288aa80830afc15c85b9007e010403b80c10bca46b44e64077807e152c6ea80dc808300fc44189bd021e4032012c04100ee0afc15c85b9050a0b2c21490770eda1dc445580250aea083a03bc2bf00ed03768d6887a80ef16e421482b908b61b24739803f10fe404403b40c1807e0302063c45522cd01de01f89d8808301042f285b9018e01dc02080dd01f205d4099878315a103e601f89ef03860af450040dd8bca03740ba80f9026704d45a840f98f0641f446040dd807e27bc3d68a1680ef0afc02085e501ba031c2dc828501f2359c364879b0f3e23bc03b802481f316e46b386c71b1a3b9445640dd8b72031c01f8041110a043c66685e5142d031e02085e50b72037406380f9057a359c3628db1203204cc8498e47168503e606e80410bca03e208bc03f13ad03e62dc803f150603e44fe8117148a272a07cc429007e1064725870d1cb63a3c4f940dd857e031e02085e50b72408c2dc8693117503060d1888f1e02282203dc2e7060e3cac39b873900f6237a020c5b90182010409a8ad0808303040208b02804b359c3648e730d8e363431686c51b6205d4214810f1baa04ec7de818d07fa10bc806802480ef12f479e4041857e031a012c54502ba010403b8de1004a182432885f504d203e2063c0c10aea22b41078af6818316e406380c11c8604cc57040c1818200fc06e89ff03860af450540dd818200fc15e90bb1f961c546c68f0913ad03060608d671c861b1c560833c818f0afc06385b91c0a390c45e40c78b72359c363862d007e3dac43f40c1807e04cc4eb403f8022000495e8ec4803b17dc11c401181ba03042f2803f002246840b6817303ca16e400e872b0f121e741f18ea0803b05248168e950bca1a0c21f83090352060c0c091a108aa031c00e8055084a15c43318e01051e3a920f2c117038638741f1882a82e70374008803f234207fc59b91ad14a905b606e80110292030418481a90bca4684062875b02da15e415f8173038616e469a879d0f2a0f3c7004173a3421e043ad91a1057e34d45a885b90a962de45a4416d802205240608309035203143ad80dd007e46843c48b87057e34d41e78b370b72045c70e40dd80220524060830903520afc52f902d089e060401f827d02e605b4008814901820c240d482bf14be02e4816818108a2179401f91a1086603742dc86831d2a079484683e3219a1b143c882e30d3e031c75285d9175d07960f28837036712fc2a69016834b34d42dc416d80220304816803f02920c240d482bf14be113c0c0827d02da05ce1308cda82db00440a480c1061206a43ad82bf14be00fc2f2843301ba16e43b78d3481bb106406e40c186460c9c0088173057e030487981491bde06a4025816d02d600fc8d0862719ba325c65b8287147d05ce00882bf018243cc0a48def0352012c0b6804d194d03061918327002200fc8d080c102df189c17440c1818205bc264824d03d905be01f804282db00bc0a040c18022468401f81ff011606940a480c102da05bc1988323029243cc0d48def00960074026802f064e329a0b6c3270646004401f81ff0116010c0a491a1018213240f3816d02e210fc2dc8173038620120b9c8190ff20d82060c7f30fee1fd474e8800812b05247cb90f30352010c22780c1018a02540f3408b802200fc0d9808b0022180c0ff803f08aa0c8c26482510eb646840a48f9721e606a40218173089e0304062809503ce36ac05580a10eba1da43aa8c750ebd02560da8dbb014203d404a83ec8117004401f81b3064e00440ff8603007e022c1918f970086080426481e714a1022e19180112342052404581ff0c0600fc7cb81a90086031428d82010992079c3138a3d22da34ec697820b1a31)))) (q (q (q (ReplayFast.packedGroup 6 0x32a200ac189002900ae0378063058a1104015923d014a03bc284919f0dae04740f340a5858a018c220802b02e2052c072814101b202920a0c2c5088205c40a3814b247a1d6c30084c903ce088c01a823281cb01f4065402b80de018c6e182c500de018c2f384410ad6343401580e500ee06ec01781d10282119c23585870de906ee11c8289242209fa067c9ad09da26da052c56b03c9005600a81ba80df018c16285e7088211545eb80cf014a07bc037816b029907be03a87cc814b018c26482c508822f5c2f3806f02ce05ac05281e703b607640ef84b11b322f92052c2c503ee491c233846b0b0e292a037c063058a110423180a500de03bc596919e80df029403182c508822f5c067856b00de03640f2c35b19d901be2b58063058a110423180e500de17cc24a406f80de15741448dbb044a0e72037c2d905ae114c1c38239005e01bc0e8800f08d609fa052c063058a11043ad8601015a02940f28e3502e1079603182c50882118c05282e5233e15ac1c98389015a01bc00780e503ca0b6c118863904fd07961118fd9051103962b584c9188203920e1d1ab1bca070a0f1c1db03b211cc007827e83bb02f40e9c1c7194d070e2ba8832834715d42cc854b237e19ba031c0630bd5063e4a3886312422fcc49d418d9122282c5fa87ee8307187c4a5414590f205143ed418185320a6c203417387da02cc06b4017805a026a006c017001903be21f80ef215d00360068005002a03520a8cc8f0217042c0a8416d930621d491587d88267380c4a8409994c229b40e1894280c7018c04c82bf057205b4264813282db16e4526802510c624ec7d0894482670c0c2d882b91f0a16e44f182b9097e081466381e3197a0a6c1498cfd19be152c1528af08133018c09984c902da0264133416d899205b2099c0630b720af4264816d026600944318b91127105b625f856b01cb1a2c67e406380c646842b48e2b058a0a5c14a8e7d083e101a031c06305720af4072816d1242272c4dd887b1fce27220b6c87f13ce275c4928165821a40320a2c05f00f5039603184c91ec60af415c813301ca24da099ca61113a250c2888aa481cb28fc219845b0d921ae43638e1f21d2227c2a685572249027e62090e91135018e031843f013e05140728133148103960a283030b623e1403184c901ca099a0a2c063057e051404c91ad02bb00c44094145857e026426483030b623e14072c4bf057e331c10281e903c630fc65e806b19fe42ba04cca3f149a375c52740638132132403180e50fc626f412684bf040903962bc814303f2272491587ea80c70b140728063026712fc1028129849a201a072c2c50af203940948a4d068a204a094c579025224dc1a287d080c729b449d806314dd026604c89d90af2050c09f81f90265050e446913d10f502660a18aef12a60b140a2813b0606018c5c9807b14de02e402e84c90131051646e886b00c6237a0a1c2c501ca05142bc8133025244f449b41338af229347bb8b168253018c89e8a4e81cb039445c4117808e268208ac5e700e9041e853921c81f344146e2910281ef1b7c36b40ef9b763a24202406781de0d0c01b806681df02c400e849300cd01fe21f80e9080e36ec01d9009045e01fc11840dba35a2bca031c2b900c6039405b807a818342d489e407f872a01fa031c2b902ea007c03182b90182017403d80e481af33cc66281eb19a503563008f728183007c15c80c1009216c47c29125198630e40f48892818338a40b286c7017218b40ba8191064e397204fc48d0db1026612885eb01da16c47c280ab03ce0a4c68082da80f710d409d86291c51018e173830300c5019e117823903fa13fa031ce7b00932bf445e401f8046007c01f8063009228ac21991270d921ae4776404980c60124011806680c700fc01189e9057a0ae401188bb0276024456f40499602008e0318049004600fc86689d680c70124011801f0572143401f8ea30d921ae42198a0511d62712024c03f13b6008e0118049003e433456b850d0047012400f80231d461b2435c806300f63a8c79a86c680f710cc59b88eb14a9018e5a58dd71709008e15e801f009205d40118ea301de1b1a024c2bf003e012415c80630a1a367c46b406388aa167c142803f086a04ec4178e29181e1b1436386c90c5a387c73985bf0a92150c13184e7235644f42bb8142809303dc45640239696045c473401f803e2c0400f806302ea0124011802515a2045c03d81ef087e3a8c2a68dd70d8e1b247d386b90d1e04141f182c1170501ee00f82bd1159007e012807b087e007c031804900462b7c04c80d51d4643743648ba118261ae434784bd02660d4a04cc2bd00f70124330801f804a027c8668049004a008c0318d7d00f6026401f80c11d021b146d89019003e0cba060cd9f16750266012801b08aa03541838ad51d020f7c21886c7022a303c31681050a82316c047832700e6449404c80da80f743345b4807b11a1018e01f89db007e27a4031809f004901ee84680610d9101260248023004a01ec21f8589025210142a083350182041c5e740c1807e008c024802500f616242a08129087e101419a80c101aa0aec75186c50d9236c480c8c1322a62e82060ca2501f2030203dc04900f62c02024c023004a035c21f80491d461b24012843f0252162420283350a820f8c8a98af6826b) (ReplayFast.packedGroup 6 0x2ff48b884b30aba0fc41df80b319ea33cc2918cd2815b20c492f802f01b213241fa80d707a6204a02ac5b900aa009406d8f3f1171028603680150b9227940fe85e500a238ac3ad85e905fe180415e85ab0142157c2ac848101a20abc3748bfd0966075c2ae82df077e3724056907a81a315644f281fd0c02157c24085850b56003406882b7083e1b9488f883081a315644f281fd0b560b5c76c851b106233fc744819681630b5c068809b006619c2050c2bd1c56150417f85b9026202c401280a101b72f2c4fd40b1826238ac2a080b101430284068c55d213636ec92f839c8163249c3e9906110d1028629c856d0a2e122c66c4087928e24e47cd894280ff09343e8406d802a16ac5cc8051057a17a4715806d23ba3b8c096807f126e01bc20590591b0501fe0288e2b00da477400a85ab1732039402980150b56014417f800d016212542f28ca7044a0744247851719b101b60288e2b002a17a42d58b9905fe003415e806d126e01bc6c1807300fa03646ad8f3a80fb1ff43db87f321d21f72037c025149901b600a80511c5617a415e82ff00de0b6c6c1806d044a45fc850807300eb31040858cbc80df00542f48051057a38ac17f82af00db16ac5cc85e51b06019c170844f00da03e420d84c907ea0eec0b9406d8b7201540128add1666067c45c4067844a329a02ac5b900aa21d479f897280ab44f42ba8145126901461938050803b33fc00e405180a200542f282c5234217a48b5405180a24684162405180da01f48bb801501ca494c02a80510bca17a41628067087e03bc21280d103cd01b619180150b56179416285e900da0b6c59c853900fe019a036c01500de0b1403681fd00ea10fc27d84fd0b9235fc7584075802a179416285e90b560b7c21f923d00ea03bc0c386010eb63d8411c85410abe156487e848101aa13841ac805b02d601dc84d8adc80ef10cc375906680eb036c599406f83c60b1400a85ab00da03bc03785c91d6248a40b58f8703cd01be2e58dd300ee351a036c0150bd21794033c5b900c6261c099896080c700948538122809310b48354015802a018c73e815321da0c0430085e7234238ac0248327058a019c075875b014202f42dc81c7126e08e4272806d149e4854777406d913e068c4504067802a01248d08893126e293c19380670b7239f409b8eaa80cf46840318e2b058a39f420f81850a12414c0c0806700dd012619380150602180471581ab23420b1403a8049002a46840318e2b06020b1473e8153026e107c0d590310bce0614036806f0b72021c45d8575177e258a043c9b7123e431c5df4049802a46847158301058a18040d5804900eb1d6c0ee4049809200548d080631c560c041628e7d02a6107c81881ab030a01b403a806f0b72434c4ad81a280eb0124031801523420c048188e2b035639f420f8153058a01b409b85e7030a01bc15685b8809300548d080631c560c041628e7d02a643b4300804900ea03ac3ad80a1017a16e40e3823909ca068a03ac063002a468418090311c5606ac73e841f02a60b140368049030a01bc2dc81a309da22ca037c18109aa1372036cbd7010e01b416d829500dd012603180150bce468445e401580c600542f3804901d624dc03a814f149d01d607585b900ea227c15f82bd242a3fa4531407581d601d415c82bd04da225203ac0eb0b72115430f80b7057e01d2024c04900c600542f380eb0b7203dc15c8113029e051c08785750d163baa0a3cb7f0e0e28ea089c9650aea42c44a840f780c6005407585b90092179c07b8113166a27a48bc8d548227434c089908f1415044e09d8eaa81ef258c4b2892501d616e42cc854b1fae254a024c063002a179c07b845500920ae403a404980c60054075804910fe0afc2b58a831b42044a024c063002a179c07b80eb0b7201240a382bf1175051e8638fe915bd012603180150bce03dc07585b9028e0afc024414780c6094407582c50ad6110426481471882407a0a3c555209234e46a7816b247a07ac0fa8c4c81ef03dc15e886681ef03ac2dc8867057e45840de80f7035e47944d040f78aaa10b405286f31b1a068200ac063002a0ae415e85e701ee224c49b8147137627347ef89ca828f3bd451f40f7802a03dc03185e702830ae408ec455004d03de07b801500c6179c15c87d1124a258c09d89650386254207bc063002a0ae415e85e710ce032e22a8074816f2284708889e814b261c3374067871e191a00ac3230029015e0658d5b01b100ae4dc8d55112500561938015057e018c2f3802b053217f4264805703ce187c033405783b607640ef84b122a2015c6cc402b80c6179c015829c80cf02dc61d402b8056018c00a806703b645ec25481d903be12c402b8d990b72029414982db044a3362052c1db03b2015c0ef84b11b32295c001846709520d2c0a840678056018c00a806f014a10f4942919f03020a5c03381fb05b502960318015005601bc2dc84570536126c1fc406f8992079c14d8293038e0724942855d05b60d2c1128223073900ae2fe8015864e005403182c50bce115403780f7014a00ac5f280e51ab6036403a87d08057029403182c50bce110422a802b02e207bc0a580e50299029603182c500de03dc2f3816b0056029207bc015088203bc07b40a58c3e005487185b90ad602946dd8ca8814b15ac30f82391516)) (q (ReplayFast.packedGroup 6 0x10cc721871b05ee1f8a018c031011902462bc805a811b030442e407f80ee01fc2ba808d00b62852046c4bf010e15d42c98433004d021e37886fb1fc6396c5ca407f840e2fa203bc845109220ac88c87e480eb00342f480398026258401c85750fa2016e21984bf1ea2117a01cc05b0071004e2f2800d864e0034009807f0282001c03f8077010e0afc0468b010646024403a843b15e2015e02b8f4e80eb01d446f4091977648ac48f408d90be20dc3e48109108d021e009800d00fe032a037c2f71e9e04fc84a806f1a6101e63f181090f6901de006807f002601dc15c80ca80ef01fc0068013000e032c15f832300ee00c415f87b900f2021c40340799a6201e42dc90d3102d021e17b881680ef01dc094803880ef01dc404407f8bce004a03cc43d247a348c0f485fd18a501de91588ac80eb0bdc1268cd080df1c5c0f58f1e80cf0be417b892880c715d41a2405d85ee19a42088f8a80b709343ed4059802a254a02bc4850e2d015692488ec8077261c6d34039897e1324102402b9d7a258a010c82f124900564aa82f712c9004e0ae8007003e0032007c9311366260c4c88e2312e5003603f91248017297c4b44007801e0ae400a85e9001a001c2f2800b0a8228fc0098a4d003b10cc75186c90d72419c35480908027250c03b8946801b002c00a85e5001a1504003800f1c560ae400e801305fe09442d585c90056008401c85410472029c04d84c91172279c09d811900ba3d2c213905e8073150401c925f19fe00bc88f80f5084e0f0447e40398a82132401c84351c520464364805d0d7239cc3548162807300e44448eb5112100e675186c90d72027c2c64021804200ae92f8cff005e03b407a84c91f223362010c4c912c2219c08c805d0c4601ec49540138b72004c4b080c91c29004e012801300cd0076006800f1c56002c128801509fa1c4405580d30471003e0078007001600542d585e5058a158c14b85b921f2187c015893680273b2c4f3400f800e0b14005829b001a0944653916f09520462003c00b002a003c00e82bd19fe001c6e982bf24be36ec2f483230b9203bc2ae839d00250076191800f002a003426485e9057a0afc8d0800b04a216ac2f286011f62187c0fe85c90472029c0558f13002610fc2ac855f18c2351c2028167247a0cc406a848106b2016c21280bf01c612ac0598c00801f0c8c00680150bd20af415f800b0a8209442f2800f01de497c67f802f0b7203d403183c1130e18dc4b0400f8016005400682510b920af430085e9057e15042f28239015600740ed917b03b245dc0ef81e308ea003c02b8078803b132415e82bf03ce31842dc806318860072005c3230015004e02a85b88017005400682510bca17a40108e2b05720af40098a3f00a2360c264800b055e0b6c11290a0801716ac5cc8d83007203e420f841d083614fc30082b704f200ec07680f51f220fb425a83a909ee114c00582d7092900ee053812d1e7500e600b803a805b218c4a18047127d004e010853f057a0ae4006801504a217a42d58b9900720acc15782b505b60b7c6c181fd044a061c27d917f0026016423a81d701aa110c01690a100e901b64b58973008e21a2016c02d00771f0c205403980420af415c8015001a09442d58b99007603e46c1841d083e0adc264827900da04b401c801703cd01b65cf806d081500ee01082bd0572003400a82510bd217942dc813100760094033810f1922324c0f5836115b9019e0ea88cc8077245c2d58b9912c2019c01d896080cf21a443c88710aa63ad201dce290d8e1b246c686b9188606c42c9857512ed008600680150b562e6401081851d1a0232010c0150b56008415f800d04a217a42f2803b09ea01bc6198067030501be79d8227052a0b6a033c015004216ac01d84f5001a09445cc806f00ce0b6a037c293052a102c264806d8f86079a01dc0150b56008413a82bf001a09442f48b990bca00ec03682db1b06089c1128c33054204bc016845680db0afc01d85b905260a5465381db22de12a40ec846700d900ee526806f031d008600a800d04a217a42d58b990bca0b1401d802080af1574628403b8b562e640748eb11b0602ec01d812680ab0154012809880ab24e44a189411f7624fa010c5b900c625446218553003b3f842b7400d864e00542f48323002a003400e82bf0bca015449b80211499015615c829c801b0c8c00e800d052e00542b1854105720afc2d585e505be06142dc8055004a22e4087810713cd0036191801d002a16ac006818505be0a4c15c81ab194d003600a85ab1732007415c82bf001a13d402b855d05b60894418917b22de12a48bb915b07e2042c0598cba80af0a54149840b1e7620c45ae8126801b00546c18015003a16ac0068b99057213ec02b82db185a0a4c0434057802a13ec00e82bf0b5609d40068b9905720894043812f22a200b402b87d1004a204a043c5b9194e45bc25481d900db0d340a840558fa2219c0b690d91f1d0076193801c80a316e4043802513922984383889c803b01b42a08051057a0bfc00a85ab0bca17a42e489e5003a28fc02a8937149a18ec31b84170aea024604888a080ab38ac51f82a301620b7c1658dd9112629344dc90e9126d007603680150b9227940fe85e500a238ac3ad85e9057a150417f8601014200748ee80550abe156424080ad055e) (ReplayFast.packedGroup 6 0x26f2015c6d52471008e0128899008e29d200ac2bd057e05642198015004626ec4e68e9d1379008e36a805f21ba299200ac05b14fa41dc4df400f926e2584006800b001e00544b29155017210cc2ba84bf0b261bc4070819c802b0014005800f057a0ae40118007001a0054015843b0aea12fc2c9924b0de21bec7188e5b205e449c4978711125900ae4308433249d008e4bb8879172216e402389a2802b2654436843b0aea12fc2c986fb1cb6449c4c587111d522632007c00b000e005415f800f128626444c189b5021221d2007c9530016005415f8007001e24f44a3886318864252007c0050016005415f800700462554007843b0212003412887490e9623ac37d8e5b224e26b427e84df064602f2011c023001e10ec084893502fe0bd40ca8f6c802b002c0038015127a251c49d89390b4a15ec17b82610ba21c5c33282a7082200aa00ac01512a500ae621871a8047001c4ca857b1f3a262200ac00b001a001400380150eb642141628021899209440d68094802b00544aa896512a201fc492400b8bca0016003800b003e293400280070016007c006825100420afc15c8aff11722ccc577908500dd0086003800b000a007c0134005800e002c00f800d04a200843b18aa50ece00ac8948005014e00c40e3802280630c248798a79003600c48aa8f7502aa0712018ca610ece1d8c53682c50d0e0692015c26305460ae403d851114c10086003800b003e2cc4018800d04a20084015830905720afc003800b003e010c01d878d0f1e074c894403b917210ec0d388eb0de6387c86a875b0ef201145904031801a008401582b9000e002c00f82510f2e1e6489481c7014e08bc3608ca68057001c005801f00420ae457f82e900562bba010c0070016007c006801b00422dec01882bd060e246c086843b20e200ec51b4031800e002c00f8021176e016451b803105890166003801f17ce2dec5db8c190c2a35b201dd1551eea055487981c4806300340038309029206a43ad803114be09843bc8685034900c63ad8797169e34d41374021800e002c00f802115fd00ae17a89e6804306cc56e400b801617aa007c09910f1002e007800b001a001c01082510e8e1d140304021801a0944005800f000e008439e873b225200140e380a70047062c6374021801a0944005800f0572001c01087430e820182010c00d0af20084754895c80430c2406282210352113c21083bb18860a7a007c00b0046258415c82bf10ce00844a9400b801600340078943136625cc43a854d03824a844d486f30df202ac70f8d9d0b86139404289af0872267a007c00b001e21dc4ba8b91022e16e2007c023001e433449c400fa19a21a4311896a8017008c00382bd0016003c4c1896700762612007c2bd00b200c400789b312e601744da400f8866003c4db88f71341003e219859f1d7a25dc792896a8017001c15e80310046003c0a483090352002c4b0802b00f1003e00382bd0062008c007896700f326144bd854d0dcd003e0118007057a003c018857900f225d44d08933232e236203cc5791d7a3e744b54061861202f400281c7014e3c0a011c00712a90036006800700f2008c15c816e8047008c03080790239026e08e82bf0572225a048c8a105ee02da046c687011a0bdc532408d8d0e298c7c18a6480f3179c0114061801a24da02ac2bf0bd224e44a285e700ba251a01cc895057a294a011c0390046003402a893700ae0ae453687f51d460094364806114d5015e00385e5004e00fc02b913b16e9015e52a90e9137d015601c800d000e015403c8057027e00fc21a8d6108b61b146d88a752032270a03cc7f70ffa00fc8c987dc80ab00e4011800d000e1f3449e89431ac61b1471885e51e9e251a01cc023001a001c01c8055057e0ae43db889d1132225c0ab843301ce21ea02ac007001a008c01c805500f201ee44e82bd14d901e602d803f00be179415e80779142390c43d405f937a390c2f28a7080b7299c15e889880ab001c00680230072008c006800700aa016c2f2802680b7290c01f843300b6039c4dd405b8da643742f289cc80ab1fdc3fe87f3007e43743ee40398f9a004c49e894312760f8c21985790bca251c17b85a51b1d008e0068007004600e400f805505721ff45368057a0de2a4202ac023003e298453c8497154900e6006803905721f344a1893b07c615e46218ea48073001c0068939127a25148668942804700e415f889f10c6008c44e40398072007c5264039802600c649e89451272250c75e893a80270af4431400d801a17a401c801305720afc00680070bca017c03d805500b600c421d805715dd016e02d81091069016e01f8e4300f101562ba807700b6015203bc07703e6211203dc2b9057e44b403d85a5011a237417b84bf0e3610dc482408d807e390c0a1407b843a23b202fc00d002600e42f282b9057e0244046805f013600fc03d818c81373f545dc4091923a1f2c04888e08133169443a886b0866066203fc57b04c20cea03ac00715fd004e1938012806315d402d4013801a17a403a801300fe00c403a8013000e026404d89a7004d026e013809b049a333a04dc82922761f2a04cc0990aea269c4768a15068a211204ccb5317d20594478403180ea004c00680070bd20af4018807f807e009a018c07f006215d404c805b004d02662d284bf004e))) (q (q (ReplayFast.packedGroup 6 0x9a000c00700021cfa003c775064e06e40da80051ece4304683846f08f6002428383950ed611fc8848006801700147b3847b037206d423785011a0d002619380051ece06e40da8d070a0606e40028f67036a430468383950ed61724003cc6d0d7603a400440038016001400880130b560c9c0018007001f44cc0e58035001d001e3ad8007000a3d9c683832312a218041708b39004a37240db90d0800700147b380030396341c86085c9002a274200bc1d9186604ac02989d11a0e0e4c0794015872a254407480248027002c009800712a208ec01f8ad11762108a009c013087e004400580051ece2f0c86090fd1a0e254401f85c7002a2eb2009c013001500461938005001604f47b38011002e2fec6de80ec802f00140038125027a05648c680810bca4684101846908e2131c0f38a65007244644dd40118eb600147b381b9027a41b403484c91882451c015897d0b5600c2005cadd0bd211042f1916108c60fa4005800112ee25ac4b78cef12d9003e2ed82351ecd003625e83cb1a95002e5aa8b6106162d62003c011000e002c15e82b9000e001422a85e5002e003c01f8019001a43a489d89d2801f003c00bc2b9057a179400b8041126d005e0128005007a007200ad0c11a0e028c2e485c7071a03ec79d400d81ba21f2003c011000a115417f8015001a179471292af0b622aec15e8327006e007c00b80070262015200fd1a5039644cc72080350091005e1938005003e0ffc6e68119002e0082009c02512a1003615c800d0c0600148a491331b05003615c8005004628f40098023064e0af4002800d004a00ec2dc400d805a00344328047129900b651e854121420abc65340239c5600b415e8131004a0c9c22a80510046015684d82af09920152016c2bd0c06115400e806d08aa0c9c15e801f0b92428415784c9005a01560df8cb3197a07ac658401d80aa01148928cb5042e3a8c00e86c7051a4502006ce650d921ae400640558992310467340498bb603b43d481ed042a086c6744045837e32d200ac015057a00442f28005157638940208036808709046674037806e251200ac2b9057a00540028e2b00861f3c4a7892310ca018c51e4043800a095c00a82bd1c56010c0248005008a3e7c8a481cb039a17fc0f8804f87f216e2024c9770fa624e4493806310d1011602280df128e218c2ba863f127d011671f87cc808700540088962806f00fc53189cb21d2227a00ac2bd006e00140128a3d007a0c9c00a400d8866419c0064037857a0bfc002860304ae0014012803d0b56010c213803f08aa116c36486b9002a01f404b8c63010602bc8a1803708161504833801d14c9010e2d58bc301f21724066403b97222192008c011004a00144a480110b72152c6b386c71c3e1222018c0a916c9007e07f912480230ae400f8011000a252400f8155060a16dc002803b018e160c193821121e60adc140846b009e0734018403b9c56007e15c801e806328cc683402ba28e4634694401f803e0922011c9a712ed00862698160803f00147b382bd0b6e007c17f800508aa44942f5801b0042109c22d84c90d8e339c3168da102ea064410d9185117e33a2010cbc3196a0864674804f221203e200ac4c900e60462009c9a71591003e0028948801b410409c400b803e258a003c975004a2dea002c0050bd20034002800b000e004c128800f01d616e400a810f02f203ac2f39013154e2a5c7798c750ff62a1454e4015821e0fac05584c901e203d4809804b12ae030c64c40138bd225142cf80eb0b72310c049400f8bd2003c07585b90bce026c04682bf0121003e009893b00aa218a003c00b001a001407585b9000e24f400788990bd2179c53d90d314f9003e2f4916114ea29ec8f48a768017003400280eb0b72002c00780150bd2008408782b9057e09442f390130056008c5d085a31751008e09f802300ca042460d402b87d602ac07880f5009601c40e39177194d008e0848c2480430ae415f842d0bce42a432988df0336247a00ac00f05720afc005800d000a17a400a85e70042261408489b6804300542f3898701d616e42a5859f014a23d437983351c3e16ec2728c43156a033c708909700ce2a141e1401590d621dc07585b90a9610b464485e710f1003e005800d000a005400782c50bce03ac2dc80210bce03ac08985b8804310b4434855310f2169425f924b18922184287819c802b003400280eb0b7211542f491610ad6045426481bd1886154c6a7400b801a001407585b9000e002c4aa85e905720afc12880070bce132400a88f111de01240d184e519ad005600a8b8f21a62e3200ac579027e2efa005c0050016003e2f385e90195002e006800501d616e40038969001621b42f38111132a1ab42f489928017001c00680eb0b720af48b08979026a26244c5857920a1001600a8a4d002a002c0068005001e00ac0108023004e0ae401888b902122bba018c01500162cca010c2bf057a1d6c191802080570054005800f000e00ac0188027057200ec51c8a070212223201dc0070062009c15c922d00760ac445c403b923a2ee421d8195230500c65f48a1511da15d425f813b0876164c37d80871bc60ae40af810d169d00ae00a800b001e0afc013402380ea0056006800b001e00140458f65000e005475186c51b6238c4011807700ae0ae401589cd1e9e) (ReplayFast.packedGroup 4 0x3ac26483eb001616e400080051ece00240078121002201c405e804b001a03c2008c3eb000a3d9c0548fef005e0222007c75b09920fac0bd80f5017a0036047861b1b420904651400981d613240008005200645446958118800f001c004800500863d9a004c0051ece03ac2dc80011142043c0c989cd150a2a7c2a58ee50d6a1abc31a870900122a6c1f58a9509920032004d12f089203f2003c0eb02d216e2001c8bb0003000449b8001000e000c01285e5057a4854219803f1d46449436286c70d9238c431686b90b1e164c2a085231d6204148158f0f1fb62732003c00300020af40038a6f0af23e7454940078006056400082bf000a3d9c00380390af23e7452c40078a9a1224358870c80070afc001800901d615ac2dc800522c2141426480011ece001c56f8a591d36296a003c4c90aa635440be8d4e80070afc00085e90006250c2f2800680132934000c3270992003c15f8005027a0afc0028f670012000408c804d002231040df914d1a050046688811f1a65002615f80051ece451c0228c4080031d6c00782bf00020af40028ddf01020044034806b1d76372400482d90201004600281e70f5203cc1c983d903c1003e0028f67001e0af4008400f89920afc002800f1ece084c8a68d28802345bc00b40098eb605ac0814007850a)) (q (ReplayFast.packedGroup 3 0x661938005041a0014193801b003e173c00c8004803733a4667821b18c500560198e0700360052006c035001a0012001c5e70005007e66780b518c5005600a8452803b08244fc4005800a3d9a00cc20902b5005e104907e802b0824836401384123e4a008c209090d003e1048d5e801b08240e7400b8412072a004c5ab000a4642003cce9196a08646674003864e000c4b2800301d6001c2dc80051ece17a44a284ef0345001e0018c430992002c66a40038bd2001c5278007000603ac2dc810f0012001c00080051ece14140058b23013a13c46528d8118ed002e00282411ecd002600380eb0b72000c087875b0646) (ReplayFast.packedGroup 2 0x992197c0bb8b050032006c129801900360c9c00280070016001404080170002000c01a82991c0e003c0098dcf002a00242f5400b8032006c1938005000e340401a800d0022002c00e811b009d006e00c8327000a00a44bf822d1969))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26364 : (runProg 6 (evenMask 217) (s26364,get4 s26364 0) p26364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h46 h56 h60 h64 h78 h80 h84 h87 h94 h100 h110 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u92 := (R (R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80) u94 94)
  have good : Claims4 f s26364 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4798 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1090 u87 87),Z5247,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2201,Z5778,Z2201,Z2201⟩,Z3327⟩,⟨⟨(R u65 Z226 65),Z4924,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1305,(R Z5374 u84 84),Z1305,Z1305⟩,⟨(R u113 Z2521 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3619⟩,⟨⟨(R u65 Z449 65),(R Z5022 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1601,(R (R Z5540 u23 23) u87 87),Z1601,Z1601⟩,⟨(R Z2782 u120 120),Z7399,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3868⟩,⟨⟨(R u109 Z657 109),(R Z5132 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1965 u46 46),Z5653,(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R u107 Z3042 107),Z4426⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,(R Z5278 u100 100),Z1124,Z1124⟩,⟨(R u107 Z2239 107),Z5822,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3433⟩,⟨⟨Z276,(R Z4951 u84 84),Z276,Z276⟩,⟨(R Z1358 u94 94),(R Z5406 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u49 Z2588 49),(R (R Z7229 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3682⟩,⟨⟨Z489,(R (R Z5057 u78 78) u84 84),Z489,Z489⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5561 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2844 56),Z7507,(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z3983⟩,⟨⟨Z764,(R (R Z5163 u78 78) u100 100),Z764,Z764⟩,⟨(R Z2017 u47 47),(R Z5678 u100 100),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u45 Z3117 45),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4852,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 Z1214 56),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u107 Z2275 107),Z6779,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3467⟩,⟨⟨Z331,Z4980,Z331,Z331⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),Z5435,(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u56 Z2647 56),(R (R Z7308 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3739⟩,⟨⟨(R u43 Z525 43),(R (R Z5080 u78 78) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1775,Z5593,Z1775,Z1775⟩,⟨Z2946,(R (R Z7703 u30 30) u94 94),Z2946,Z2946⟩,(R Z4142 u78 78)⟩,⟨⟨Z898,(R Z5198 u84 84),Z898,Z898⟩,⟨Z2049,Z5710,Z2049,Z2049⟩,(R (R Z3183 u30 30) u46 46),(R Z4742 u100 100)⟩⟩,⟨⟨⟨Z159,(R Z4904 u78 78),Z159,Z159⟩,⟨Z1255,(R Z5347 u84 84),Z1255,Z1255⟩,⟨(R u128 Z2478 128),(R (R Z6920 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3572⟩,⟨⟨(R Z379 u16 16),Z5001,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z5520 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2725 113),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3828⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1859,Z5616,Z1859,Z1859⟩,Z2990,(R Z4293 u84 84)⟩,⟨⟨(R Z988 u87 87),(R (R Z5227 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u56 Z2068 56),Z5737,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3263 u111 111),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4815 u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5256,Z1095,Z1095⟩,⟨(R Z2205 u105 105),(R Z5791 u100 100),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3351⟩,⟨⟨(R u65 Z233 65),Z4929,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,(R Z5381 u84 84),Z1316,Z1316⟩,⟨(R u113 Z2549 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩,⟨⟨Z466,(R Z5028 u100 100),Z466,Z466⟩,⟨Z1608,(R (R Z5544 u23 23) u87 87),Z1608,Z1608⟩,⟨(R Z2786 u120 120),(R (R Z7425 u30 30) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3876⟩,⟨⟨(R u109 Z664 109),(R (R Z5139 u78 78) u100 100),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1973,Z5657,Z1973,Z1973⟩,(R u60 Z3066 60),Z4470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4837,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z5285,Z1133,Z1133⟩,⟨(R u43 Z2243 43),Z5852,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3439⟩,⟨⟨Z286,(R (R Z4966 u23 23) u87 87),Z286,Z286⟩,⟨(R Z1384 u28 28),(R (R Z5418 u23 23) u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2605 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3688⟩,⟨⟨Z501,(R Z5061 u78 78),Z501,Z501⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5567 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7600 u30 30) u94 94),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,Z4002⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5167 u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z2026,Z5685,Z2026,Z2026⟩,(R u109 Z3137 109),Z4561⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1218,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1218,Z1218⟩,⟨(R u45 Z2311 45),Z6794,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3506⟩,⟨⟨Z344,Z4984,Z344,Z344⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),Z5442,(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z7320 u16 16) u80 80),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩,Z3760⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1780 u100 100),(R Z5599 u100 100),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u60 Z2957 60),(R (R Z7777 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R Z4186 u78 78)⟩,⟨⟨Z927,(R Z5203 u84 84),Z927,Z927⟩,⟨Z2054,(R Z5718 u100 100),Z2054,Z2054⟩,(R u128 Z3195 128),Z4749⟩⟩,⟨⟨⟨Z172,(R Z4908 u78 78),Z172,Z172⟩,⟨Z1276,(R Z5353 u84 84),Z1276,Z1276⟩,⟨(R u113 Z2507 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3579⟩,⟨⟨Z391,Z5005,Z391,Z391⟩,⟨Z1573,(R (R Z5524 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u56 Z2738 56),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R u56 Z2738 56),(R u56 Z2738 56)⟩,Z3832⟩,⟨⟨(R u92 Z599 92),(R Z5116 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1890,(R Z5624 u100 100),Z1890,Z1890⟩,(R Z2994 u124 124),(R Z4310 u84 84)⟩,⟨⟨Z995,(R (R Z5233 u23 23) u87 87),Z995,Z995⟩,⟨Z2084,Z5746,Z2084,Z2084⟩,(R u128 Z3306 128),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4820 u23 23) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5260,Z1101,Z1101⟩,⟨(R u43 Z2214 43),(R Z5797 u100 100),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3394⟩,⟨⟨Z249,Z4936,Z249,Z249⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5385 u84 84) u100 100),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u113 Z2553 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩,⟨⟨Z475,Z5036,Z475,Z475⟩,⟨Z1617,(R (R Z5550 u23 23) u87 87),Z1617,Z1617⟩,⟨Z2827,(R (R Z7456 u30 30) u94 94),Z2827,Z2827⟩,Z3880⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5143 u78 78),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1982,(R Z5663 u100 100),Z1982,Z1982⟩,(R u60 (R Z3076 u28 28) 60),Z4506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1143 u94 94),Z5297,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z2247 43),Z6719,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3455⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4970 u23 23) u87 87) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1389 92),(R (R (R Z5422 u23 23) u87 87) u100 100),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u113 Z2616 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3712⟩,⟨⟨(R Z508 u78 78),(R Z5068 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5579 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2902 49),(R (R Z7652 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4046⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5181 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2034,Z5693,Z2034,Z2034⟩,(R u109 Z3147 109),Z4706⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4874 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1241,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1241,Z1241⟩,⟨(R u109 Z2327 109),Z6824,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3553⟩,⟨⟨(R Z351 u87 87),Z4990,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1490 u30 30),(R (R Z5510 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2700 49),(R (R Z7335 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3764⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u43 Z1789 43),Z5606,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u60 Z2961 60),(R (R Z7792 u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩,Z4234⟩,⟨⟨(R Z933 u84 84),Z5209,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u56 Z2059 56),(R Z5724 u100 100),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R Z3234 u47 47) u64 64),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4913 u78 78),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1283,(R Z5362 u84 84),Z1283,Z1283⟩,⟨(R u113 Z2511 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3596⟩,⟨⟨(R Z403 u80 80),Z5011,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1579,(R (R Z5530 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u56 Z2750 56),(R (R Z7378 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3858⟩,⟨⟨(R Z613 u80 80),(R Z5121 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u109 Z1925 109),Z5636,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2999,(R (R Z4375 u23 23) u87 87)⟩,⟨⟨Z1002,Z5237,Z1002,Z1002⟩,⟨(R Z2099 u120 120),Z5761,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R (R (R Z4785 u23 23) u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5268 u100 100),Z1108,Z1108⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R Z5809 u100 100),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3412⟩,⟨⟨Z262,(R Z4941 u84 84),Z262,Z262⟩,⟨(R u92 Z1347 92),(R Z5395 u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u113 Z2557 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3674⟩,⟨⟨Z480,Z5045,Z480,Z480⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z5557 u23 23) u87 87) u100 100),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7465,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z3884⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5157 u78 78) u100 100),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1991 u110 110),Z5671,(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u45 Z3108 45),Z4536⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1147 u94 94),Z5306,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2251 43),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3462⟩,⟨⟨Z300,(R (R Z4974 u23 23) u87 87),Z300,Z300⟩,⟨(R u92 Z1440 92),(R (R Z5426 u23 23) u87 87),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u60 Z2637 60),(R (R Z7300 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3719⟩,⟨⟨(R u43 Z516 43),(R (R Z5075 u78 78) u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1754,Z5588,Z1754,Z1754⟩,⟨(R u113 Z2928 113),(R (R Z7658 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4075⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2043 u111 111),Z5701,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3163,(R (R Z4737 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4887,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5343 u84 84) u100 100),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6874,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3564⟩,⟨⟨Z356,Z4995,Z356,Z356⟩,⟨Z1510,(R (R Z5514 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u113 Z2714 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩,⟨⟨Z565,(R (R (R (R Z5106 u23 23) u78 78) u87 87) u100 100),Z565,Z565⟩,⟨(R u107 Z1830 107),Z5610,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2978,Z7819,Z2978,Z2978⟩,(R (R Z4279 u84 84) u100 100)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5223 u23 23) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2064,Z5731,Z2064,Z2064⟩,(R u128 Z3239 128),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4920 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,(R Z5368 u84 84),Z1292,Z1292⟩,⟨(R u113 Z2515 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩,⟨⟨(R Z429 u41 41),Z5015,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨Z1588,(R (R Z5534 u23 23) u87 87),Z1588,Z1588⟩,⟨Z2777,(R (R Z7388 u16 16) u80 80),Z2777,Z2777⟩,Z3862⟩,⟨⟨(R u45 Z628 45),(R Z5127 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1953,Z5642,Z1953,Z1953⟩,(R u60 (R u43 Z3009 43) 60),(R (R Z4402 u23 23) u87 87)⟩,⟨⟨(R Z1065 u23 23),Z5241,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2175,Z5768,Z2175,Z2175⟩,Z3323,(R (R Z4790 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4799 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u87 87),(R Z5249 u100 100),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z2202 u105 105) u110 110),Z5782,(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,Z3328⟩,⟨⟨(R u65 Z227 65),Z4925,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1306,(R Z5375 u84 84),Z1306,Z1306⟩,⟨(R u49 Z2526 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨(R Z455 u105 105),(R Z5023 u100 100),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1602,(R (R Z5541 u23 23) u87 87),Z1602,Z1602⟩,⟨(R Z2783 u120 120),(R (R Z7402 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3873⟩,⟨⟨(R u109 Z659 109),(R Z5133 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1967 u46 46),(R Z5654 u100 100),(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R u107 Z3044 107),Z4430⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4831,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R Z5280 u100 100),Z1127,Z1127⟩,⟨(R u107 Z2240 107),Z5826,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3434⟩,⟨⟨Z277,(R (R Z4952 u23 23) u87 87),Z277,Z277⟩,⟨Z1360,(R Z5407 u84 84),Z1360,Z1360⟩,⟨(R u113 Z2602 113),Z7233,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3683⟩,⟨⟨Z495,(R Z5058 u78 78),Z495,Z495⟩,⟨(R u128 (R u92 Z1658 92) 128),(R (R Z5564 u23 23) u87 87),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u56 Z2847 56),(R (R Z7531 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R Z3985 u84 84)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5164 u78 78) u100 100),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z2018 u47 47),(R Z5679 u100 100),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R u45 Z3119 45),Z4557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4853,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1215,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1215,Z1215⟩,⟨(R (R Z2294 u100 100) u124 124),Z6781,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3488⟩,⟨⟨Z333,Z4981,Z333,Z333⟩,⟨(R (R u92 Z1462 92) u124 124),Z5436,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u60 Z2648 60),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3756⟩,⟨⟨(R u43 Z530 43),(R (R Z5083 u78 78) u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1777,Z5596,Z1777,Z1777⟩,⟨(R u60 Z2947 60),(R (R Z7769 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4144 u78 78)⟩,⟨⟨Z907,(R (R Z5199 u84 84) u100 100),Z907,Z907⟩,⟨Z2050,Z5711,Z2050,Z2050⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),Z4743⟩⟩,⟨⟨⟨Z160,(R (R Z4905 u78 78) u84 84),Z160,Z160⟩,⟨Z1266,(R Z5350 u84 84),Z1266,Z1266⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,Z3574⟩,⟨⟨Z383,Z5002,Z383,Z383⟩,⟨(R Z1517 u94 94),(R (R Z5521 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2726 113),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3829⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1861,(R Z5617 u100 100),Z1861,Z1861⟩,Z2991,(R Z4294 u84 84)⟩,⟨⟨Z990,(R (R Z5228 u23 23) u87 87),Z990,Z990⟩,⟨(R u56 Z2069 56),Z5738,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u128 Z3293 128),Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4816 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,Z5257,Z1096,Z1096⟩,⟨(R (R Z2206 u105 105) u110 110),(R Z5794 u100 100),(R (R Z2206 u105 105) u110 110),(R (R Z2206 u105 105) u110 110)⟩,Z3372⟩,⟨⟨(R u65 Z237 65),Z4930,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,(R (R Z5382 u84 84) u100 100),Z1317,Z1317⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3652⟩,⟨⟨Z470,Z5029,Z470,Z470⟩,⟨Z1610,(R (R Z5545 u23 23) u87 87),Z1610,Z1610⟩,⟨Z2787,Z7429,Z2787,Z2787⟩,Z3877⟩,⟨⟨(R Z665 u78 78),(R Z5140 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,(R (R u60 Z3073 60) u64 64),Z4476⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4838,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,Z5290,Z1137,Z1137⟩,⟨(R u43 Z2244 43),Z5862,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3451⟩,⟨⟨Z289,(R (R Z4967 u23 23) u87 87),Z289,Z289⟩,⟨(R Z1385 u28 28),(R (R Z5419 u23 23) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2612 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3707⟩,⟨⟨Z505,(R (R Z5064 u78 78) u100 100),Z505,Z505⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5571 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7601 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4006⟩,⟨⟨(R Z776 u111 111),(R Z5170 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z2028,Z5686,Z2028,Z2028⟩,(R u109 Z3141 109),Z4563⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4859 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1219 56),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),Z6801,(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47)⟩,Z3517⟩,⟨⟨(R Z347 u87 87),Z4985,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1466,Z5487,Z1466,Z1466⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩,Z3761⟩,⟨⟨(R u107 Z547 107),(R Z5089 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1781 u100 100),Z5600,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u60 Z2958 60),(R (R Z7782 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4188 u78 78)⟩,⟨⟨(R Z930 u84 84),(R Z5206 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u56 Z2055 56),(R Z5719 u100 100),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z3209 u94 94) u110 110),Z4750⟩⟩,⟨⟨⟨Z178,(R Z4909 u78 78),Z178,Z178⟩,⟨Z1278,(R (R Z5354 u84 84) u100 100),Z1278,Z1278⟩,⟨(R u113 Z2508 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩,⟨⟨Z392,Z5006,Z392,Z392⟩,⟨Z1575,(R (R Z5525 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u56 Z2747 56),(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3842⟩,⟨⟨(R u92 Z605 92),(R (R Z5118 u78 78) u100 100),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u45 Z1892 45),Z5625,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2995 u124 124),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨Z996,(R (R Z5234 u23 23) u87 87),Z996,Z996⟩,⟨Z2090,Z5752,Z2090,Z2090⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4821 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z5261,Z1102,Z1102⟩,⟨(R u43 Z2222 43),(R Z5800 u100 100),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3395⟩,⟨⟨Z256,(R (R (R Z4938 u23 23) u84 84) u87 87),Z256,Z256⟩,⟨(R u92 Z1335 92),(R (R Z5388 u84 84) u100 100),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u113 Z2554 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3658⟩,⟨⟨Z476,Z5040,Z476,Z476⟩,⟨(R Z1619 u87 87),(R (R (R Z5551 u23 23) u87 87) u100 100),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2830,(R (R Z7457 u30 30) u94 94),Z2830,Z2830⟩,Z3881⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5146 u78 78),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1985,Z5664,Z1985,Z1985⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64),Z4510⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4843,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1144,Z5298,Z1144,Z1144⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6726,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3456⟩,⟨⟨(R Z297 u78 78),(R (R Z4971 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1394 92),(R (R Z5423 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2617 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3713⟩,⟨⟨(R Z510 u78 78),(R Z5071 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5580 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2911 49),(R (R Z7655 u30 30) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z4048⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2035,Z5696,Z2035,Z2035⟩,(R u109 Z3150 109),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4875 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5340 u84 84),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R Z6848 u30 30) u94 94),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111)⟩,Z3555⟩,⟨⟨(R Z352 u87 87),Z4991,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1491 u30 30),(R (R Z5511 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2708 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z1792 43),Z5607,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u60 Z2962 60),Z7803,(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4236⟩,⟨⟨Z934,Z5211,Z934,Z934⟩,⟨Z2060,Z5725,Z2060,Z2060⟩,(R (R Z3235 u47 47) u64 64),(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4914 u78 78),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1284,(R Z5363 u84 84),Z1284,Z1284⟩,⟨(R u113 Z2512 113),(R (R Z6973 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3609⟩,⟨⟨(R Z404 u80 80),(R Z5012 u100 100),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1582,(R (R Z5531 u23 23) u87 87),Z1582,Z1582⟩,⟨Z2754,(R (R Z7383 u16 16) u80 80),Z2754,Z2754⟩,Z3859⟩,⟨⟨Z618,(R Z5122 u78 78),Z618,Z618⟩,⟨(R u109 Z1931 109),Z5637,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u60 (R u43 Z3002 43) 60),(R (R Z4378 u23 23) u87 87)⟩,⟨⟨Z1005,(R Z5238 u100 100),Z1005,Z1005⟩,⟨(R (R Z2100 u100 100) u120 120),Z5762,(R (R Z2100 u100 100) u120 120),(R (R Z2100 u100 100) u120 120)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z4786 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z5269,Z1111,Z1111⟩,⟨(R u107 Z2228 107),(R Z5816 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3417⟩,⟨⟨Z263,(R (R Z4943 u84 84) u100 100),Z263,Z263⟩,⟨(R u92 Z1348 92),(R Z5396 u84 84),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u113 Z2558 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩,⟨⟨Z483,Z5049,Z483,Z483⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5558 u23 23) u87 87) u100 100),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2837 u87 87) u120 120),Z7479,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z3885⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5158 u78 78) u100 100),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1993 u110 110),(R Z5672 u100 100),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u45 Z3111 45),Z4545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4849,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,Z5312,Z1201,Z1201⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6771 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3463⟩,⟨⟨Z309,(R (R Z4977 u23 23) u87 87),Z309,Z309⟩,⟨(R u92 Z1442 92),(R (R Z5429 u23 23) u87 87),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7301 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3722⟩,⟨⟨(R u43 Z519 43),(R (R Z5076 u78 78) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1755,(R Z5589 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2934 113),Z7664,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z2044 u111 111),Z5707,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R (R Z3179 u46 46) u64 64),Z4738⟩⟩,⟨⟨⟨Z139,Z4892,Z139,Z139⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5344 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6885 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3566⟩,⟨⟨Z359,Z4996,Z359,Z359⟩,⟨(R Z1513 u94 94),(R (R Z5515 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2718 113),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3823⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1833 u100 100),Z5611,(R Z1833 u100 100),(R Z1833 u100 100)⟩,Z2979,(R (R Z4280 u84 84) u100 100)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5224 u23 23) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u56 Z2065 56),Z5732,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u128 Z3241 128),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4921 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1293,(R Z5371 u84 84),Z1293,Z1293⟩,⟨(R u113 Z2517 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩,⟨⟨(R u65 Z437 65),Z5016,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1591,(R (R Z5535 u23 23) u87 87),Z1591,Z1591⟩,⟨Z2778,(R (R Z7389 u16 16) u80 80),Z2778,Z2778⟩,Z3863⟩,⟨⟨(R u45 Z631 45),(R (R Z5129 u78 78) u100 100),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,(R u43 Z3018 43),(R (R Z4403 u23 23) u87 87)⟩,⟨⟨Z1076,Z5242,Z1076,Z1076⟩,⟨(R (R Z2176 u41 41) u46 46),Z5773,(R (R Z2176 u41 41) u46 46),(R (R Z2176 u41 41) u46 46)⟩,Z3324,(R Z4791 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4813 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z5250,Z1093,Z1093⟩,⟨(R (R Z2203 u105 105) u110 110),Z5788,(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,Z3337⟩,⟨⟨(R u65 Z231 65),Z4926,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R Z5376 u84 84),Z1307,Z1307⟩,⟨(R u49 Z2528 49),Z7023,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨Z459,(R Z5024 u100 100),Z459,Z459⟩,⟨Z1604,(R (R (R Z5542 u23 23) u87 87) u100 100),Z1604,Z1604⟩,⟨(R Z2784 u120 120),Z7406,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3874⟩,⟨⟨(R u109 Z660 109),(R Z5136 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1970,Z5655,Z1970,Z1970⟩,(R u107 Z3045 107),Z4432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5283 u100 100),Z1128,Z1128⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5837,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3436⟩,⟨⟨Z283,Z4955,Z283,Z283⟩,⟨Z1371,(R Z5410 u84 84),Z1371,Z1371⟩,⟨(R u113 Z2603 113),Z7234,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩,⟨⟨Z499,(R (R (R Z5059 u23 23) u78 78) u87 87),Z499,Z499⟩,⟨(R u128 Z1660 128),(R (R Z5565 u23 23) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u56 Z2853 56),(R (R Z7534 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z3987 u84 84)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5165 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z2020 u47 47),Z5680,(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R u45 Z3121 45),Z4559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1216 56),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2309 45),(R (R Z6784 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3493⟩,⟨⟨Z335,(R Z4982 u100 100),Z335,Z335⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),Z5438,(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7314 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z3758⟩,⟨⟨(R u43 Z531 43),(R (R Z5086 u78 78) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1778 u100 100),Z5597,(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u60 Z2949 60),(R (R Z7772 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4170 u78 78)⟩,⟨⟨Z908,(R Z5200 u84 84),Z908,Z908⟩,⟨Z2051,Z5712,Z2051,Z2051⟩,(R u128 Z3185 128),Z4744⟩⟩,⟨⟨⟨Z161,(R Z4906 u78 78),Z161,Z161⟩,⟨Z1267,(R Z5351 u84 84),Z1267,Z1267⟩,⟨(R u49 Z2505 49),(R (R Z6926 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨Z386,(R Z5003 u100 100),Z386,Z386⟩,⟨Z1518,(R (R Z5522 u23 23) u87 87),Z1518,Z1518⟩,⟨Z2734,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z2734,Z2734⟩,Z3830⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5114 u23 23) u78 78) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1862,(R Z5619 u100 100),Z1862,Z1862⟩,Z2992,(R Z4295 u84 84)⟩,⟨⟨Z992,(R (R Z5229 u23 23) u87 87),Z992,Z992⟩,⟨Z2077,Z5741,Z2077,Z2077⟩,(R u128 Z3294 128),Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4817 u23 23) u87 87) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z5258,Z1098,Z1098⟩,⟨(R u43 Z2212 43),(R Z5795 u100 100),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3378⟩,⟨⟨(R u65 Z239 65),Z4932,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R (R Z5383 u84 84) u100 100),Z1327,Z1327⟩,⟨(R u113 Z2551 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3653⟩,⟨⟨Z471,Z5034,Z471,Z471⟩,⟨Z1611,(R (R Z5546 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u56 Z2793 56),(R (R Z7435 u30 30) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3878⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5141 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1979,Z5661,Z1979,Z1979⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4494⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4840 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5293,Z1140,Z1140⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6715 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3452⟩,⟨⟨Z292,(R (R Z4968 u23 23) u87 87),Z292,Z292⟩,⟨(R u92 Z1387 92),(R (R Z5420 u23 23) u87 87),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u113 Z2613 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3708⟩,⟨⟨(R Z506 u78 78),(R Z5065 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5575 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7602 u30 30) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,Z4010⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5171 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2029,Z5687,Z2029,Z2029⟩,(R u109 Z3143 109),Z4685⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1220 56),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2325 109),Z6804,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3525⟩,⟨⟨(R Z349 u87 87),Z4986,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1477,Z5502,Z1477,Z1477⟩,⟨(R u49 Z2688 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3762⟩,⟨⟨(R u107 Z548 107),(R (R Z5093 u78 78) u100 100),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1782,Z5601,Z1782,Z1782⟩,⟨(R u60 Z2959 60),(R (R Z7787 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4229⟩,⟨⟨(R Z931 u84 84),(R Z5207 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2056,(R Z5720 u100 100),Z2056,Z2056⟩,Z3211,(R (R Z4752 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4910 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1279,(R Z5358 u84 84),Z1279,Z1279⟩,⟨(R u113 Z2509 113),Z6947,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩,⟨⟨(R Z400 u80 80),Z5007,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1576,(R (R Z5526 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u56 Z2748 56),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3847⟩,⟨⟨(R u92 Z607 92),(R Z5119 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u109 Z1918 109),Z5630,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2996 u124 124),(R (R Z4373 u23 23) u87 87)⟩,⟨⟨Z999,Z5235,Z999,Z999⟩,⟨(R (R Z2096 u100 100) u120 120),(R Z5753 u100 100),(R (R Z2096 u100 100) u120 120),(R (R Z2096 u100 100) u120 120)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4824 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5263,Z1105,Z1105⟩,⟨(R u43 Z2223 43),(R Z5801 u100 100),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3399⟩,⟨⟨Z258,(R Z4939 u84 84),Z258,Z258⟩,⟨(R u92 Z1336 92),(R (R Z5389 u84 84) u100 100),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3671⟩,⟨⟨Z477,Z5041,Z477,Z477⟩,⟨(R Z1620 u87 87),(R (R (R Z5553 u23 23) u87 87) u100 100),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R Z2834 u120 120),(R (R Z7458 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3882⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z5147 u78 78),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1988,Z5665,Z1988,Z1988⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4526⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4844,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1145 u94 94),Z5301,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z6732 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3458⟩,⟨⟨(R Z298 u78 78),(R (R Z4972 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1395 92),(R (R Z5424 u23 23) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2626,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z2626,Z2626⟩,Z3715⟩,⟨⟨(R Z511 u78 78),(R Z5072 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1731,(R (R Z5586 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2921 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4066 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2038,Z5697,Z2038,Z2038⟩,(R u109 Z3151 109),Z4734⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5341 u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2435,(R (R Z6850 u30 30) u94 94),Z2435,Z2435⟩,Z3559⟩,⟨⟨Z353,(R Z4993 u100 100),Z353,Z353⟩,⟨Z1492,(R (R (R Z5512 u23 23) u87 87) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2712 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3771⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1827 107),(R Z5608 u100 100),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2965,Z7804,Z2965,Z2965⟩,(R Z4270 u84 84)⟩,⟨⟨(R Z959 u23 23),Z5221,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u56 Z2061 56),Z5727,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R Z3236 u47 47) u64 64),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4916 u78 78),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1286,(R (R Z5364 u84 84) u100 100),Z1286,Z1286⟩,⟨(R u113 Z2513 113),Z6977,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩,⟨⟨(R Z405 u80 80),Z5013,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1584,(R (R Z5532 u23 23) u87 87),Z1584,Z1584⟩,⟨Z2768,(R (R Z7385 u16 16) u80 80),Z2768,Z2768⟩,Z3860⟩,⟨⟨(R u45 Z622 45),(R Z5125 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1939,Z5638,Z1939,Z1939⟩,(R u60 (R u43 Z3005 43) 60),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨Z1008,Z5239,Z1008,Z1008⟩,⟨(R (R Z2101 u100 100) u120 120),Z5763,(R (R Z2101 u100 100) u120 120),(R (R Z2101 u100 100) u120 120)⟩,Z3317,(R Z4787 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5270,Z1114,Z1114⟩,⟨(R u107 Z2229 107),Z5818,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3418⟩,⟨⟨Z267,(R Z4947 u84 84),Z267,Z267⟩,⟨(R u92 Z1349 92),(R Z5401 u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u49 Z2576 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3677⟩,⟨⟨Z484,Z5050,Z484,Z484⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5559 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7492 u30 30) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,Z3886⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5159 u78 78) u100 100),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1994 u110 110),(R Z5673 u100 100),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u45 Z3113 45),Z4546⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4850 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1212,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1212,Z1212⟩,⟨(R u107 Z2269 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3464⟩,⟨⟨Z328,(R (R Z4978 u23 23) u87 87),Z328,Z328⟩,⟨(R u92 Z1445 92),(R (R Z5430 u23 23) u87 87),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7302 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3733⟩,⟨⟨(R u43 Z521 43),(R (R Z5077 u78 78) u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1756,Z5591,Z1756,Z1756⟩,⟨(R u113 Z2937 113),Z7678,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z883,(R Z5196 u84 84),Z883,Z883⟩,⟨(R Z2046 u111 111),(R Z5708 u100 100),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4739⟩⟩,⟨⟨⟨Z141,Z4897,Z141,Z141⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5345 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6908 u30 30) u94 94),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3569⟩,⟨⟨Z365,Z4997,Z365,Z365⟩,⟨(R Z1514 u94 94),(R (R Z5516 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2719 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3826⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,Z2982,(R Z4282 u84 84)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5225 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u56 Z2066 56),Z5733,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u128 Z3244 128),(R Z4768 u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4922,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1301,(R Z5372 u84 84),Z1301,Z1301⟩,⟨(R u113 Z2518 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩,⟨⟨(R u65 Z440 65),Z5020,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1598 u23 23),(R (R Z5536 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨Z2780,(R (R Z7390 u16 16) u80 80),Z2780,Z2780⟩,Z3864⟩,⟨⟨(R u45 Z633 45),(R Z5130 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1962,Z5646,Z1962,Z1962⟩,(R u107 Z3037 107),(R (R Z4413 u23 23) u87 87)⟩,⟨⟨Z1077,Z5245,Z1077,Z1077⟩,⟨(R (R Z2177 u41 41) u46 46),Z5774,(R (R Z2177 u41 41) u46 46),(R (R Z2177 u41 41) u46 46)⟩,Z3325,(R Z4794 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4814 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1094 u87 87),Z5253,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z2204 u105 105) u110 110),(R Z5789 u100 100),(R (R Z2204 u105 105) u110 110),(R (R Z2204 u105 105) u110 110)⟩,Z3339⟩,⟨⟨(R u65 Z232 65),(R Z4928 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1315,(R Z5377 u84 84),Z1315,Z1315⟩,⟨(R u49 Z2529 49),Z7032,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3637⟩,⟨⟨Z460,(R Z5027 u100 100),Z460,Z460⟩,⟨Z1605,(R (R Z5543 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2785,(R (R Z7414 u30 30) u94 94),Z2785,Z2785⟩,Z3875⟩,⟨⟨(R u109 Z663 109),(R Z5137 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1972,Z5656,Z1972,Z1972⟩,(R Z3047 u124 124),Z4450⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4836,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1131,(R Z5284 u100 100),Z1131,Z1131⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,Z3437⟩,⟨⟨Z285,Z4965,Z285,Z285⟩,⟨(R Z1383 u28 28),(R Z5417 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2604 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3686⟩,⟨⟨Z500,(R Z5060 u78 78),Z500,Z500⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R Z5566 u23 23) u87 87),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7569 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3998⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5166 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z2021 u47 47),Z5681,(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u109 Z3134 109),Z4560⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4857,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1217 56),(R (R (R (R Z5331 u23 23) u84 84) u87 87) u100 100),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2310 45),Z6788,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3500⟩,⟨⟨Z341,Z4983,Z341,Z341⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),Z5441,(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7315 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z3759⟩,⟨⟨(R u107 Z542 107),(R (R Z5087 u78 78) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1779 u100 100),Z5598,(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u60 Z2950 60),(R (R Z7774 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R Z4172 u78 78)⟩,⟨⟨Z926,(R Z5202 u84 84),Z926,Z926⟩,⟨(R u56 Z2052 56),(R Z5717 u100 100),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u128 Z3186 128),Z4745⟩⟩,⟨⟨⟨Z164,(R (R (R Z4907 u23 23) u78 78) u87 87),Z164,Z164⟩,⟨Z1275,(R Z5352 u84 84),Z1275,Z1275⟩,⟨(R u113 Z2506 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3578⟩,⟨⟨Z389,Z5004,Z389,Z389⟩,⟨Z1572,(R (R (R Z5523 u23 23) u87 87) u100 100),Z1572,Z1572⟩,⟨(R u56 Z2736 56),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3831⟩,⟨⟨(R u92 Z594 92),(R Z5115 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1863,(R Z5623 u100 100),Z1863,Z1863⟩,(R Z2993 u124 124),(R Z4296 u84 84)⟩,⟨⟨Z993,(R (R Z5230 u23 23) u87 87),Z993,Z993⟩,⟨Z2079,Z5745,Z2079,Z2079⟩,(R u128 Z3300 128),(R Z4775 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4818 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,(R Z5259 u100 100),Z1099,Z1099⟩,⟨(R u43 Z2213 43),(R Z5796 u100 100),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3393⟩,⟨⟨Z247,Z4935,Z247,Z247⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5384 u84 84) u100 100),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u113 Z2552 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3654⟩,⟨⟨Z472,Z5035,Z472,Z472⟩,⟨Z1614,(R (R Z5549 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u56 Z2795 56),(R (R Z7453 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3879⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5142 u78 78),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨Z1981,Z5662,Z1981,Z1981⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),Z4496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1142 u94 94),Z5296,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2246 43),Z6717,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3454⟩,⟨⟨(R Z294 u78 78),(R (R Z4969 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1388 92),(R (R Z5421 u23 23) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u113 Z2614 113),Z7288,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3710⟩,⟨⟨(R Z507 u78 78),(R Z5066 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5576 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7609,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,Z4012⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2032,Z5691,Z2032,Z2032⟩,(R u109 Z3145 109),Z4687⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1221 56),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2326 109),(R (R Z6820 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3531⟩,⟨⟨(R Z350 u87 87),Z4989,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1489 u30 30),(R (R Z5509 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2692 49),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3763⟩,⟨⟨(R u107 Z551 107),(R Z5101 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1784,Z5603,Z1784,Z1784⟩,⟨(R u60 Z2960 60),(R (R Z7789 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩,Z4231⟩,⟨⟨(R Z932 u84 84),(R (R Z5208 u23 23) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u56 Z2057 56),(R Z5723 u100 100),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R (R Z3232 u47 47) u64 64),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4912 u78 78) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1281,(R Z5361 u84 84),Z1281,Z1281⟩,⟨(R u113 Z2510 113),Z6954,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3595⟩,⟨⟨(R Z401 u80 80),Z5010,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1578,(R (R Z5527 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u56 Z2749 56),(R (R Z7377 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3854⟩,⟨⟨(R u92 Z611 92),(R Z5120 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u109 Z1924 109),Z5631,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2998 u124 124),(R (R Z4374 u23 23) u87 87)⟩,⟨⟨Z1001,Z5236,Z1001,Z1001⟩,⟨(R (R Z2098 u100 100) u120 120),(R Z5754 u100 100),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,(R u128 (R Z3313 u124 124) 128),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4825 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z5266,Z1107,Z1107⟩,⟨(R u43 Z2224 43),(R Z5805 u100 100),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3403⟩,⟨⟨Z261,(R Z4940 u84 84),Z261,Z261⟩,⟨(R u92 Z1337 92),(R Z5391 u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u113 Z2556 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩,⟨⟨Z478,Z5042,Z478,Z478⟩,⟨Z1625,(R (R (R Z5554 u23 23) u87 87) u100 100),Z1625,Z1625⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7459 u30 30) u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3883⟩,⟨⟨Z724,(R Z5149 u78 78),Z724,Z724⟩,⟨(R Z1990 u110 110),Z5666,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z3105,Z4534⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1146 u94 94),Z5305,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6767 u16 16) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3460⟩,⟨⟨(R Z299 u78 78),(R (R Z4973 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1412,(R (R Z5425 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7299 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3716⟩,⟨⟨Z512,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z512,Z512⟩,⟨Z1742,Z5587,Z1742,Z1742⟩,⟨(R u113 Z2924 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4073⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2041,Z5700,Z2041,Z2041⟩,Z3158,(R Z4735 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5342 u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z6851 u30 30) u94 94),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3560⟩,⟨⟨Z354,Z4994,Z354,Z354⟩,⟨Z1509,(R (R Z5513 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u113 Z2713 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1828 107),Z5609,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2971,Z7805,Z2971,Z2971⟩,(R (R Z4277 u84 84) u100 100)⟩,⟨⟨Z982,(R (R Z5222 u23 23) u87 87),Z982,Z982⟩,⟨(R u56 Z2063 56),Z5730,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u128 Z3238 128),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4919 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1287,(R Z5365 u84 84),Z1287,Z1287⟩,⟨(R u113 Z2514 113),Z6978,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩,⟨⟨(R u1 Z414 1),Z5014,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1585,(R (R (R Z5533 u23 23) u87 87) u100 100),Z1585,Z1585⟩,⟨Z2769,(R (R Z7386 u16 16) u80 80),Z2769,Z2769⟩,Z3861⟩,⟨⟨(R u45 Z627 45),(R Z5126 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,(R u60 (R u43 Z3007 43) 60),(R (R Z4401 u23 23) u87 87)⟩,⟨⟨Z1042,Z5240,Z1042,Z1042⟩,⟨Z2155,Z5767,Z2155,Z2155⟩,Z3321,(R Z4788 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4829 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1121 u30 30),(R Z5277 u100 100),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u107 Z2230 107),Z5821,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3432⟩,⟨⟨Z270,(R Z4950 u84 84),Z270,Z270⟩,⟨Z1353,(R Z5402 u84 84),Z1353,Z1353⟩,⟨(R u49 Z2579 49),(R (R Z7218 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩,⟨⟨Z488,Z5056,Z488,Z488⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5560 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u56 Z2841 56),(R (R Z7503 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3981⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5160 u78 78) u100 100),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1995 u110 110),(R Z5674 u100 100),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u45 Z3115 45),Z4547⟩⟩,⟨⟨⟨Z87,Z4851,Z87,Z87⟩,⟨Z1213,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1213,Z1213⟩,⟨(R u107 Z2272 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3465⟩,⟨⟨Z330,Z4979,Z330,Z330⟩,⟨(R u92 Z1451 92),Z5432,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7305 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3735⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5079 u78 78) u84 84) u100 100),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1774,Z5592,Z1774,Z1774⟩,⟨(R Z2942 u105 105),(R (R Z7701 u30 30) u94 94),(R Z2942 u105 105),(R Z2942 u105 105)⟩,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z894,(R Z5197 u84 84),Z894,Z894⟩,⟨(R Z2048 u111 111),Z5709,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4740⟩⟩,⟨⟨⟨Z158,Z4903,Z158,Z158⟩,⟨Z1254,(R Z5346 u84 84),Z1254,Z1254⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6919 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3570⟩,⟨⟨(R Z377 u16 16),Z5000,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1515 u94 94),(R (R Z5519 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2720 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3827⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,Z2989,(R Z4286 u84 84)⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5226 u23 23) u87 87) u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2067,Z5736,Z2067,Z2067⟩,(R u128 Z3246 128),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4923 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1304,(R (R Z5373 u84 84) u100 100),Z1304,Z1304⟩,⟨(R u113 Z2519 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩,⟨⟨(R u65 Z446 65),(R Z5021 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1599,(R (R Z5537 u23 23) u87 87),Z1599,Z1599⟩,⟨(R Z2781 u120 120),(R (R Z7392 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3866⟩,⟨⟨(R u45 Z634 45),(R Z5131 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1964 u46 46),Z5652,(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R u107 Z3041 107),(R (R Z4418 u23 23) u87 87)⟩,⟨⟨(R Z1089 u87 87),Z5246,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R (R Z2178 u41 41) u46 46),Z5777,(R (R Z2178 u41 41) u46 46),(R (R Z2178 u41 41) u46 46)⟩,Z3326,(R Z4797 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26364 ok26364)
