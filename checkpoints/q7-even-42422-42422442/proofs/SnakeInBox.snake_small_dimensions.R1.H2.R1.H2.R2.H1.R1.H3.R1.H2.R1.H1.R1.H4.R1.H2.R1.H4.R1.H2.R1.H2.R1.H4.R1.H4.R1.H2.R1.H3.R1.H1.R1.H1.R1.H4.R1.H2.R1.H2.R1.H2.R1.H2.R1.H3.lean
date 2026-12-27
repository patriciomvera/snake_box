import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s18647 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 837756396002066460) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 8560081961807954444302) (lf 57727649128487) (lf 57727649128487)) (lf 130306155323589) (lf 3252619)) (node (node (lf 110512261177481) (lf 810734802801426462) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390243469) (lf 129757942218856) (lf 97318390243469) (lf 97318390243469)) (lf 1728663) (lf 3408241)) (node (node (lf 79724190736521) (lf 7822347323339725979692) (lf 79724190736521) (lf 79724190736521)) (lf 99517749035156) (lf 1990851) (lf 94568939765804)) (node (node (lf 3959660571) (lf 129751499767816) (lf 3959660571) (lf 3959660571)) (lf 8523341855) (lf 8523735119) (lf 7822320286348798918672))) (node (node (node (lf 2483101701) (lf 819749693805658140) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 6567833605142233874452) (lf 128104447402149) (lf 128104447402149)) (lf 936862535504150670) (lf 3473695)) (node (node (lf 13624500363) (lf 7822194198753371848744) (lf 13624500363) (lf 13624500363)) (node (lf 2886000655) (lf 8560081973902582349860) (lf 2886000655) (lf 2886000655)) (lf 14564270233) (lf 3506557)) (node (node (lf 12013707411) (lf 7822257256844736544822) (lf 12013707411) (lf 12013707411)) (lf 135802505322663) (lf 1892455) (lf 684626310076760080)) (node (node (lf 87421577519247) (lf 6272559594774731063308) (lf 87421577519247) (lf 87421577519247)) (lf 117111747322053) (lf 1657385143260479536) (lf 6346391613663047041048))) (node (node (node (lf 2617319431) (lf 954863182198259740) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 127554489745446) (lf 129205167022219) (lf 129205167022219)) (lf 14027432137) (lf 3211577)) (node (node (lf 7527046280383705464964) (lf 837761898123837480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 8781442906086034505770) (lf 11879686313) (lf 11879686313)) (lf 2056347) (lf 878288798956634136)) (node (node (lf 117110136283269) (lf 954865384040333370) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 128108541542600) (lf 954842291477118992)) (node (node (lf 88255274414894044227608610) (lf 8560027917512914272268) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 57729259986953) (lf 7852433461) (lf 756688308737998872))) (node (node (node (lf 79791760605864921497911300) (lf 6862945487022662680606) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703013) (lf 134152230699056) (lf 3288703013) (lf 3288703013)) (lf 9003002018649834406084) (lf 3490127)) (node (node (lf 113810124955783) (lf 7379517379178834346028) (lf 113810124955783) (lf 113810124955783)) (lf 8929061901273685835922) (lf 1777873) (lf 112163272884252)) (node (node (lf 12282224791) (lf 15973638254) (lf 12282224791) (lf 12282224791)) (lf 483381) (lf 893029) (lf 6715389541134645952528)) (node (node (lf 88859811120682653817520134) (lf 91268994875406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5302231115) (lf 974953) (lf 7822257240352062128152)))) (node (node (node (node (lf 1597573) (lf 954849988058529820) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 8781587005880947834894) (lf 3288670245) (lf 3288670245)) (lf 130305886822541) (lf 3293449)) (node (node (lf 7379454317793297612932) (lf 819742002056183838) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 792728653582860428) (lf 134156257230956) (lf 792728653582860428) (lf 792728653582860428)) (lf 1108004269683425430) (lf 3506545)) (node (node (lf 114908697059465) (lf 7600878312461798129716) (lf 114908697059465) (lf 114908697059465)) (lf 1499191) (lf 7315693605) (lf 954870335600754742)) (node (node (lf 12550660251) (lf 6493992579054663139336) (lf 12550660251) (lf 12550660251)) (lf 105015911309471) (lf 16040935630) (lf 711652306021744664))) (node (node (node (lf 9463472261) (lf 927836086473162780) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 91270471270436) (lf 128104984289445) (lf 128104984289445)) (lf 44535523156041) (lf 3195173)) (node (node (lf 42333143965709) (lf 7379508369780556333096) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228177935) (lf 8707718976887310499876) (lf 4228177935) (lf 4228177935)) (lf 1007699) (lf 3441023)) (node (node (lf 1220629) (lf 7822320307239519846454) (lf 1220629) (lf 1220629)) (lf 1107986125593821334) (lf 15638257863) (lf 6715299469142098378768)) (node (node (lf 104464276209806) (lf 93467883945996) (lf 104464276209806) (lf 104464276209806)) (lf 117111747289221) (lf 111830139851395719213236274) (lf 7379409281792660979736))) (node (node (node (lf 11208302727) (lf 102263037575196) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 97867943788586) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 941365585509941392) (lf 3547567)) (node (node (lf 1171471) (lf 900812292907139112) (lf 1171471) (lf 1171471)) (node (lf 97318323159184) (lf 9003074050948594499626) (lf 97318323159184) (lf 97318323159184)) (lf 761941) (lf 918841536568459288)) (node (node (lf 954862087049461892) (lf 7822347340931912024140) (lf 954862087049461892) (lf 954862087049461892)) (lf 105015911276699) (lf 128108407095464) (lf 6641539514444890226704)) (node (node (lf 125905692598437) (lf 7231889365801174908940) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527527676485877828) (lf 134706416615604) (lf 7379472332187444281368))) (node (node (node (lf 110510650499207) (lf 756691607272882206) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315267629) (lf 114361960628286) (lf 7315267629) (lf 7315267629)) (lf 9003002017000365523092) (lf 3424597)) (node (node (lf 927828394321764490) (lf 819749698637578284) (lf 927828394321764490) (lf 927828394321764490)) (lf 3557187605) (lf 1892581) (lf 13087260700)) (node (node (lf 1677910025) (lf 1071984262045827155) (lf 1677910025) (lf 1677910025)) (lf 368669) (lf 7315497005) (lf 7600833256674315042832)) (node (node (lf 819747502366670982) (lf 129751902421006) (lf 819747502366670982) (lf 819747502366670982)) (lf 13893197963) (lf 1007675) (lf 7822320290746845429784)))) (node (node (node (node (lf 1597575) (lf 819747494782369820) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 97866467393556) (lf 7046766629) (lf 7046766629)) (lf 8707854109071898132620) (lf 3408153)) (node (node (lf 2885787659) (lf 7822338308443889827870) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 8707610890496253411364) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 729161) (lf 3424633)) (node (node (lf 114910844559501) (lf 7527172400960118521908) (lf 114910844559501) (lf 114910844559501)) (lf 3691307031) (lf 15638241477) (lf 107214866989114)) (node (node (lf 1946329101) (lf 8560036922513145774088) (lf 1946329101) (lf 1946329101)) (lf 565315) (lf 7449976881) (lf 819738698689249304))) (node (node (node (lf 10000375941) (lf 837768490630152220) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915957412) (lf 104464611000356) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436465169) (lf 3162407)) (node (node (lf 112709673787531) (lf 6863008542915004121128) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567259275278) (lf 8781713118765142343716) (lf 11142328850567259275278) (lf 11142328850567259275278)) (lf 104576584825608356753915930) (lf 878285499884830736)) (node (node (lf 46732801187861) (lf 7822347328837284118582) (lf 46732801187861) (lf 46732801187861)) (lf 3691323417) (lf 15503777959) (lf 711647907975233552)) (node (node (lf 319523) (lf 114358605185036) (lf 319523) (lf 319523)) (lf 8412670172895966150788) (lf 16846348531) (lf 711652312464211992))) (node (node (node (lf 13356032135) (lf 954875276826345500) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 127554758180906) (lf 26941055131661) (lf 26941055131661)) (lf 1728707) (lf 3424585)) (node (node (lf 5301739535) (lf 927833890671411240) (lf 5301739535) (lf 5301739535)) (node (lf 133602945179827) (lf 8707746012778725933118) (lf 133602945179827) (lf 133602945179827)) (lf 761885) (lf 107212585287704)) (node (node (lf 3691241495) (lf 950349690724188172) (lf 3691241495) (lf 3691241495)) (lf 102816351084699) (lf 16846266603) (lf 6641584550441164013584)) (node (node (lf 125906229502117) (lf 7231916387398939181068) (lf 125906229502117) (lf 125906229502117)) (lf 128106595147913) (lf 134705476960436) (lf 774702707247513624))) (node (node (node (lf 84122371432581) (lf 7527046288075924013086) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 134153170223166) (lf 59926403915789) (lf 59926403915789)) (lf 974871) (lf 3359063)) (node (node (lf 9346855575561) (lf 837764097147093036) (lf 9346855575561) (lf 9346855575561)) (lf 958517) (lf 1876131) (lf 954870333990141982)) (node (node (lf 119307280490633) (lf 6124949611188743929864) (lf 119307280490633) (lf 119307280490633)) (lf 34638576148511) (lf 1067481769849749676) (lf 7379508356586416799760)) (node (node (lf 1035927981061849222) (lf 8560027918612425900046) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 44535388872717) (lf 138004951548090) (lf 918817895323631640)))) (node (node (node (node (lf 1335443) (lf 927833887449874460) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 134150351650836) (lf 57727649128457) (lf 57727649128457)) (lf 100949364644900102929465358) (lf 3440925)) (node (node (lf 13624254603) (lf 6715389554328785485864) (lf 13624254603) (lf 13624254603)) (node (lf 3288653839) (lf 8560054952304818077732) (lf 3288653839) (lf 3288653839)) (lf 14564368585) (lf 3375485)) (node (node (lf 936845489248256136) (lf 7822338320538517733428) (lf 936845489248256136) (lf 936845489248256136)) (lf 105015642841239) (lf 15906676901) (lf 954875284275494988)) (node (node (lf 10551960982613777399830) (lf 8707908112678497615880) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1613893) (lf 7315726385) (lf 927825091356753944))) (node (node (node (lf 13221666949) (lf 954862082686615580) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 134151425392676) (lf 1400875) (lf 1400875)) (lf 14027448525) (lf 3457327)) (node (node (lf 112711552868493) (lf 819747499614322728) (lf 112711552868493) (lf 112711552868493)) (node (lf 401449) (lf 7231916403891613597738) (lf 401449) (lf 401449)) (lf 1810587) (lf 918841536031588368)) (node (node (lf 117110136283283) (lf 7822338323837052616762) (lf 117110136283283) (lf 117110136283283)) (lf 434201) (lf 860201) (lf 819734300642738192)) (node (node (lf 1400995) (lf 134149814779916) (lf 1400995) (lf 1400995)) (lf 15503843527) (lf 2007157) (lf 6862945483724127797272))) (node (node (node (lf 40133852274697) (lf 116556688949276) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 114361021104176) (lf 59926403964965) (lf 59926403964965)) (lf 64327135043605) (lf 3490125)) (node (node (lf 87420906365063) (lf 7527082324569524437036) (lf 87420906365063) (lf 87420906365063)) (node (lf 6863008549520194945170) (lf 8781713156148537688168) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 778319) (lf 107214866432028)) (node (node (lf 12282175639) (lf 14161526846) (lf 12282175639) (lf 12282175639)) (lf 1126004372998078618) (lf 16846250155) (lf 7527028265980833103888)) (node (node (lf 8412526037914533249156) (lf 8707800028486463782924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8560262142083443769540) (lf 8523800631) (lf 6863008534118911098904))) (node (node (node (lf 110511187370117) (lf 6862999530218191224862) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577771) (lf 127557308317776) (lf 130304007577771) (lf 130304007577771)) (lf 2023641) (lf 3514795)) (node (node (lf 44531361882121) (lf 900814491930394668) (lf 44531361882121) (lf 44531361882121)) (lf 99517816152213) (lf 1892515) (lf 900827139132686376)) (node (node (lf 118757524684936) (lf 93467615510536) (lf 118757524684936) (lf 118757524684936)) (lf 69823216705567) (lf 1957999) (lf 819734305474789392)) (node (node (lf 22542605918217) (lf 7010510423617259749390) (lf 22542605918217) (lf 22542605918217)) (lf 114912724082885) (lf 14093884496544902398014) (lf 756691601501437980))))) (node (node (node (node (node (lf 1138821) (lf 900806791724777500) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 8707655914397899292686) (lf 2751782921) (lf 2751782921)) (lf 114912724033677) (lf 3514795)) (node (node (lf 110512261243017) (lf 6863008537417445982238) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577765) (lf 130857453863016) (lf 130304007577765) (lf 130304007577765)) (lf 2023623) (lf 3441009)) (node (node (lf 97316511015053) (lf 927836089694666796) (lf 97316511015053) (lf 97316511015053)) (lf 134152566751396) (lf 1990819) (lf 107213927465004)) (node (node (lf 3959676955) (lf 130851011411976) (lf 3959676955) (lf 3959676955)) (lf 12819325111) (lf 131407344877774) (lf 7822338300747308433424))) (node (node (node (lf 4630585349) (lf 837764092583575580) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 8560081965106489327636) (lf 97318121824393) (lf 97318121824393)) (lf 1071971074416623758) (lf 3490079)) (node (node (lf 7453250302387237781643) (lf 774711503340535848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449436199) (lf 8707655926492527198244) (lf 7449436199) (lf 7449436199)) (lf 1007709) (lf 3359103)) (node (node (lf 12013723795) (lf 837769594705231926) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 7047274535) (lf 6198790635077291409424)) (node (node (lf 105014032031887) (lf 6493920523659648335884) (lf 105014032031887) (lf 105014032031887)) (lf 112713432342661) (lf 1657385143260282928) (lf 6641539518842936737816))) (node (node (node (lf 2617368583) (lf 100064014286876) (lf 2617368583) (lf 2617368583)) (node (lf 837764100167843978) (lf 129753513033766) (lf 837764100167843978) (lf 837764100167843978)) (lf 114912724066449) (lf 3277113)) (node (node (lf 918828891648401546) (lf 7527172394363048755240) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390276241) (lf 9002803834970951778346) (lf 97318390276241) (lf 97318390276241)) (lf 1126020867216195738) (lf 756694357796782104)) (node (node (lf 810731505810817156) (lf 7822338331533634011208) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228341803) (lf 128108541542568) (lf 79173293146128)) (node (node (lf 88255274378863047984037892) (lf 8707601870102859120652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120437257) (lf 134706483601589) (lf 6641602569237720039448))) (node (node (node (lf 79791760605869319544422404) (lf 7379454321087469649950) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 104465550524466) (lf 26941055082509) (lf 26941055082509)) (lf 8117540287063797563540) (lf 3539279)) (node (node (lf 711647915559436422) (lf 7527091331768779194412) (lf 711647915559436422) (lf 711647915559436422)) (lf 1482805) (lf 14765719760) (lf 113262784528412)) (node (node (lf 12282159239) (lf 16376291444) (lf 12282159239) (lf 12282159239)) (lf 483373) (lf 893005) (lf 6862963493724590800912)) (node (node (lf 100616656707719) (lf 96766553096206) (lf 100616656707719) (lf 100616656707719)) (lf 13893214411) (lf 958569) (lf 837753102030815256)))) (node (node (node (node (lf 1138823) (lf 86869874556956) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 8781713106670514438158) (lf 26940786647049) (lf 26940786647049)) (lf 130306960629901) (lf 3375377)) (node (node (lf 7379454317793767399558) (lf 7822257243650597011486) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062946280693907620) (lf 134156391448686) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5973385289) (lf 3391859)) (node (node (lf 114910844559503) (lf 819754096684089396) (lf 114910844559503) (lf 114910844559503)) (lf 4228309043) (lf 6778560549) (lf 927848738104918074)) (node (node (lf 12550627475) (lf 8560027915313891016712) (lf 12550627475) (lf 12550627475)) (lf 105015844192414) (lf 16040902862) (lf 756688302966538264))) (node (node (node (lf 10000343173) (lf 954857684640038940) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 93469494558756) (lf 128104447385737) (lf 128104447385737)) (lf 5436465229) (lf 3260709)) (node (node (lf 42334217707533) (lf 7527082322370501181480) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600039) (lf 8707908128071660404772) (lf 7449600039) (lf 7449600039)) (lf 1007691) (lf 3473791)) (node (node (lf 29139004497941) (lf 7600977392753112088630) (lf 29139004497941) (lf 29139004497941)) (lf 1107989974220062870) (lf 15638257831) (lf 6862873421732043227152)) (node (node (lf 104464276177038) (lf 96766418878476) (lf 104464276177038) (lf 104464276177038)) (lf 7822338331541218279556) (lf 16577896691) (lf 7526983234382605828120))) (node (node (node (lf 13355786375) (lf 954873077803057180) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 104465013653546) (lf 1417261) (lf 1417261)) (lf 696403) (lf 3178821)) (node (node (lf 1140973575) (lf 7600977385056530694184) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 8707746005082144538672) (lf 1466419) (lf 1466419)) (lf 6241820701) (lf 927848735823216664)) (node (node (lf 954862087250813060) (lf 954875279644983372) (lf 954862087250813060) (lf 954862087250813060)) (lf 138001528610995) (lf 7315742763) (lf 6715326490739862650896)) (node (node (lf 99517145063557) (lf 8560054939110678544396) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485877768) (lf 134706416484532) (lf 7527046284777389129752))) (node (node (node (lf 92919001325703) (lf 6641602572536254922782) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 127556100358206) (lf 59926672416781) (lf 59926672416781)) (lf 680007) (lf 3473749)) (node (node (lf 927828394321764486) (lf 7379535393577343860780) (lf 927828394321764486) (lf 927828394321764486)) (lf 7852171315) (lf 1925349) (lf 900827138461597726)) (node (node (lf 1677893641) (lf 1099009165123027054) (lf 1677893641) (lf 1677893641)) (lf 1423169371576303644) (lf 130307900154029) (lf 7822194185559232315408)) (node (node (lf 1035927981128999074) (lf 130851414065166) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8634004080183119200394) (lf 8523833403) (lf 900803496814116888)))) (node (node (node (node (lf 1204363) (lf 837761893560287260) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 104463537258516) (lf 57727112224777) (lf 57727112224777)) (lf 8707854107422429315212) (lf 3424537)) (node (node (lf 9597722763) (lf 7822347315643144585246) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693858444) (lf 6494019616045590200356) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5973286937) (lf 3449251)) (node (node (lf 114910844559497) (lf 7600959377255090946100) (lf 114910844559497) (lf 114910844559497)) (lf 7986405415) (lf 15638241445) (lf 954873085252239432)) (node (node (lf 10478164980977407000588) (lf 8707610875103090622472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1614019) (lf 7449944145) (lf 837753097467166744))) (node (node (node (lf 11074117765) (lf 900818886352863260) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 127554355527716) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5436448841) (lf 3309863)) (node (node (lf 112711552835723) (lf 7379517376979811090472) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 8560054953404329705510) (lf 1450033) (lf 1450033)) (lf 1810643) (lf 107212047613968)) (node (node (lf 83418980840616371656237060) (lf 954863185017077814) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 450601) (lf 9076870068535266164902) (lf 756683904920027152)) (node (node (lf 352291) (lf 127552744914956) (lf 352291) (lf 352291)) (lf 5302198343) (lf 16577880243) (lf 6346436649659320827928))) (node (node (node (lf 7305658333200028598407) (lf 112158642372636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 129753781469226) (lf 59926672416811) (lf 59926672416811)) (lf 1990867) (lf 3457353)) (node (node (lf 5301854223) (lf 954855488435683368) (lf 5301854223) (lf 5301854223)) (node (lf 102816485367955) (lf 8707908142365311565886) (lf 102816485367955) (lf 102816485367955)) (lf 1810645) (lf 107212987154460)) (node (node (lf 10268893331) (lf 950356287794053132) (lf 10268893331) (lf 10268893331)) (lf 138001260109995) (lf 15906726091) (lf 6715371526736136437776)) (node (node (lf 6641602578041397330052) (lf 8560081960708442816524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128107132035269) (lf 2023543) (lf 6862999526919656341528))) (node (node (node (lf 92918464454789) (lf 7600833264370896437278) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234829) (lf 129755526299716) (lf 7315234829) (lf 7315234829)) (lf 103367511432038938879508502) (lf 3424599)) (node (node (lf 26939175854093) (lf 7527172396562072010796) (lf 26939175854093) (lf 26939175854093)) (lf 3557072917) (lf 1925351) (lf 107212987940894)) (node (node (lf 84122707067016) (lf 8559919828922833928200) (lf 84122707067016) (lf 84122707067016)) (lf 69823216705591) (lf 130307833036972) (lf 7822230214356251344912)) (node (node (lf 1384489) (lf 8707601871202370748430) (lf 1384489) (lf 1384489)) (lf 100344827939109294114947140) (lf 958573) (lf 7822347312344609701912)))) (node (node (node (node (lf 1597587) (lf 954855485616750620) (lf 1597587) (lf 1597587)) (node (lf 7046766601) (lf 6567779561946705330196) (lf 7046766601) (lf 7046766601)) (lf 100949364644900102929432590) (lf 3522845)) (node (node (lf 10403045515) (lf 6862963506918730334248) (lf 10403045515) (lf 10403045515)) (node (lf 7449485351) (lf 8707628904894762926116) (lf 7449485351) (lf 7449485351)) (lf 14564368537) (lf 3391869)) (node (node (lf 936845489248239752) (lf 918833288486420532) (lf 936845489248239752) (lf 936845489248239752)) (lf 135802505322675) (lf 16443547845) (lf 112163273293900)) (node (node (lf 10551960982613777399822) (lf 78074720927756) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 46734412161093) (lf 7315529777) (lf 954846689523630104))) (node (node (node (lf 13221798021) (lf 98964502642716) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 93469628776486) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14027448521) (lf 3424567)) (node (node (lf 112711552835717) (lf 7379535391378320605224) (lf 112711552835717) (lf 112711552835717)) (node (lf 401425) (lf 7674638261661448142890) (lf 401425) (lf 401425)) (lf 1728667) (lf 954870333050617872)) (node (node (lf 99516071190661) (lf 918836587021303866) (lf 99516071190661) (lf 99516071190661)) (lf 335897) (lf 7047028777) (lf 837748699420655632)) (node (node (lf 1466531) (lf 6125057699778824273932) (lf 1466531) (lf 1466531)) (lf 13893165191) (lf 7852679221) (lf 7379454317788934766616))) (node (node (node (lf 40134926016521) (lf 6346436652957855711262) (lf 40134926016521) (lf 40134926016521)) (node (lf 3020251149) (lf 127555160834096) (lf 3020251149) (lf 3020251149)) (lf 102762974726248130400632900) (lf 3359055)) (node (node (lf 113809185431687) (lf 7600869300864496861228) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929061901273753084066) (lf 9003074085033454960744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1040479) (lf 109964249595932)) (node (node (lf 10671546515) (lf 14161576004) (lf 10671546515) (lf 10671546515)) (lf 1126004372998013082) (lf 15772246187) (lf 7822176171160722800656)) (node (node (lf 8412526040113556504708) (lf 8707908114877520871436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7969930299079227113608) (lf 16577880247) (lf 7527091320773662916632))) (node (node (node (lf 110512261111941) (lf 7379508364282998194206) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119232770189) (lf 129756331606096) (lf 95119232770189) (lf 95119232770189)) (lf 1777815) (lf 3228003)) (node (node (lf 44533509398537) (lf 7600977387255553949740) (lf 44533509398537) (lf 44533509398537)) (lf 134702322573477) (lf 1990891) (lf 107213659029544)) (node (node (lf 118757524668552) (lf 96766150443016) (lf 118757524668552) (lf 118757524668552)) (lf 4228309023) (lf 8523735119) (lf 7527109330774125920272)) (node (node (lf 57727112241189) (lf 8781397854696597929998) (lf 57727112241189) (lf 57727112241189)) (lf 130306155323595) (lf 14093884496544365527102) (lf 774706000279355420))))) (node (node (node (node (node (lf 1204357) (lf 918821190502694940) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 8781442890692871716878) (lf 7046766631) (lf 7046766631)) (lf 130306155323533) (lf 3178761)) (node (node (lf 7379382255801213173892) (lf 7527091324072197799966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 134155988795496) (lf 130304007577741) (lf 130304007577741)) (lf 1630359) (lf 3457393)) (node (node (lf 114908697059469) (lf 954857687458938924) (lf 114908697059469) (lf 114908697059469)) (lf 134152566751380) (lf 8929278100447367282850) (lf 878304194132918326)) (node (node (lf 10671579283) (lf 134149546344456) (lf 10671579283) (lf 10671579283)) (lf 12819325087) (lf 16040935654) (lf 7822347307946563190800))) (node (node (node (lf 2483134469) (lf 900814488306286620) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 8707655917696434176020) (lf 128104447402121) (lf 128104447402121)) (lf 1071970524325265550) (lf 3522847)) (node (node (lf 1155085) (lf 6715425583125804515368) (lf 1155085) (lf 1155085)) (node (lf 7449600043) (lf 8781442902787499622436) (lf 7449600043) (lf 7449600043)) (lf 761883) (lf 3383707)) (node (node (lf 12013756563) (lf 7527172402059630149686) (lf 12013756563) (lf 12013756563)) (lf 1107989974220161190) (lf 16040927463) (lf 6346364587667236257808)) (node (node (lf 87421510402190) (lf 90169349013516) (lf 87421510402190) (lf 87421510402190)) (lf 117111478853765) (lf 1657385142991847472) (lf 6715326495137909162008))) (node (node (node (lf 9597689991) (lf 918836583665713180) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578930204834) (lf 130853024677926) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14027432081) (lf 3277117)) (node (node (lf 918828891447050372) (lf 7600959370658021179432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 8707718980185845383210) (lf 11879686289) (lf 11879686289)) (lf 1810525) (lf 878304192119652376)) (node (node (lf 954846693886673028) (lf 7822347338732888768584) (lf 954846693886673028) (lf 954846693886673028)) (lf 3959840811) (lf 1049465172316979368) (lf 6198817656675055681552)) (node (node (lf 99517413531813) (lf 8560036924712169029644) (lf 99517413531813) (lf 99517413531813)) (lf 57729259970569) (lf 134705544077493) (lf 6715389545532692463640))) (node (node (node (lf 84122371432583) (lf 7527028273677414498334) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 129754318340146) (lf 59926672416805) (lf 59926672416805)) (lf 9003002018649834406036) (lf 3375445)) (node (node (lf 7600770206283894702214) (lf 7600878308063751618604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 434227) (lf 843877) (lf 116559171977244)) (node (node (lf 6715326495144419672198) (lf 950356289404665892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 483357) (lf 892973) (lf 7379472327789397770256)) (node (node (lf 127005875314855) (lf 104463134605326) (lf 127005875314855) (lf 127005875314855)) (lf 15772262603) (lf 1693418338862825560) (lf 7527172385566955733016)))) (node (node (node (node (lf 1204359) (lf 774711497837576220) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 9003083042754686468110) (lf 57727649128485) (lf 57727649128485)) (lf 8707854109071898132676) (lf 3457297)) (node (node (lf 7379454317793767399556) (lf 837756400565698590) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707655931444491223180) (lf 6494001601647080685604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 729173) (lf 3375481)) (node (node (lf 97316510998665) (lf 7379535397975390371892) (lf 97316510998665) (lf 97316510998665)) (lf 3691405351) (lf 15906709733) (lf 954865386523361338)) (node (node (lf 12550627467) (lf 8707601867903835865096) (lf 12550627467) (lf 12550627467)) (lf 1564849) (lf 7449976937) (lf 774702701744455704))) (node (node (node (lf 11074084997) (lf 94566456066076) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289417) (lf 96768029491236) (lf 128104984289417) (lf 128104984289417)) (lf 5436465225) (lf 3309861)) (node (node (lf 42334217805837) (lf 7600869298665473605672) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449403407) (lf 8781695104366632828964) (lf 7449403407) (lf 7449403407)) (lf 614427) (lf 3506559)) (node (node (lf 46731190542357) (lf 7822338321638029361206) (lf 46731190542357) (lf 46731190542357)) (lf 9076653868811560468630) (lf 16040911015) (lf 7822104113566684741648)) (node (node (lf 855771350710796430) (lf 104463000387596) (lf 855771350710796430) (lf 855771350710796430)) (lf 8412634141899923931268) (lf 16846332147) (lf 7600770210677578252312))) (node (node (node (lf 11208351879) (lf 109959619084316) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 107763548586026) (lf 26941055131685) (lf 26941055131685)) (lf 942163) (lf 3195205)) (node (node (lf 2080514063) (lf 7822338313941447966760) (lf 2080514063) (lf 2080514063)) (node (lf 63225610018867) (lf 8707908134668730171440) (lf 63225610018867) (lf 63225610018867)) (lf 761933) (lf 954852741401444376)) (node (node (lf 1237015) (lf 954876379156611150) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 7449960491) (lf 7822131135164449013776)) (node (node (lf 125906229469349) (lf 8707628891700623392780) (lf 125906229469349) (lf 125906229469349)) (lf 99135754527527676485861384) (lf 1103514964915290292) (lf 7600833261072361553944))) (node (node (node (lf 110511187370119) (lf 6862963501421172195358) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020201997) (lf 129755123646526) (lf 3020201997) (lf 3020201997)) (lf 974919) (lf 3490133)) (node (node (lf 927828394254614662) (lf 7527109346167288709164) (lf 927828394254614662) (lf 927828394254614662)) (lf 434213) (lf 1990885) (lf 918841536971112478)) (node (node (lf 10330573011789929414664) (lf 76974940848136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1564735) (lf 130307833233612) (lf 774698309201002512)) (node (node (lf 1035920284480454790) (lf 6272631653468280750094) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1679437) (lf 16846315707) (lf 7600977376260437671960)))) (node (node (node (node (lf 1335435) (lf 900812289282998300) (lf 1335435) (lf 1335435)) (node (lf 3288670217) (lf 129752305074196) (lf 3288670217) (lf 3288670217)) (lf 100949364644900102929465414) (lf 3375389)) (node (node (lf 10403029131) (lf 954849990877544478) (lf 10403029131) (lf 10403029131)) (node (lf 3288686631) (lf 7010528450110397169700) (lf 3288686631) (lf 3288686631)) (lf 729113) (lf 3187075)) (node (node (lf 792713258540826760) (lf 900818889976905780) (lf 792713258540826760) (lf 792713258540826760)) (lf 93696104730988573316399126) (lf 16443613413) (lf 109964250038344)) (node (node (lf 1302559) (lf 8560054936911655288840) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 7449944113) (lf 900803493189877784))) (node (node (node (lf 13221601413) (lf 918833285130780700) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915957384) (lf 129753378816036) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5436448785) (lf 3162411)) (node (node (lf 95117487743109) (lf 7527091329569755938856) (lf 95117487743109) (lf 95117487743109)) (node (lf 401453) (lf 8560081975002093977638) (lf 401453) (lf 401453)) (lf 1810635) (lf 878288798419763216)) (node (node (lf 99516071190675) (lf 7822320309438543102010) (lf 99516071190675) (lf 99516071190675)) (lf 450585) (lf 1908841) (lf 774698303697944592)) (node (node (lf 1351843) (lf 129751768203276) (lf 1351843) (lf 1351843)) (lf 13893181639) (lf 16846315699) (lf 6641584554839210524696))) (node (node (node (lf 1122313) (lf 954876376337989660) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 130853293113386) (lf 3020251173) (lf 3020251173)) (lf 1728659) (lf 3375437)) (node (node (lf 87420906365067) (lf 6715425585324827770924) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816619585683) (lf 8707908152260916215888) (lf 102816619585683) (lf 102816619585683)) (lf 1810637) (lf 92369915805724)) (node (node (lf 10671562903) (lf 14161182740) (lf 10671562903) (lf 10671562903)) (lf 855786745484361882) (lf 15906726059) (lf 6862945479326081286160)) (node (node (lf 8412526040113757855906) (lf 8707655913298387664908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 114912455598217) (lf 1040503) (lf 7822230218754297856024))) (node (node (node (lf 110510650499205) (lf 7822194193255813709854) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292645) (lf 130855037943876) (lf 97318390292645) (lf 97318390292645)) (lf 1777875) (lf 3391835)) (node (node (lf 26939175854089) (lf 7600959372857044434988) (lf 26939175854089) (lf 26939175854089)) (lf 7852171301) (lf 1990887) (lf 810740302842593320)) (node (node (lf 972861642219094152) (lf 78074452492296) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341791) (lf 1067481769849749676) (lf 810727106220032016)) (node (node (lf 26940786663461) (lf 8781388847497343172622) (lf 26940786663461) (lf 26940786663461)) (lf 100344237589254090412032012) (lf 1711434936395595868) (lf 927825094578389016)))) (node (node (node (node (lf 7158066364012550996100) (lf 92367432777756) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 9002749779680795328532) (lf 97318121824421) (lf 97318121824421)) (lf 131405666967695) (lf 3359007)) (node (node (lf 11476787339) (lf 7379472340983537303592) (lf 11476787339) (lf 11476787339)) (node (lf 7449485327) (lf 8781415881189735350308) (lf 7449485327) (lf 7449485327)) (lf 1777865) (lf 3416479)) (node (node (lf 10134659219) (lf 927840487741177908) (lf 10134659219) (lf 10134659219)) (lf 100617327796375) (lf 16443547813) (lf 113262784921678)) (node (node (lf 10551960982613777367054) (lf 8781289767206029213708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 97926681079912863791333380) (lf 7047094321) (lf 83571339657240))) (node (node (node (lf 7231862348606289805445) (lf 837769590141796380) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431499) (lf 96768163708966) (lf 102815948431499) (lf 102815948431499)) (lf 114912858284177) (lf 3506487)) (node (node (lf 774698310208405636) (lf 7527109343968265453608) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288702993) (lf 8560081977201117233194) (lf 3288702993) (lf 3288702993)) (lf 2056395) (lf 107212048416784)) (node (node (lf 117108257235077) (lf 7822347331036307374138) (lf 117108257235077) (lf 117108257235077)) (lf 1405152774043533336) (lf 128108608430249) (lf 918813493921284112)) (node (node (lf 1351717) (lf 6272631652368769122316) (lf 1351717) (lf 1351717)) (lf 8486430125394151096454) (lf 958549) (lf 7527028270378879615000))) (node (node (node (lf 40134926082057) (lf 6641584558137745408030) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234859) (lf 129754184122416) (lf 7315234859) (lf 7315234859)) (lf 102762974726248130400632852) (lf 3440975)) (node (node (lf 113810124972175) (lf 7822230229749414133804) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929043885775664726162) (lf 9003083094431732973676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 778271) (lf 112155286593564)) (node (node (lf 12282159251) (lf 14161674320) (lf 12282159251) (lf 12282159251)) (lf 1126002723126591642) (lf 1941613) (lf 756683910691487760)) (node (node (lf 1368103) (lf 9003056020057410568204) (lf 1368103) (lf 1368103)) (lf 8560262138234951729288) (lf 16577781943) (lf 7822239225953552613400))) (node (node (node (lf 92919001391241) (lf 7527082316872943042590) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 130855843250256) (lf 130303739125925) (lf 130303739125925)) (lf 1728711) (lf 3285391)) (node (node (lf 10035389090457605750796) (lf 7822338316140471222316) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 134702322573461) (lf 1925315) (lf 878304193461829676)) (node (node (lf 1269787) (lf 104462731952136) (lf 1269787) (lf 1269787)) (lf 8523341879) (lf 1040495) (lf 7822257235954015617040)) (node (node (lf 3288670247) (lf 6494019603950962294798) (lf 3288670247) (lf 3288670247)) (lf 130305886871749) (lf 14093884494345342271550) (lf 810734797835190300))))) (node (node (node (node (node (lf 1335429) (lf 927828389891653660) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 8781505941087655018510) (lf 57727112241161) (lf 57727112241161)) (lf 130306960629957) (lf 3211529)) (node (node (lf 7379454313395251101828) (lf 7822239229252087496734) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 130857722298476) (lf 130303739076749) (lf 130303739076749)) (lf 2023575) (lf 3482023)) (node (node (lf 97316511015049) (lf 6863008549512073887796) (lf 97316511015049) (lf 97316511015049)) (lf 134152566636692) (lf 7047258181) (lf 927848737836482614)) (node (node (lf 10671579275) (lf 6125057697579801018376) (lf 10671579275) (lf 10671579275)) (lf 12819292319) (lf 131407344877774) (lf 954842294296150032))) (node (node (node (lf 4630814725) (lf 918828887084204060) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 9002812830075578630164) (lf 97318121808009) (lf 97318121808009)) (lf 1712209) (lf 3178789)) (node (node (lf 24740957921293) (lf 6862999535715749363752) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449436175) (lf 9002812838871671652388) (lf 7449436175) (lf 7449436175)) (lf 680011) (lf 3408255)) (node (node (lf 7748434236364146507923) (lf 7600959378354602573878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220161174) (lf 16577798375) (lf 6641512492847125954576)) (node (node (lf 104464276209814) (lf 91268860657676) (lf 104464276209814) (lf 104464276209814)) (lf 125908377247941) (lf 1657384043480219696) (lf 6862900447727854010392))) (node (node (node (lf 10134560903) (lf 954865381221548060) (lf 10134560903) (lf 10134560903)) (node (lf 1053936882281627786) (lf 96768432144426) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14027399313) (lf 3350935)) (node (node (lf 918828891648401540) (lf 7822320299542938452008) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653521) (lf 8781713122063677227050) (lf 11879653521) (lf 11879653521)) (lf 6241820749) (lf 900827138058944536)) (node (node (lf 954862087250813074) (lf 954873080621727816) (lf 954862087250813074) (lf 954862087250813074)) (lf 105015911276715) (lf 128108541313192) (lf 6346391609265000529936)) (node (node (lf 95119098552453) (lf 6494019602851450667020) (lf 95119098552453) (lf 95119098552453)) (lf 57729796874249) (lf 134706416615636) (lf 6862963498122637312024))) (node (node (node (lf 92918464454791) (lf 7822176178857304195102) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288702989) (lf 134152364916786) (lf 3288702989) (lf 3288702989)) (lf 9002984002601856041108) (lf 3391829)) (node (node (lf 927820697673220230) (lf 7822239236948668891180) (lf 927820697673220230) (lf 927820697673220230)) (lf 3557187621) (lf 106994141370981130044981282) (lf 116561319460892)) (node (node (lf 1253401) (lf 1062977069569114216) (lf 1253401) (lf 1253401)) (lf 434205) (lf 7315497005) (lf 7527046280379342618640)) (node (node (lf 127005875298439) (lf 127552879132686) (lf 127005875298439) (lf 127005875298439)) (lf 13758980235) (lf 1040507) (lf 7600959361861928157208)))) (node (node (node (node (lf 1335431) (lf 810740295393411100) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 90169885884436) (lf 2751766537) (lf 2751766537)) (lf 8117504253868195217548) (lf 3277077)) (node (node (lf 1138699) (lf 7822320294045380313118) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 8560036937906308562980) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 5973385241) (lf 3408249)) (node (node (lf 114908697043081) (lf 837768495193604148) (lf 114908697043081) (lf 114908697043081)) (lf 4228309031) (lf 16443580645) (lf 954870335869190202)) (node (node (lf 837756402512576650) (lf 6494001586253917896712) (lf 837756402512576650) (lf 837756402512576650)) (lf 1556656) (lf 7449976913) (lf 810731499300290584))) (node (node (node (lf 13221568645) (lf 819754091852234780) (lf 13221568645) (lf 13221568645)) (node (lf 792726454291169416) (lf 97867541135396) (lf 792726454291169416) (lf 792726454291169416)) (lf 44535523123217) (lf 3326245)) (node (node (lf 95117487743115) (lf 810740300359565352) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567661961230) (lf 9003056033251550101540) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 1007643) (lf 3539327)) (node (node (lf 46732801155093) (lf 918834387998048310) (lf 46732801155093) (lf 46732801155093)) (lf 450613) (lf 16577781927) (lf 684626316653428752)) (node (node (lf 303139) (lf 107761535320076) (lf 303139) (lf 303139)) (lf 8412670170696942895236) (lf 16443662515) (lf 7822131139562495524888))) (node (node (node (lf 11208417415) (lf 927853678659469340) (lf 11208417415) (lf 11208417415)) (node (lf 3288703019) (lf 114360618450986) (lf 3288703019) (lf 3288703019)) (lf 1745107) (lf 3342661)) (node (node (lf 43432789811215) (lf 918826691416653864) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619602099) (lf 9003074054247129382960) (lf 102816619602099) (lf 102816619602099)) (lf 6241755165) (lf 954870333587488792)) (node (node (lf 2080579607) (lf 639585919447449608) (lf 2080579607) (lf 2080579607)) (lf 138001528610987) (lf 16040960235) (lf 711647914417700880)) (node (node (lf 99517413499013) (lf 9002776796880513089548) (lf 99517413499013) (lf 99517413499013)) (lf 114912455614601) (lf 1103514964915290292) (lf 7822194189957278826520))) (node (node (node (lf 110512261111943) (lf 7379472335485979164702) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315234853) (lf 130854635290686) (lf 7315234853) (lf 7315234853)) (lf 581655) (lf 3539285)) (node (node (lf 1187857) (lf 7822257251347178405932) (lf 1187857) (lf 1187857)) (lf 434197) (lf 1876163) (lf 927848736225869854)) (node (node (lf 84122774184073) (lf 6051162634893771505672) (lf 84122774184073) (lf 84122774184073)) (lf 4228341815) (lf 130307833233580) (lf 6862999522521609830416)) (node (node (lf 8486322021408760414342) (lf 7010501416418004992014) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 59928551710789) (lf 16846250171) (lf 7822338305145354944536)))) (node (node (node (node (lf 1597579) (lf 918826688060915740) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 130851816718356) (lf 7046832169) (lf 7046832169)) (lf 100948774286038799349235726) (lf 3391773)) (node (node (lf 11476770955) (lf 6641602578033813061672) (lf 11476770955) (lf 11476770955)) (node (lf 7449485355) (lf 7674611236765148987428) (lf 7449485355) (lf 7449485355)) (lf 1777877) (lf 3219847)) (node (node (lf 936845489248256140) (lf 7600977391653600460852) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015642841255) (lf 15906676933) (lf 954875282128011340)) (node (node (lf 10551960965571011592206) (lf 8560081958509419560968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1663171) (lf 7315726417) (lf 918817891967795224))) (node (node (node (lf 11074183301) (lf 927840484519739420) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881915941000) (lf 130852890460196) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5436416017) (lf 3244331)) (node (node (lf 112709673787525) (lf 7822239234749645635624) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670225) (lf 8707908129171172032550) (lf 3288670225) (lf 3288670225)) (lf 2056413) (lf 900827137522073616)) (node (node (lf 117108257235091) (lf 900822188511789114) (lf 117108257235091) (lf 117108257235091)) (lf 434217) (lf 860233) (lf 810727101253779472)) (node (node (lf 1368227) (lf 130851279847436) (lf 1368227) (lf 1368227)) (lf 13490512007) (lf 9224480056519836713138) (lf 6715371531134182948888))) (node (node (node (lf 22541666230281) (lf 113258154016796) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 104465416306736) (lf 24741897609229) (lf 24741897609229)) (lf 1744981) (lf 3391821)) (node (node (lf 113809185431691) (lf 6862999537914772619308) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213631667) (lf 8781713142954398154832) (lf 133603213631667) (lf 133603213631667)) (lf 14832804045) (lf 107214463729692)) (node (node (lf 10268893319) (lf 14161362986) (lf 10268893319) (lf 10268893319)) (lf 1126004372998078634) (lf 16040943787) (lf 7379454313390888255504)) (node (node (lf 8412490009117514285188) (lf 9002803818478277361676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 128107132035209) (lf 974903) (lf 810731504266543128))) (node (node (node (lf 92919001325701) (lf 774706005782396958) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318390292621) (lf 134153572876356) (lf 97318390292621) (lf 97318390292621)) (lf 1777863) (lf 3318163)) (node (node (lf 26939175837705) (lf 7822320301741961707564) (lf 26939175837705) (lf 26939175837705)) (lf 7852171285) (lf 1892547) (lf 878304193193394216)) (node (node (lf 118757524684948) (lf 90169080578056) (lf 118757524684948) (lf 118757524684948)) (lf 8523341883) (lf 130307430383788) (lf 7822239221555506102288)) (node (node (lf 2751782949) (lf 6494001589552452780046) (lf 2751782949) (lf 2751782949)) (lf 100344827939109294114947084) (lf 14093884496544902529118) (lf 954846692342661144)))) (node (node (node (node (lf 872488965) (lf 810742494416699420) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 6494019607249497178132) (lf 92919941079177) (lf 92919941079177)) (lf 1071971074416656582) (lf 3440927)) (node (node (lf 11476885643) (lf 7527046293573482151976) (lf 11476885643) (lf 11476885643)) (node (lf 4228210727) (lf 7674638258362913259556) (lf 4228210727) (lf 4228210727)) (lf 1777817) (lf 3441021)) (node (node (lf 10403094675) (lf 954862085505450036) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 15369543845) (lf 116561319805012)) (node (node (lf 86441664369572064459407374) (lf 81373255860236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 97926681115941660810297348) (lf 1657385143260479568) (lf 6198817661073102192664))) (node (node (node (lf 1006706695) (lf 918834384642424860) (lf 1006706695) (lf 1006706695)) (node (lf 129205167038635) (lf 104464745218086) (lf 129205167038635) (lf 129205167038635)) (lf 14027448465) (lf 3178809)) (node (node (lf 918813498284261508) (lf 7822257249148155150376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288670225) (lf 8707655929791062081578) (lf 3288670225) (lf 3288670225)) (lf 1663131) (lf 107212584484888)) (node (node (lf 117110136316053) (lf 927843786276061242) (lf 117110136316053) (lf 117110136316053)) (lf 1531963) (lf 128108474212521) (lf 927820693310242832)) (node (node (lf 88253503491431971867082756) (lf 6493992581253686394892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1646665) (lf 958517) (lf 7822176175558769311768))) (node (node (node (lf 79790579942186610048679940) (lf 6715371534432717832222) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 130853695766576) (lf 59926403964941) (lf 59926403964941)) (lf 134704470204565) (lf 3457359)) (node (node (lf 113810124955787) (lf 810742499382820908) (lf 113810124955787) (lf 113810124955787)) (lf 8929061900174174208146) (lf 1810641) (lf 112155286855708)) (node (node (lf 10671546503) (lf 15570985064) (lf 10671546503) (lf 10671546503)) (lf 9224227823600260169882) (lf 893035) (lf 6641602564839673528336)) (node (node (lf 3691323431) (lf 9003074034455920082956) (lf 3691323431) (lf 3691323431)) (lf 8560262142083443769480) (lf 135805928259766) (lf 819738703521300504))) (node (node (node (lf 110511187435657) (lf 7822230222052832739358) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 134154378182736) (lf 130303739125901) (lf 130303739125901)) (lf 2023635) (lf 3375473)) (node (node (lf 10035389090457605750792) (lf 918828890439909420) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 134702322458773) (lf 1925283) (lf 918841537910636588)) (node (node (lf 2080612379) (lf 127552476479496) (lf 2080612379) (lf 2080612379)) (lf 69823216672799) (lf 909391) (lf 837748703984304144)) (node (node (lf 26940786663433) (lf 8707628892800135020558) (lf 26940786663433) (lf 26940786663433)) (lf 130305886871693) (lf 115457101795695841518534718) (lf 819741997224149020))))))
set_option maxRecDepth 524288 in
private def p18647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c633a84b088e719cc23941e18a4606c60d881e0833313740cc44618932135c2304bc182aa069a2fec4db0bf92cc60db8b30967f06e459f4695836e1a52584c1b9161119ee0dd867a95ff06e457f41db836a076a0ecc1b503b10ebe1c983ae8b6f114c2db412788aa049a0eac1b503a9075e0da81d683a706d40e941ef836e07ba0f8c1b703e1090e0dc824283db06dc0f641eb836e07aa0f4c1b703d111a6227846888c7113c2314467889e119a1f5c39707d50eae1c983aa875b0e4c1d643bd872a0ef2124c1b9049109160dc8244848f06e412342df83760b7a170c1bb05c10b760dd82dc85b306ec16c42db83760b6a571c1bb15c50e2624e8bc0835b0e240d64b1584ea2c525e4c197095a105a5e3c3e308212f1628785c709ea150a5e1c3b509111a860bb8179026e2e5a341c2bf0b4919e60bf8b7c8ca31a0c32846598cf21962336c66d0d41035606a80d90039225e24a84d1112d2f0626a844109c52e460bf8b90977f12141ef4899829e22625dec38106ad2eee26a843908192ee609f8baa976f13740a781988c931a4c328461b8c92186a5dac5eb06ee2d8e26d8b62976717ac26d83730bb217e24d8c0a91361288e05b801c93a7288c0c889d297630ecc1e54baf884e15da3d9c4cf0f651a0e3498682962706e45894bad8ec202a44714ae789ba0dfc5734b9189ba2e42352c191136519b633c866c8cb71a9432d4aef89b617545774b1983722c62577c57d0b4a17f4451c6a30cfd118622784609143113c57746858d0e1a1244fc333064922760aa81a502f205dc06a889c8b172ad410d858a913b04d45cb489b8d5618e63438638913317a42ea889888cb113c232489986f20d5e26d8356912f112c096889e90b7050409c801c835b05840c481ac901b121424183268f6702a40c946678992199a192c80d113622641c187b3114215dc269889d05920e3a191c323090e0c923d9c89916ca216c44b87b309a2137409686671145225e268889916ca216c26e8159093e05dc09488a30cce228409f8367112d199e2f385d5089612342de866697132e242f2435786ae06625d5c1591753126c0bb4ba7896e12e41ac4ba58896227e2de845c913b1524222889d0a8e227c2b98ba38a6e158c5404ba1883a03a25cfc159173b127c0bb4b6d89722db25cdc07f15e9199e22e86670cda1a7433c868f0d4e1a842f285f70b1a17d25cccaf30d1d2e5e038806500392e561d986718d4a19c42394b93895e2d9a5c6c6ab0cbf1a1c32f489991322e3442d880d02fe228c5bec4dd06fe2df25c8c37b15cd2e3e05489b4971b203444c8b8d11370d9444d4b8d9706055419a87b288cb04fc2324b8b89b60e045b14b8988da0f2a5c3c5e716cd2e161c38b85008a06aa5c2c38716de2d4c0c2801c96fb179c5be8ae697070e145744b818afa16925a0c44f16811896324862496ff135422284e28c771a4c31d46138d26184a5bec17b16cd2dee22784d708c92de6227846488c30e842304b7794be291c1518a3c96eb14342b7408d889e1182045c08b000202325b9c4dd019a06725b8c2cf06a92dbe1c38b6d82c2069a5b5c18701aa06925accb590ccd1a8e35286a294e72bdc5394b69859e0c9a5b3c4db0bb20dfc2fc4b65871205845744b638afa17ea5b0c3b507bd1a6e34e869a96bf15cc5aec0a916b7158c4da46698d2619a25acc69d0d4d1846333869d0c212d5e0ac81768c4719e431146178d3a185a5aac15515d12d4e0c381a68387009c0e14aef89ae0e8423143e987d22bba5a8c5310a5e12225a7c5570b092cde0db8531166d2d362868542966314ac59843ff87fe0a225a5c52d0b09031e04f84c28187030c00180c6969315541224b4383762d0a5a3c51b0b912d162a782908c8b19f43224b4382420bf433d4b4189a6119259fc09d048d2cf62868b2487ff0ffc20584c2876f0edc00e4b3b89ea13b42a14b398072117c0a44b3780a207ba57bc03915ed2cd62a7856e966706340c5801c966301340f84b2f89f61612596c5190add2cae2ac84c287fb101c1fe84c287630e4c1d84b2980a2122234ac04d03d918c634a8630964f06d401d851f03b12c962928542964715b4590c5510aa6130a58fc54f0b09079e282801d03ce141400e85dd02c60caa58ec5af0b912c5610e81b51636075c27484eb16292c6e000800303da13cc1234b198aaa091a58bc3930076147c1d646358d2a18d258ac1ed0016091a33dc5af05bd18060da803b0a3e075a273c6010cf6139a589c557048d15de269849709c515ce2b984eb0aed2c46305861d8d4a1872075c5110a8103a6074800b01d52c3e11a822f0a261502586c5af1617143c2e34b09813a15541244b078a6e14e443146538d0e194a2a4c49d088e138a2a3c54909d2151a582c44f092e12220fac20103ea262a581c43907c61082580c09704ee02f257fc559048d2bf61ae8afb8bde17b42824af9830e007257bc39308be146c1d847ad819a03443d64af5894205e2579c69d0ccd19860c986198cd21a4c30c46038c061982578c5250b09108e21d83b508452bbe1da843b0841162e4c78205132d16262c584f30b110d5e2fc817b8c4619e4356417382f611ec0b9435586ae13041aa4aed839214fc1184aeb8a1e1502574c189034d2b9e0a8819895cb025404c84c295c7048416e4ae1835e070a56fc031017d) (ReplayFast.packedGroup 6 0x3336666825b04da2a6a666c9cd04aa270a665c00300260512664c001001a0512663c01700120312662c1df06492eb63b18823015223b23bdc51903ad07565d68820815b14740ea40ab815602b4053877a908b26a412a89a481571cec055884497f72b945fd4cc380ee01ac00e4207840e2a32660c08d029132fe28c81d4997b00c40a44cbb8a4e177a070c0e101be007265cc035012602fa65bc097017d32d601b8468996700dc01d8462995f13dc27e8586983713c40038503028617245bc46598c42197c30f84dd019e0ecc23984a7082d12ae2668658882b12ac20a46598bce158c24b84d30aee109c1f08c090d4e191c34d83f3183617d21fbc3e10af60fdc32c85f6995b125c2698cad0b5e2b8c6574cb18a2a1722655c49709a602346558b78995f172428d8462995b2de40468121195700e40a14ca9896e12e41ad4c5b86fe316c5734ca796a207c2450c4991141329614c8a44994713cc2a04bdd806200d423145ff8b020ecc1f08bdd0bfd035664d80d515f3326c0d581a902be2be2033c07300ce0072639c03318e5328604980e6993f06240d44c9d88f612141ee4c87993a0ba46434c9d94220bcc5174c9b830a056c0d34c99870a06a264bc029017d10661f08418992b033415d80fc992716d416e4bdb82be2f6a34bc43307c20ecc34b4c91891a12443f44c8f8bae17544214c8d8afe25325cac4d91729322e29b891499130fac2614c0381a6300c0cf4c8785ce283a608c3b318213216076843f01c5320e1448b0905253206640826104aa09b44e34c81990226fc12d8a929903093c13389bc82cb04740b24ac393ae096c5614c7f806e14740ed4c7d87020ddc4414c7b8a6e2bba63cc37b06de0df44464c1180b23042638c5290a4e1222568cc7115a130662be8c1898e30bac6384c738a320a1c0ed4ad198e6299a2b4c56907362b4263bc5d50bae24ca63ac35915fe0d52639c2e7147131c617a8a2e84ff09fc58c4c6f85820a4a07bc99b12ea03dc4f14c6d810631ae0ac8af4805f00bc1ec4c5587060b3c5d3414b82a231520a3c14b000a051a634c52b03e1319e0a78c6582fe2ef25dbc5d507022eda5efc00301092f360a7817f17c6225c5e680f117bd318e01980bc97030aec5c041ad870e06b2596c5551659300e601841a98c3025c123402f805e0ec262fc3970985317628e85c696e70e045b94c5b82f617f262cc14f18af179c2ea8bf298ab0dec5b94b938ab602841234b6988f611e41c18b688c7b18f431d86230d522e4a610c0cf18421062350c5e70d41314e06781968c87158c413462f8c8618ba628c18701be0692573c17f15cd313e3488172833305fc0cc4c4d877a12225e9c15117a5196632c86ac9897116c5cccb990bc930f632484730796053461e4c4982aa05da612cc25032d311e2878aeb188b13d42e44c438b5a1722620c157010d30fe04980bc987b01540bc4c3b876a107a61cc15902f130de25583f6986b121c0bb40db81b60072619c3af0a2e1042618c07d02e530be03e8178985b106c07a85a498571764338451f8a3e0ec2586c301161a0c1a614c48702f1309e0aa8178984b11bc20b4c238af6106c20c846f184312b40cb4c1f8bce15ec2fb846d08353076024823098370e642dc808c96bf030c5af4c198576168a60bc035075919b633685f4982b10545c685f698271a4411b4c11829e033c0b686130ce9303e24e84e2981b0ecc0678c0d0ce91846308845c981b19241e543cd892616e423483990bc60f32605c02f01092f4e0c18bd29813179c5ffc5d517fd301e0428c05801a050a601c65f0c4130062f385f697ff15ec2fb4bfd881a00d41d74bfb806202f22dbc5db05a216da5c9cb9315cd06b60c482cf035a0d641aa85ef167d2fe632f841897ef179c5fac5d50bed2fce0668381033a05ec2fc4bf1805602125f7c01302852fb62878aeb17d713d42e34b13813a2c4a33ac61f0cba19d25f4c5eb16c52f9e1f3840e97cb00bc1d54b898a6e2e220b1c5150add05760b1815c97bf2f7c3324be389a204b4330889697c3053c0bf819697bf18740cb4bdd971a1052344c4150b3e180e301868897b7056c00e4bd98baa19c25ebc5630b452f5628d83ac8ba30f8c20f45cb8ba213b42e54bd38bd60dc41ab4bd18a5a07c25dbcbb70c461ab4338c57d0bf90f061e08670979f14441d64bcd892a04b444b86118c2205b25e5c09701890f261e485e4977b17542f38bbc979300ec28f81da879311b41e44b8587c210525a4c2f904420ca258dc2cf0645226601c83ac8d4315f42fb469d8afa0df42fe46978af61052349c5e717151a46015802f08c51a2e0b186878096122233ec56314f505760ae801c8cef0fcc20a865b0ca919d626c8bc88ce7126c350465782c22e121cec1831131070e28581c283ff06e45a441f583fe07d211dc1b91635066e26e819a836706cc11d439187220e721cfc391073d07060d781c0882f136420b445d8896117222dc44b08b517e626d85f8833f13740cf419789ba065a0cec4dd033917ee26d85fa8bef136c2fb45ff89b617fa20dc4d90835105626c84148833136420c41bf835e06fa326c6970c9918a634b86288c1b1a1c30644738d2611ca327c6930d21148e34e852289631a7425846478d3a195a321c6470c9d182633b86088c1f19f432145a98cfa183a291c68b0b51)) (q (ReplayFast.packedGroup 6 0x29fa6dbc5390f712e962648ba480d30e8424c83b700d20f6a6dac5390a6e230a6d9c0b9023531f626a843918fa1742625c43909c52d1e2238576874f0e9c69040938126046a301c5a50c06106a542c463168e2de21e4c433079119ae29b8a84841b14dc106445b8736116a1e4c4c7073614dc1e4445b891a131c22d40db84f6036a257c0cd070212ba1e4c4910791194e2468c4a8793116c3358af30ca61a3c1e443eb8ab60faa238c471032d2d0624b8b40876b12741da843b07b50ede1ca83b69b6316f43ad460b8c1603fa258c23d051d00be21d83b5093a00bc2fc40fd962203f2235c46b096136be1cc85b91a4136b628685409b5710ac06989fe9b5313c428185c8988b13a46224da789de14042e44da5891235242ef8d6789d2359a6d1c4f70a02177c6934da189de13dc2a04d9f98e215026cec22f166208da6cdc4f703d907ee27b839509fa0e5c0fd4d9989e213e42a14d9782ae07c26cac4f109f206dc0da85410461364e25080869b2309e42b94d8f808a038a6c6c32b0646176c16f405b8f7e016c396451f8076147a6c5c4eb09e6150a6c4c03703b10f5e1eb85469b0f00dc6a34cd199a20c0a6c2c09301c5360e27584ed0be1360609082de80df307403782369ae714dc6b94d7f962e34825f9c14f17e535f62d585c909d2177a6bdc1e903d6013c5a84bd5892e2d045ea8d0887ab07b40278326875b0f5434883ac9af302841244d77846e08bc2958aea9aeb0d1c1454d7385762bba2f7c1c518dd154e2a98517098617bc2b642018a7208025e7c3d3179d2e962468ba48aa7145c2a9856c9ae335c43eb8335121535c619c8d6f865e1f7a6b6c51903b135ae2aa856c9ad314342a08d6789e615b26b2c5550491358e23c847b064d358627584fb0b91357e6a48cb09abb16b42f884eb188534962f38d249ab7158c5444d598bae175445c4d5789d613ec2e34981942a05ac4c04d5584122b326a9c2830ae5263e4c7828a986f08c461b8236931f13ac4c74d419a9235026a8c14f18a534966928bd89a9f0a142b94d4d8b5e34e26a5c5150a2e11a26a4c4ed09f615b26a3c51903b5036e04b80c081af035c06d4d45847a0d6a6a1c51d03b1350628a85c69a7f0e2c1c74c1d983a08da69ecd0f038a307660e808497d30de45f44d3b89d207c269bc049010d0fbe34d8af3099a12342de845b07de34da69cc51d0b910fbe1f785f4986f01240f84b638a6e14e43ab4b61886a15fc4ff860317ad27fe2bf84188d03000400180e28bf3127421d8b60894719fc34086a30c8e17e42518c36895f1874351819b095e2d8a4f9c9f304aa27fa693c39508a2122205ac0af016a00724ebc2d3024d268e4eb84591345049e0a98126986b11e461a4d1780fe349c68b43df87be0f6c28883b09a6f112c26384b09a6b1b94373801c840f14dc1034d338baa34c62bd85fd171a1062697c159185d19b6246866c9a5b0c1c18085af05c134ae0ab806d02e934a62ea85eb0af63052344c5630a6e10cc1f083b30d1133ae24e843b09c531f623b84e298f310fc271847708f6108425f81a4975b06dc67540ab81562eb234ec5d90d39056e0ad81a48a4731e463e444d889a148a22fc51b08bd05960238164818b025c0624c91892a32420e1c09d048506be0d781c28ccf136c3334d0d82aa2e0a684c4971a1131fe17f8c7e9a0b0b3c0e681cb1a1919de1f08676972f34141834b6b82aa05e45b58b969a4f13dc27785428dff158c2b286fe9a4b1a9c691c69b0be90fde21583f697770e4c1cb8bba9a43125c269808c84170e5c27e839509ee10fc1054d1f87260e5c26a844508190f661c9839509ee13bc24e844707b20f6c04085429a3b0e4c28084ef0936118c046813f0b91346e2f884c28cdb16f43364d1982de1222105c585083d07ee2c2842483f3089c0eb41f583f607e40fa8a8f0416264268bc393072a12841ee4d15993a2bd20dec1bd04de3332689c34d098534464c7828a83f307ec4cb8aa103f22ad2687c1c5058208da686c32303c607945998afb06b1342e0e283028ca310b45d886510b4d19b6264866d08b92f5e21a8bd69a13134c23140a7814e02a4438445f88be0eba15ec2bd0aca168a683c3070a2a341618085af0b8d340e1ba887684ff025c13f463d8bb218f2680c4f3048d33fe28981d68ef700cc3bd4cfd812e090a67dc52b03d533de0058246844b089467b4cf98c1218b21b9c841108e0dcc42c4cf78a5601240f74cf58a5a07aa679c04d03d133c6015808699df01240f6405f809207a201fc0f1007e017a676cced10d20dec45c4ced87020df442f4bd38bb22f4a099c19108ae04ca675c1ed0022141245fc13f117d33a611180490a5a07b2673c52d0d29339601281be8c7b05441bf863d0629338e1bb838110d905960b7816495c300845704ce180a201342104cdf893e2dfa66ec5af05b93356023816f19a9186622e86190f65026e08f809b0039336e0b083870355263e1228249012e0a4a4c4c5550a3209f42b84987950e297c2cc8a82818b09ec01980c4843314dc36d421384920a22106c539118d081e29c8814840314dc45441fb83f608341008219130d07ee103821303f6263a103c20713112af655e824f04c22a6255ecaa104aa2af266cc97f148207e45194cd78a720c9266ac02b0111334e00982dc99a30c1c667c12105c1) (ReplayFast.packedGroup 6 0xf361d9842f08350ede2f38bf2874700a4042819b801602fa0b4c3cd025205b42f18168823f03340cd40b797ce1852034c0b7097e12e422188a11b920edc08f8c79016201a442d40b7897e12e422183a3016e103a5bcc4031971107620e8588963b2c741ba837710d12c7643083811181147628e835505f62c7204dc1550135141e28e8d8888fb06ec0db832288ef204c40e838106fa1fe45b28810878b141c1e2422d88ee121423e8c71045a0f442a2450d8a1a15b20ccc381171605ec0cc4a9381062bd2513c2cf07062c6c1aa8303162a0e3a341c5390d0521ee04a80be802b003c00a80e686bf06ec0dc835e8f0f21ec1cd887e8f0b0564195817902ee0124678460381a2180a3c1c9ab01e225ea343c1570d0d097e12f8a928f0313a46e9477d9aae058a3bbc5bd03b91dce2de85bf10fd1dae24f8d2e8eb7054c170474d8baa37445f44741870a0e1c170472d803a2ccc6a245e1892210bc32485e1176118ee2bd8e15181116862bd84310bce2f5c33f846d8cb61a8c5c2846d0bed0a660ac832683bb1d040ee8777144e1e1c0ee87770efa1cb4686874d170e0da43b5815106fe1ab4311817f033e134435586850d5218ec24f832f0ee60b041c780d30afa1e1414c8d250ac61e0c18ac4d518950a660e285d70b72178c68582cb068e0c5414582990b411cb60ee8777066a1cb20eec1dd0ee60d9c3a041dd8efa0e0c5b482cf163607740ac86bb864e108e2ee822283bb1df41c182cf0d761cb40ee83031a0a1d6a0eec1dd056313a45f541dd8e5a16e43be81dd16ca1d320eec4950efa0e0c58d81dd059e0d543c385d504722d3c1c086930afa1aa4355864f0c72179415885370192034c3c084230f092cde1d98c028eb70cec3ad43418a4a0d042c24aa78b5e0f523bec77d06ca1d02513c3330eb5026e24f809b1c0d286e02881ec8137026c0d3406d82ae01b457a49e1816602ec00e44999a9611a45bc84090932305a2b8c2ef05e2286202dc05b1bee017402b878080b7016c3f4454b8a220eba1a2c24b0ae10d06275854285ef15dc1e98d0885eb0d041a28a4a85e7152c0d941ef966e07bc027848885d70bac52f8ca513d50bae175829d055a28f2175c9e305362782174c00b0006021a173c2e905e60bd41738a2685d30bac17482f7154d0bae50d82eb14392dae666827304ba26f20c2c15502f22dac084818503492f9e32d861d02fe3092210c43f08410ede03f84a109ae0e844508443007a0f6c09b83b701622f9a620c177188205ca698c42b1a6136ce006801301cd34ce2158d329a2f0d944914d15919a199c4674b4d823e063a1d8cd67169903b6162807f15ea054c1d881571bb6345c05a81151c1205cc5a38db301da000c04e814905120a3c0e88de11ace34526edc07f02e62bd40ac8153168e12846ed8dc3038e05223ffc3330ffd38662b1886487632d1c03f82c51b6613c427c80071c2e0ec468ac07f0a86345270bc1b5036e08ba04dc17902ee0114015809a88ab115422781489c2b2e3420d4371830605441b8819e9b130bfc6c44c83990600dc6b681d9051e13ac709c09d0491383e00180e69c1b383c7064169892611bc0b483ca88cb126c2324e1197ea158c120c6ab0d0a37ca0f1c3831c220b3c1aa832306020c0c0f281e310b617142e182410a0938461c18d049c1f0984137826d13a93836706826904e626fa706caa304ce270a626cb511899382e2ac82449c13055457a4c79823e050a2fcc0830bf1108606e8c79096a12e421084850349381e0aa81aa878b0f141c84e0584fa351a701c4f503e1227644e818516d5317662e8304844705e41c78049044607b2700c15915ea01e432b4dff982a37f62538c3c9bf7030c5c743d5864613d42ed83d49be3196c30e8c2093ff10ac4ff4d79831637c2695c4a11a55056e0c2815a8ab7156c6bc4c3d892230f2616c431185934160da8d048c33132c30c4c1b8032306a32cc42f0cb117fe21485fe8c23123c3084df98a3a173a6fbc75b00b2231a6fac51303b700dc0ed4c5f85e217d2485c3811215036e01980da88a3114462f4c5d98ba0c026f9c5370b3d37c616a81268b4315742d043a98752118a6f7c0cf184537b615d80cd070215f41574deb85762f5a610c0cf18412e2602c8b8898433084237841a94030afc29c8a009bd316f42f24c2587c2033c6124b99866a22d222ecb9908b9379e15c8aee9bcb12141ef803907b530a623c8c2882eb054c09a8174858702041618db29bc72de42348499162d378628b83b088bf00e422f4b49846a2d2411749d7806e074a21ec13513ad03b608a811b087a03b201ec4a1027a00f26efc2c3023137760dd81b906a936ce2218db298d701fc635419b8702066a6edc1c51b8537666a08a809baf145c28a808c9bab00c40a24dd389e615ba6e8c6a91b9f193c2f24b5997b22d645d24dcd89fe15ba6e5c57f055d372622183a1081d16de2e185b69b8f0b1c1c74dc5858a0e3a1e4c5bd07910eee1dd8b0293af062c4eb4c339866103a6e1c07d058605e411b822f02ae31a26e0c077027704ec0b94dbf98e22baa6dec4450aed03f607e819a989f127c269813f189e2f526ddc13f0aee134c24f8d0916f2146c1d681728c0715fc3014db9866a21026d7c04d01c50fce5ee80be874b0fcc6d785f4807b0e943488bdd196600f253fca7b1a82))) (q (q (ReplayFast.packedGroup 6 0x197632e86a907dd23ae0aa849f1a4e140427b87110bbe20945cf870f0de704a433342ff811a0bfc23146f185f20bec23446ed9c1a0c92375c2fd1b8a31d2369c3930012006c0a18da708cd1b062de87128d6b0b3c62e439791d61bc436984d10d9613f427b86f30b0615ec1cb86b50dda1a243754397904a1b0424a83931a4216e426983970baa179c60486a70d521a6c32785f50bca157429b840d08821baa475c6cb11d615ec37948eb88ae140427785c70b7a13f427b858315151ad637686d30012005c1ec86b5017e02a44db440f9a3e23ac20748f98aca297229dc53b1761103e1c98397088a135420748f5831232622c0c58106fa281a479c2c1071d1c7636580090036005c00888f30e3a23d424a83651a6a0e4c69085b909a6125c37485d518121aa432784e3095617943708441043123de1c381610356371c073471d89b22094373818109a21c7c2bd8c0907ee1aa435587190c92197c3428cdf0712077438e871291eb0d9435f48f388ae140427785c706ca16f436584fd09ee160c374857b151523ae05c856e8df314dc29c86f891c32b041308a9c91bb2aec1308a9690eb342463f8d208ecb15fc504471d8862124429b83b30ec91c2e07381a48e0f0bd453141bd837a2daa377c6e119be1aca228c4d308a11b8e0948b588d971b8c43a86cb0e1623743838b650dde319c38e48dd90ea0cd436548758e1614042778d0d0dde05fc41285c710de1c1c5be871c90df002400d8b9f144e0522412c4d31a39075624d81d48e171b8c1b2870a9047305c60f47c9829e36223e1caf509422efa040c0811bbd1d9e5f589b28917122c29b8de88ecb30b45d840f381e625b235dc1490002383a30bc13f1751182e1178c69046d13160f88b0e89670cd43e8441590422d941bb882287e315ec23640fd886a03f21f7c3b3085a15ec20a8bf483ab04fc23340ab859e1aec58d405587e20fbc1c4846b0ae6015441387350ac610d453d84df0f8620b202ac38908d6030c2b980550eda029e5ae88fe80ab0e2423580c30ae6136c02a8767099e1d942b18d0d136a1d1c0bf8b7d07ee07543b48b9f087604a42bb866703b901561c4846b018601541c480a71a1a15cc5ae838906ca23b202ac38908d6127c0bf882502b231b45cf8179064a04a402a860b10de10ec6758577096612d426285e706ca2f0c61d85d30af217dc3538617032602ac1b38c550f91182e067857b057e10c4305486f8ae62d6c47d4825871232e23e4c8df0cce23721fbc5e70baa10ac1f08c090af60fdc60a476588d61d8c1b2873488d72d1c1c4849f088e01fc0bc8de502e50fde23586a687df0fc441283ef10de34341b288ea87df23e41f8849f07ee23d41f784270856138c26a88f287ef20940bf83f107ee1d945be88e1173e04a433388f70aee10e462b88f287ef0fc42f3882509a2337c21f88f30aee158c47b866d0b7a04a46928b9f06fe23821f7c5e7104a05fc26e83f1181215ec35386ab0d5a197c3118c210eca337c47983ef095623da1f8c7c910ea241426783890ae60fc42b189010fa2179c2ea8a7301861c94054843507ee276421d87cc94e7158c22384210f9a10ac53d4901871215cc5398549088e2d1c21084b916de16244808a89866a23a2480c5631b9215f4480842b15ad29ce2b1838901862e3c3b68dc903ba134c2558ceb0ed1241643a83f107121f2c1c4836511da2d9419a88e290eb0e2441383f10f1a20b43e184b916de0cd441047c38baa158c2f384cd093a33ac27185491052109c39a85a198120f842bd83f70b421aac0798bf887e30fc43fd8389104e1e3426687c30e6a15245a3882b105a16f43338563066a34945f2882106f2315441147c3871215cc41684350ac629ec21d8829019e30241cf86ab0cbe308a1f8c38907e21f2c3d087c318ae1c923e1c4d107121f2c2a48b470f9e1f4433385bd0ac604c41b28d250f861f1c1bf8c550f890fc643a8877071205fc6ed857311fe158c3b68447168e29ec482812d17c616f450a83f114e62a226edc3891ba715cc5ad88fe90eb374c6338747168e372443a4dd3871231640534ccd8c4a1abc34e4cb982fe2df44718c578ae62d6e2b18d4a814f03bc06180a710e215cc5ad47c98f9232e43b28ccd10de053c62b88f89b9304b43334ccd904a0d944758b65066a238265cc825197221bc21088f911ea30243538af3112e23dc2558dbd11e532e647c8c67104917fe2ec837d0bfd2f966668cb88f6705fc05bc0b70f650eae1d58be502e536262498c0d80b23032626c1b7036a08c2594cb291899352e0778dfa81fb05fc06680fc9a8b006c004814317a928a6520821114510b7e27a85dd05be0c9a603c02b180d0f1601183c4966f10b459b40fd857602a407e43ab80720eaa65cccb9103d34160f58cf303d213dc0008af888a3005c00d818f08a133360958ccc8c1737c43054ccd825a237265cc12f025620aa65ac54f02c52f3e2018bce994b05240a18c718936023242dc4d710b5312e0428c25801602f25c5cb8b135209744da4c1f9456097451a4c1784de095452941f9805a07e2601c25b04da28aa5f5c25b14a12f9e54485e315012e2e139825b14a52e1612789a88c5f092c2b9450b8496030a1cfc6250d5e188432f80cf183d047e08f817b171506be285839f0c5e06ba42dc03b19691856163807d0229) (ReplayFast.packedGroup 6 0xdc6548ca486870bc41768a3885eb09d428e42df85be039419f82c106ce11da0dfc0e505822e9c1aa82f504f209d413b8c8715a206fc67683d506860d6425e84130a36117c1d085ce868712fc0c58b39082506fe07282c1058a0d5413a823d06860d6425f8ad1190e2bdc13b82f519da0f54191880d1b5e06fc21285cb188a172424b857719de112428783dc837f14b40df434395a2321c57b82f519da0c8c4068daf097a310c2e58c450a1e198c24b857719de10941ee844881cb0b1416080e50df209d41a1829d86e215c433d800505390dc601b8d8103b313b40ec434385361c1217ac2e514c50a6e38382f506862922072c7510dea229c38e829b114a0dc442e8d050db603921b8c0cd06e23334457429b914e0a6c42e8183115e17ac08f471d914e0dbc1ba88a50536217237cc2c105be0d8437c829b16390b7e1768a308537326c0b081ab05360b7c34a471b8e360ddc1b788b88e3722c41be88c08e2b1edc1be87c0885f232402c842e8e270a4c14485151ad50856107821515411c4643083650ff11c261b288b08e0b0d9c40946f9865e22c235dcdb30d75072e00082c70396182a377ccc302e51bae60088a30b3d095e1288aa3157e095c4ea45f7828e17dc18146e9848e2e4c122818d09851b86690889916810a7617d8d428207040c650429794ae29bc14b829d1496384c4f246db861a28fa36bcc3f0002328232cc65918a51b460008c048d97151c1ec46c983ca0caa363c00317dd1b1669c8d7e865b0564594832c8d830cbc41e46bf82ee364c0b945118a22143c04646bd800a021a35cc49715091ade593808c8d67158c43846b188720f8c5fe8bc68d5f338c68188f0864f11fc240832688a7114c22785c686d706441b546758462105c192458788a6113c585428d890211d40bc426b8226043c14642658a9e161a131ccc903d9094e23a84c284a3094c131826b04a22a6a129c253138609344e6425384a609944de4673962e141c046466b82fe19a62f3811e8cc713a427585848c77004400b80e28c4b003400980e28907120c19441bf8b0a2d3c5a2406385de0bb41788a1c804300840df8cf900c503e61a78d12803f007c07c80608bef04840a245e19346274222dc5bd08b510be29b897e835f0aec217403f803e00fa013c027035d09f613e8b2c8b2b04145bc41fb83f6006a105c20b00350fae143877a814302841f545919776006a2c5c69509e62cfa239c491171111be1608d3c83cf11f40f3445d9a5e370a228c4311bdd1106246845c80df0004037442f81a22d821e6c5f7171a0f3220dc029187d0ea626b83a883fb07f42c58217042a26420fec1fd040a080c4cb4417882e07dc0fe82051541105e20b820904222ad220bca8d042e2a3a0d3c4c30902069a0e1c1b90006005c04e8af88353070c0d4440f8a122b821ecc987073f0e7c2c8859515010e7e52e858d14b506a60d4818704850a6e0b08d8c852b0a54522829714750a5614d829514a90e5e5368a6f0b1e29a20cbc149003a055c33940e599360b6453140b7838a2c3200dc6cb09fa140427b84ef0036171c05b8b47081e36842c1857f09de13f42b68a87130e0b1437f40b78a0213bc00d83930b8e342409488250b720e5c0cb81950d9613f400b84f7002203942c180b7073e033c2188764873f1ac463386bc8433053c0cc40b7832e0e5c0bf86cb084e02dc22082190d6e1af424885370cba17546e74219833a1c543688491085d0676067863b073e11bc62940b7884e065c1cb817f0d9602dc0a7819d18a61ecc31286f90e361abc5fb419d89b21ae435e84d107ed02de0bf86b1016e1b2200dc6cb072e11440cb801b033a16f427e84f709de160c1c48a8b0d8a1be20cec3d9072634840bf81dd08620674384886f0e3e1b3c1cf8d50833b05fc10c401b872634841cb819702fe1144365801b10de0674384821996fa1c7a0cec5bd0d9613f427b85830afe2a2a00dc3931a42002400d8145033a1b1c3608713025a28620cec3931a42067410c8c910a6e10b42de87190d9e053c2078c0d03b9103e27e84ef081d08666d0866a833b0fb427e84ef0ada36845d141978726065c2dc85bd1a421b9a0cbc6d70d960e5c2288219083611cc06986e10db610a41d986bf029e0f841c980170cea105c334866308b618943738197033a34246908d4502fa0db4375447384321b8436586d70db610a41d9839708361afc0a78495032a13640048017002203943598085019e016433a85e1129e11ca36bc2190dc20e5c0ca86cb09fa005c27780110ada0f642b180e50d66033c4f4441b8dc213f428084ef104a106c2e386c58ada356a20dc3930b7216fc2de86d703aa1b9a10cc3ed072e1b2c10c86ef0712033c20d4219872e1b2c27e84f70d7e12540a786e90b06179c5ff82190d561ab41ec865f0c461acc21886c48df315ec38d442f885e3042362cdef0d6508666d084d904321ba436d857b0baa0ecc32e896908e5114628084fd0be21c743888397032a1b2c27b85830af6114428084ef0e1e171c2de8a8a872f1c7437c88eb0d8a0e5c00b8011066a0cec38288f70ded1be61cb8189002e004437c88fa88371ba436d857b08351be6365839707b232bc2bf83851b42371c37c8a8291f7039c64c441b87662fdc355865f085a106a475c39702aa23ac24f8b651b4523ae1cb871d11d5)) (q (ReplayFast.packedGroup 6 0x36f42bb843f092e158c1898341065e2494188892a868334bc19c833d8baa1fb43f28311892214dc18843138ac617542df8db5066e232c46184910623373c32e42f186222d1c6de8577087e125c1898d2f06720bc2189c33706ce2072188c311066e0cbc45c4311968e36f417182e7092e0b1c19c8d6f061330bc03e8157046e08d470186c485e31fc43f582590fe90b9e2698497188e144437042e58bce2d9c353869b18bd0b2e2bd85e7099a158c1f0846d0caa1a641d2405d8926017429d42af8142130a14dc2c71b7a0a6c2698b4704be15dc21f844f0516028407c838e853715dc21f84d3092e2d1c2278b1719661b1468482759a4213ec2d680e484e332cc3398d431bc5097e24b8d5f1bae1b8212cc57f0d11095e64082890649094620b81fd005a35b2126c1bb036a0b9a116c1f502de0c920d9c8dd04aa06ca0e0c5ab0bbd06fe599835c836723741278a9e82f705ec12a8261148d05ee516824f145505c65618267049e273a00cc2ef05ca2882003c00700320522098c17108aa3462095c13102561f820b7c56502ee05bc52e41778aca294a0b7c24d1469059e128816682d7153c578416784ae059c138825e82cf26fc12c89c6829704b43e941338026001405e40f1805a074a072c6c718f23222065c015071d02ae13689ac812314ac67780f0808728a410281f7146500960bb81531a5900862c689b2802b00540b3835b058a0b040b3816a802b0e3407282e30582092c0108283050a09e400a8a31135a339401286270c5618d42d4860f0c8a0cf418480430122341c0998a128123024414d8ccf05fa2cec1b84091825223043dc8b59117d010e525809105c60cfc1aa836b0366284c2a682fd14de2cf41b84015871a0394160851d0086005401fcb69015500561c682c505820052010c38d01ca0b1416080210a3a11f4021803f094202ac58e8e010df60ddc37b40ab82b202aa021c7c106ee0e043dc8b650f3d00fe1c6803f002b2c745b68014807f05645b48b1b0f0a14bc111402185820b141c6802101ca0b8c19e863f0c8218a4536803f084e165c1cb834114d500fe01f82b314d2052c537841d01962794391875d0086056451f8ce915ea0bc20a5c2cb0b1a29ac1eb80f182b22bd42a340cb849610744f28043147e33a44be80f1081e26b41408a30808718c41508043029500fe31888b90ea615f45378cf5147e00fc534841d13ca032c150814b8362292c2908b4e807f10d421b88b5071222ca010c38d05820c2428e8a6d055e00fc01087c10f3e2f4c3dc4021807e0e3416083090a3a0b140108a6f19ea06fc51f830d14c60b84667800d000a048c35f402181ca0c2416282c1049605ec0e08a3f0042052c0b78d2d0c4a0ab44f2416f84ea117a0a5c959199e05bc0b884ed0b661224116814a80430b8c0b9897d05f2333c0208a3109da13d401083bf0a8a052a0e0c05f03d605cc27a8cce82f70c24531830d147e33ec0a5c58d14d500fe1c682c10612147407282e30496052c165817b06aa298c13a8277061a28c44d68a3f0a12070402f8cf30c5a25f44f28609007d0b2e2be87c082f703941c682c505820b2c4ac830902f628fc6bd8cf319f612844f28a6b160e18f4066875c82f70a8c1568a4b13ca08f46c7817305fa0ec20a5c38d05820c2428e82c514de33d451f8311062605ec0a587330eba316c3a2414b94de16240a586ad0bfa21a406689e5174229a421a8437119e0e24464414b8c46052c24f83151c3105ee160835b0f821e7c34e817b16e50abe1c682c10612147416282b31936173c1ad87c10d861a742be8d050d5629bc51f86390b120c3453181bf05c2327c064841d055e29a411c8437195233ac3dd45cf871a2f0425c80148a3b1c546768d0d0e35146e09f8172897b295452282a113d512be5a88cee88bf0a8c52543b18be629c21b8ca6b0bc629c20b5c45f06e205ac1c4857d076210be3318b2508a10ec621783b1178a2a1c2f98a8a88a31624331802e885f2a0c1c683350bc62a2c6a08a870b2e29f45fb85630d561ab432f862308a105ae22f83710116151c2be816b12fe260c1c683350bc614dc33188b3130a2a9c2e3416b80b605ac3334371885e0e2446988cf06e216f421a81af11a210ec53f445f85660e342bb845f085e0e2421d88cf035e2342217c08b0a8e10ba22fc57d17ee15f42bb84270d561ab419a865f0d0a188c5c0853708be2f5c228c57d116a36d421d8589119629bc228837710ca2d9445e445f8afa0e2421c88b30b122314537845106ee2c1c5b288ba86b70b1416082b30e460d6c2bb84270eba15f45fb86ab0d0a16942d18b6307120d621adc2c1058a0d6a1eec3650ea9005624f8c2702aa2e74271838d1c0e0d0c22f801486b71d743998dc903b90d0e04d849f0022002400d8c2706b6138a178cc7b0ead0bb60a385cb0ae10a76176829d06862d0c1ee429d853a0bb617284af05da0bc4517850714cd03961c680e4895f0bbc508445f805601141adc43b010d06fe27a8b2e81cb0b0407281bf06b621745aa8b650f6a0cd4452435b858206fc162875106b6203a212c4af0afa19fc2d1435b8cd622ba1acc5630eb10b7e1aa8c9306b506fe07282c1037e326c5b282df04ea0d5466e835886e3158c46741bf81ca06fc1b882de87bb0bb41778a0e86e30b0417a83598ae20d0c0908275164e) (q (ReplayFast.packedGroup 6 0x86c0c0811f111e022e21b8d7280b70e3c160808b00b60ddc4be421b8f3608561ce880884131fdc4a3894d0f9222520facbe910b106e619c87ae83470e1c065c33b0195066619c891e816302c4511417588060a4a029c053112221440ba892d16ca068a0bac175066a1fba0bac053112234340d1405380a60774428866b1295014e4a5885103321fbc24f8175125a34bc63588cd12860cdc6da891900a6252421f84e318aa068e1b2893882eb05fc2f387190e2e05445b3837f0d5a188c1b4819f11fa0324199832f119a2464617807d0c2a05d40ab80b48333053c4a585e7033221420b3c4a90681045624f8c390cae00ac5cf411396222f82084c947066a24cc29b805d06ca252c4a0856306ce247c5138bed1bb1041602e894b087e04146758947086614dc53c8d690cf904161b289410672247c62a80ab866a24ca02ec4d50872138c1b28367066a250448f8b691265014e21683b309b217542f3857b0cba30543448649094e017461e87ee80932d1c24b84d31b7a0424024827504e101265a381090a8e0bc41058577087e36f4024838d0216044c08882c50ae6014c05581b715f204140878b07022a13746da82070a6e13340bf88c507ee2322087c10f04de09cc4e041158422086c4bb410f93b609b455541058a8e0c9466b897f041e28ca055cb4702120124162810f168e36f417881090aee10fc08280ab115222ac45788ad0afa1a22055c577009204442698dbd058a15cc0de8b4705e204240298bd5089e02ac17e86e109d609141a986e881572d1c0848049071a15dc08581111b7a0b142b9820b05e2014c0de81b915f204141918ced015628c2082c5470085014e2b98577087e109c2698b47089e000c082810f037a0284121824715fe130c27584fb06a21b8402985c8821f151c0218324820b00042b98497089e35ec11d81ed037a2d441b8831d00a705041804049968e134c0848dbd092e01243488bdd022a014c08280e58526039414441058a8e15cc2c58167064a335c10a89970412262a029c4d3092e01243488bdd168e04242a38dbd03ea095c029829301cb375c6b540538ae61bb2024cb470212151c1848dbd0092003c27881b7037213fc044856d051608b2024cb471b7a2f5414b81090a8e0c242bb805301ca043c66a80890092012c58281c11ace0a4c706867481cb014c5a38dbd17aa0a5c269810906120bc42bb843f092e113c07285c504d60e3c6bd81050ae62c8c3898095169a068c14d4105889e2d1c24b81091b7a014c6bd8547020a08b633a822d17963832082cdbd052e15dc0848053092e113c38981051af60a6e2bb843f04bf162417540e589a6097c072426b968e36f42698577087e0c24084829700a609ac2a38497089e1c4c1c78d7b020a07d40f7829b05ff1f0419a88b88537125c084844f1af615dc21f85890afa12f2135c54709a6125c2278573071e35ec11681ef814203e2072c547092e113c6228d7d062607bc0fa826b1159014e5a38dbd17aa0a5c18484d3041615dc21f844f05360bfc0298d6101c9014e105829b05fe0c445a38dbd17aa0a5c08485470aee10fc24b844f02720bf41c7838305960cf43898105015e02d40ae848300a50cf62b98675045a0c7e67e8e0c86232d1c6de8bd5052e04242a383090aee125c227810f0112002c024868b0bb6172417e8323082e1c4c12b838304850bfe2bb843f09d213ac2c182970b8a2d1c6de8bd502120c243638143001a32140f682ea85370e1c06a4297892e15dc21f84d31b7a2d1c37084e909d6160c6eb8b4702121b2a135c4ab17321ef2084c4d3041615dc21f8dbd092e2d1c1638d9504d609d414d831116821b8401c84e909d614442c18237021e042418f8a271bae344432b8573048a059c17f86af052d0c7e1638c36862309d42e283ad1aed0a6e5a3849709a636f41358275058e0c242bb843f084e113c6848d210b72170c6bb838f021e04241b687130ae6383417f831102ca23d414d831f15121f4218fc4d10bce15f42fd86a70d3617d41b2856311d90c461b58dbf04610bfe24b844f0b120bac165c31f06422ca214dc82d104e0b2c4144275962e0bfa135cb4709a60b1c1848577087e36f424b844f05ce0c445ea826b0679039662180e484d72d1c6de849709a60bc416382e706222f5412f83090aee10fc227810f04ea1b1c63c8397053609ac0508b2b04910e5e269825f0aee109c706837191b2237c16588da86d72ca45a885de84eb15dc5a38dbd092e134c16382e706222f54184843f089e09d219ec23704eb2c5c13a86c4861336f424b8b47189e0b9c19e82c71a5e0c2219ecb471b7a134c2bb843f05e2313c12f82e7092e09c418984db084e0cf46da8911122e17542f3835b8cba15ec1d98dfe8683129c60a433d968e36f42698577087e0bc4627825f05ce125c1388313040212ac45683331212158c61c8aab02263552189c91d1916246c48a88af0ac612445558209041e1942188ccb318250bc62bb843f084e36f45a382f10bce16fc2ea831106260cdc19e84cd059617d4462869f092214dc6e7433d8baa36d4465857b0dd50c4e18882f10b7e15dc21f84271b7a125c5a38339065e0c4c29b834109560cf46978924862717542f386eb0af60c4c26685f50d3e193c2f284910683249c69787e686270cf4697892a86230bc42ea85bf168e) (ReplayFast.packedGroup 6 0x1baa082c15702f1037e02985730ac6127c06f8547041a259c6bd8369156e331447340df8ac631dc105849f1b2a01f46188c2f02ae00743058c7f015e024e0498118815f109c21f80af0b12086456e85e30dd5035663b80a90ac614e42d384a3066624ca064c02700ea02060ac8383007e127c5cf8c390056052422a82d506462d44111407580b6014c1b285630e1e1c340408027022a250449085e70bb203240ee80a9086a01d2064c9410e1e1c34013811500b6014c235842102f901c6038813a810302040ee826b04ad0206013825700b6014c1b2888b0ac61a4c2be86ab0d0a0da447782c5071e0e2c6358935086637ca033c1c508b9009e013806710b2016c029808111ea2d9406488410bb215f434e837d0d5634c4342885508420352040c02710b2016c02988470afa2ed4355865f0d0a0d8c415808101ab37ac0ee4081804e019c42c879b00b6014c210818110aa21044ff869706620324425881b088e0202065c5d5086a158c2f384cd0b41019e02d8053004e019c0ee8435101202ae2b1885905761092033c02700ce211c404802700b6014c2b184cd0f362164055884b0a920e0469285bf107231546dc40ab804e216402d80530ac610cc2be82410d25019e01381a30f3500e6000819a804f016c029803903ba02a4065806716ca10d401387f70fba158c2ec8075857615f41be84a30b45009e02d80530072077421a80a900ce032c1c28ae902be121447a80750156009c25a84df195226c420f8277169e09fc2928a5914f6166453c40278196019c47a838515d2057c01c805b00a6077405480750156037c23d824b09c633ac20e81090afa26dc1d18595017e00cc4c18a75146e015c02c8026815702bc2c48ca1136d01d60ee8b5f00a500e6065806711ea03245b2805b00a6108401c87f70fba09143f9403980b6032c0338189084202bc105838515d2121423d88f501922d94029810b096e137c1af80d50156041403a83db006a00e4654811b058a0b1c6c8823b0ace2602082c105126225142b185d9086609d2082c42b0209042e0658067070a2ba423d88f509c6042c1c741058832197c3558bf6815f15f464640678196016c08287af00ce077433587f680cf1ebc0bf80530ac61b3c36684cf0fee179c1c086930d4e1aac356869b0cbe188c1b485f51b561f3c1b385b90fe60b143ea8a27087e1f740a8819f0192045c08c80af06661efc68582d300cd041608281dd00b6014c08988950afa179c15d8bd70cfe1a8c5fa411383ba10d405480cd0226325208fc37b01f904160658259020a223c0dc854918aa047a082c05b04b2014c0a7827118ce0412138cc650b12251c4a68c8d088e10ac53e4259877e016c029825900a610cc2be85e71c210966082821882fb248449a85ff1279032e138817d019508664a68259128d05f610c8b6f02fa0e1c5b6805b00a6133c12b84db06d20d9447785d507ee158c49e818119d6077449a84350afa09d629b86ea84330864138c3650fc109ae1b2866b1115086612b85e706ca0864445425786ca2502122c37d1a6508ee44f88e6833b15f46f54199912a2e444994181858a08b2065c33506ca248202dc4d500b60e24065818119be127c68681dd09c622544478437087214dc26d85d50bce0d6c449418181960e2402d84d5033206745c188f508f603245bf84e303ba10e40c08c770bce08ec3f48335125108ee10a87f3066a24c20cec11f0f5d0666065838900b613545b28895111e06e429b8b6916fe138c2be81dd084e033e5c088a317ed032e1c4805b09aa066466f849f03ba138c21c80cb10b2212c42a819d0bce175406783cc81970774122823b02fe095c0bf8679019624c212bc49118ee24cc4a681510cb1091624f8b9f02b20e0c61c802b007e052422a82d5065a108c19141998712016c0cc879b10b2212c24a85370baa06745fb86a90c9e0ce419a85e5107221042dc8a26833b15e42bd8c7d10a906660cc819d033205fc12281dd0cd202aa122cc77029e0cec055817f0bce19e41ab88b706da371a0ccc05b03321fdc1b387d516d22dfc33581dc833305fc1c4805b09aa09145bf84e303ba10e40cc8947019625120ccc19903ba01641c1819516e20b3c1c780e916362c541808cc917e203344ba424596d206660bf8bb7033106760ce87dc8477251c33c8928833b19e43fb419983321fda065c4310339016e26a805b0196127c27183891282109c21c893509b6179c2ea893d0a6e0d6a065c05b0fc2211c19a89210476222c1c38369019623ba11dc14f18ca250201fc383007d08b61c3838e837306e443f421b870e11f408a405b86ca016c1b1882a842b15ec1e641a3842a216202dc05b09aa127c2718389084e10e41b281a2841314dc1d982bb0c05068e42c884b10aa136c2ea85370cba0ecc6fe8d2880bb0ddc6f3405b80ba016c0c0c0ab0fed016e02e805b0302068a02dc05b06ca1e6a02dc05d07120cfc02d80b9058a108422281170b1215f452f8a7d0b3616745438a8316122cc414a405b83ba016c1b682bb066a24a421b8c7a83471ebc5e987dc83030e7408fc335110d017602e82c5071e0db41c3811f10b21fdc08288950302053c1c4894d0afe2cdc4a3411f80ba0b141c7838706ca086a02ec38903ba047c42c87f700ba251c21b85370346082208fc3890bd6077402d836d070e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc24d846503aa0c1c18284b70726073c0a08d2b03cd08661bd892e83cf3774396415f85120a4c11f856c82830be4178846682730b3c19181390022366a09ccb71047e08f4167821902be0c041818141027217140f3415f96e208f46ee81cf03a205740af456b921e19e4483455b86ce1dba2acc3670fa5153e00686bc8a9b1e9c5da87b08a8b175c245453b86ca2232296c19106d514761b387a287df141c1f781728a13225c3e345038ac61baa08ac1150525136e5ac8922852b0a545bb4143800200340a1424d89e2140c37a85cd049913661998778899f0ccc057877889570d9c25540378a0e2c9c01b8cc0898f06ec27881b50a06171c18144bd89ea0ac466844ab86ca1dba16fc23d05bd128e1b387d688532fc430543f186ca1caa1cdc2bb09450b8e21583f0832f10a41cd4143832e050a012cb57004904c601581308123024467d429d85c60a72254c4d30d71129e0e7830700620a22251c0d11b95072e2b28a6c80e701cc0e54251944a2b2c22c8ace82d304a409f866d004d016621b80590c9e1924309816904a1125641a83c910650ece06682bb14050e6e1cd84c7076503ae6bb80ea87670ecc33b4493900e032c40540538992014a247c6911142120e0428473808e012c582416d891e04b40b6447186761e72236c66d0bd221221cec39d0ff911763cc8339106d114e41d83390f39112641d832f108510c62758ca283cb08bc0f281b881d7348411b822f07a614ac075442d893e30e2212c7370e860b9439c44238af610c415e4053899a014a13cc49f184d07b62aa827903da15ba1e5c405079510762a78b4a8837002c5ef44198b5634e20f6c4e909d633dc0f6440f80023092201c24b048d0e861d080ea87ef025c13d8c6287df00b46a140bd849602f21f1c1eb03d213a400081d6872f07a40f5800b1a01028605081ef072d0f86118852d186d074e0e98236869f16b41a78340807700cc01d841287b716f401343cd84ee31821e5c111050a030a1d8c3d3162d0c3e28c828303f1078618781e0875b15f41d440d3819a034c39f43a98afe215a1d3c08b0f290e96429839b10990e8e2aa855b072f031c124437f8afa1e721b9c5650c850dc62ad8b2a86d7267c4d7845913710d7e69084010aed0d6e5cf875b17390d4627684fb0add0d062ac85f0867b127c62443318052312a0e9c029183903c607881d3006e05ca196c37b019a1de207cc0f9051d0c9e160831c8477113c11d42019862080218ec383071d0c4e49b83c912750c4630e847084eb15b468842158a6e124421b85d5042a19741d982750c9203d41e541678baa15ec18883b302cd0c462ea84db0a6e19741d98c3c861314dc22042fd8bba1b2206ec01b01ba07ea14bc003052d0bc65bd8b168327186c0c942e98cc6042216ac42d04eb14dc13a42d390d20a6e1998888852f0f9c61942098862082213ac57b0b4a19fc32d86a307dd09c6080841a84d71454229425985f6353212bc035179d05a6248816884a310dc23940f787120c5459440f381ee1e0c07a80f2848b134c24b82930516025c1f9424182aa185a11dcae507e508662f685b6841b2f2443a41f58b8a0e9a0eec4c307f234820dcc5110a8106960a083a8834704dc6bc419d98a211220cdc57f127d06662278dd71645049e00e8137024d06262b5821283032c842b7405b80b6138a0bec57d1505057e1678b710646358c193823f16a22eb208cc5d918b5044e015860a80cb055c032817882171e1c43e410989aa1ac206fc43907c633840f683b90a5a174206bc4390ba102ae2448b511435019e24f806680eb135421c8bc680bb00a417480be80b712e40d24027815601d4420805b00a6158c266802700ba202468688470dca1b9c24f885906e634945d985bf0d5620e4342889d03ba10d460c40ab80ea009c02e88090dce086a02ec07500ba016c02981dd086a02aa02ec05d00ea016c0298563099a1b94373802701be210442c8b8705ca1aac41c865f087a01c41998dab10362154163807d01ae10fc08c40df804e01d402d80530ac60e0c635803f071e212c41c85cb058e0b1429b85bf0a8e15cc56d405d80ea211c02e81dd00ea016c029885903ea1aac342819c80bb01d4423819500ba0d8c41580d5858a34fa02ec02700ea016c0298c6b109610cc29b876b10b2017440d40c9870202be29c8de680eb032406f80af01aa077401380751a1a016c029838f06da158c26780fd112a1dcc69240af804e11ac02d80530216009c235849f00b6014c63b80af1ace36b4089820d03d60944084411380fa30bc6cb8b0e815f016c0298563004e11ac2e580af022608342a3810905722b32089c49f00fa30c4617811b02a632f206fc0c901be057c06ac2b303ba009c03a8d0d00b6014c2b18113002a10d42b18c7701aa14e42d3867f0c3a05f444a857d0dd505f61c0819882bf077403a80271a1a016c029838f06da158c089815f01aa234c335886681ab10d415f80d482bf37040e2813b1ace30dc6b4806d0106182a09dc1c50bde045665b828a8227014c0ee85731a95037e064802700ea016c029846b01be042e16382c518ee083408483690666239a06fc20b00e2127c21e80df00ce151c0338c7700a6158c1068a811ace07ac08481fd082e01940da81d107d626245998afd05f20ae44e941098ac6234c463857d0866) (ReplayFast.packedGroup 6 0x199201bc08d006e001a046c47d16da0d0a01bcb9f02520234054880b084e199c01b408d973e04a4064837916b2009c2bb813f084e0232064c5e9173e04a424f8539066e20ec5dc8169004e119c26485bd071211042e9878480f31cc43a1859b01922d6404340378aee009a003cb9f0252212436c821b0cce20040138381000d003e0078015071e0db40408365000a03cc0078015071e0db4388833d025209e40aa849f0eaa23045ac808b004e22ec22782410aee134c09b8389006e01e2007c0fd093e00140c6833d02aa04a46d1800f06da0ccc29c82b906ca248c26d811e810f2ebc013400f867a09e401581551782026c7038b530972003c0738ceb010d063600280f301fa0ccc1b2888281fb001407e833d02520ccc41e858b108614e41bb8b59023f009c5d78aee81fb1ffc079c005032a03cc00a8d3e81e70014079819507160ccc29c80fd00be29ac2918d1681fb065401383651246148c0f440f3800a0ccc41e837500ba210c0138007975e02ba002c007089e126c00281591772068c5d5831d18720054269805f006e12bc02140cf815203cc06783670e9103ce1b3888081531cc4067880a811b032419b883a800b001c68680a9000a00543fc808d06ce2172067c539019715f406740bb89a6126c046841707de1ada054c0071a1a001400a8ced011a1194040817f0cd20762046c49b027e36ec0d288a118810206399881d17b20aec045857d0d562054342838917ae205a02fc4d30aee126c0404005800e017c24d844f0aee134c6bd838d000a010c040cb3b0a8e0f5c1e985110a361724046405f8936113c1c78577084e35ec1b684cf057614e451e8a5b04061652002c2f503aa0012003c0810152001c0138d0d00be00543ff82d3019602ec1c481b68177151c58385d5099616f4352844080bf02a4003838f06da009c686805f10d21d1404584c90b7a218c69283891c31017e01382170996017c0ef82d280bf127c0138389062a06342a380e901e6017c14d8417005a064a054c0bb000e009c08f801500ba005412680fd0b7a05fc246821906f61de419b85630152242c30c89b502520a0c683405d80ba09361c081e9891a07a208fc027071e0db41268053099605fc08f866906b236c4692411f8eba047c45c4053903a205c02985bd0ac63492126c48d042e07a407ec4d9066603f44974217891a01740f4c53904f502ee00380271a1a02ec00a8389093e0e342a3831501d214e4535830513cd02ee2468d0d071e0db41c4849f09aa0c5427184270176085c5ac827b025207a410342178eba232410488d083d30a8c0a68b9c817703a42c484cf01e6017c175405d8666210a003cd0d000e005402e80bb05a634340efc0cb036f175419988850a7215f421a850281970ccc3a540bb80ba001c00a80bb004e343406584cb0536064e2ea8389093e2c1c62081290b7a11020c6c48d0e9e1d2c29c837d04f5032e68687fe80bb001c02e80cb071a377202ecd0d000e0a0401c81e903260294013805d002a0e340c682df0a6604a4586804280bb0a041428015071a00e40f48d8500ba0e040db80cd0b4506de4fc81f713dd017601c81e908ce0ea40ef805d1326083c548419395be325c0b940cb800e0a0413b8285002a02ec1c48591093e0e342a38c4106aa04844f0815702f2017c0214007819613c427c81b7036a131c0038543082e0932065c38f06da009c6868193007207a406582d3007236141ab81fd099612342de827b1a4a085c70c41fd900a124c39840cb8326009c0fe80391a1a36141c7836d01960d5e02e86e302e5017602e83e9192d032e1c7836d0dc60e3c2c4803903d234346c2836d02e62e7464b814d047a032c151c17f0baa179c1ab40cb81a60a8c40c87330196205a151c2b913fa27dc1518a0483fb064c01c81e91a1a36141c7836d014a009c223812915be153c1f4854700ba07f468a875d01fa20722a7c3a90a6705fc26586611749111e01c81e91a1a36140b9805d192e0fa412f43a98b12034c40e83a903be27ea10bc205042e28f213dc5d50b7a37445ec4193817602940138d0d0712127c2a38c410252064c13d817903fa055c0f4427b814a0e2424f83150176310409481930a8e34dc2a78cf1197a012c20b827b0976111c34341939ab2064a13dc1290b12151c0fd80a503a20be413d8afd0a66111e2e98193899216f42208ba5040e2c1c337817f032510be6ba8302839f14e43a6414b888e10bc61d412b8256052a0d2c1cf0006125c26981a505ad077e0ef88428b470ccc39c45a186c220ea2cdc3770e85165e1b78377108516561eb897a8b1b20f41b0882e8b170adc39c436f86de0df442445838ff21e2c5db881c8b03198c1ec44a389461e722bfc9150792246a283c81d0e6631643fc44cd86ce1c9a0bac40102e9109639e87310ac6109225bc7310e721d0c39f80d30b010f561ea879c879f00e40af411f823e233a03cc079079e369408a41af923a06bc48d44678ac6214a157cceb055d0b7e00982de88cb1ccc1b3875088c724743ba8209122907661b388ae800b126c00281d887e7133469143d58f121a4c44d8dec865b0cbc3c8430587020cb2178ca19032226e216bc3f301c9001659385071a86118c0028cdd174d076624d8b2718e2119c5d3813d03b22b8a0fdc63b03f508fe43d819883cf0b5c1ea41d5887a)) (q (ReplayFast.packedGroup 6 0xdb403c8c471956018c013809d00963674117805116060324231404b844a0116022804b1606097a04ecd69022901e61c4853f079d00f600282c1071e0e140fd836d001e01e41b3803d036a07240e3822b04422ccc04e822b036a14d40fd83890a7a2bec071844f09a632b405540e3804e147c24683b504f6028a01ec1fb0c16089401e841b010a363c014829302d60baa03cc00505820e3c1c281fb06da003c03c81b5038e08ac1108b33011e027626285250a520bac0748d8501c6027406b8d69051d033e6558b41023a2c12064cc9104f5023e00281c9036a0b041c7838503f60e2429e8afb011e172c2c3825909a602ae157835c811f0e24002853505820e3c1b68081089e134c15780ce8103009c229848d04f501e6305803d17e2311c055403d844a0e2403d8aed0a7a04540af850d0aaa352405f809509fe334c57e400f800a0b0424f8d0d03f601ac01e8079189a02040e481c71666023c00783890bf2020c54987c30b12120426f8b2307b1028e0d78774811f311404785ca801f00141608079189a127c0358d0d03f600f404081c7166607240078367071e0db40648b9d168205340a98027075e007411e80a3051e27842bf82a30b7a042c53b40c99a1a07ec1c7836d093e04a40578027026e1b8400e89e106be12c2057c0a5062a2d6423140a596b215fa040c2c1189a127c035860b046230dc03b852f0a6204c45ce8153003a08f4145828913c2359a03cc005058234340fd849f00d600f403c81b50392071c1158b3302e605e40a9801d029208f40678c4519ba2bf203cc0050582127c03c8d0d03f601ac01e860b0102020c0a981651b2a1bbc11e828b051227846b4403d838a10f46e0860b0106365400e823d05160a244f08d691ace30da007c005093e01ac1608d0d03f600f40078c4d188a172c61b81c9038e023e12c808e80d701ac082408f96662bf411e8126801f0014160803d189a34340fd838f06da02bc0e481c7001e1124047815702a6007411e80a502e6052437089e10191029600282c11a1a07ec01e8c4d071e0db405781c9038e003c224808f02ae054c00e823d1666121407c849f02622d040138b59014a028e11e8287014635246b382dd15f9028e26a8315052e0fec07480a2814b0a3c4f082ef0929023e160838f06da127c5ce8179025211540358b5901e5003e62681fb06da0cfc12583890bf2020c0368a930f8632740fe80e9046a2ccc0a6848102a6109c26f8399191e034c0f8801d03de154c290808f051e029407e86710d4e1aac35686470c72188c0cf84a5095a10941fa8835109e20fc36f86dd001e0e6a07ec74308ce0eca07cc2c1071e0db4243847f186a30a4549812900d6039c079c0270aee134c69086e1026e27841af83f901f1039e5ac8448815f08c461b82370a5e14c40418131015500f600282c11a1a07ec1c780af1b5231142e58d61188e161c2878afb09a614141c48ceb00da00f42d781ef037d02be1608d0d03f6127c05781b5038e08ac0b9817902ae054c00e8149047a033e2bb8d2104ae0ec4064c35f051d02be24f807905820e3c1b6808102ae182c04181650157018c054c7371076022c4194081893e0b045ce8a9302f200ac03581310a520ef46d68315022901e6243847f19762a4c2768d9e80af0c1c0908302806f00040894025866a1e3a00ac8f30009003e2ec85e705ca157c2b082f30c6e139c16685bb0899001e09f8024800b001c0078015063a00141c7838700ae0f743888365006d015e283878a801f001c002800f00ae2d941c3816116da2dbc0d58b53097612fc04084790ba6138c2138079010e138c2138539011b15f45c088a31801021e19d80ae80f301e419d808d0e55015e0078005015202ac02b833b056e19ac3d3854d06ee1aac2be868517ae1eac1c4808b0f51015e057853b029e015c15b80cd17c2187c31086130c1a05b404380fe815f0d943f140ab800a003c054833b07e102a6003800f000a02a405580af067602ee335851c815f0cec25140ab801e001400380a906761332054c38303ce04e45138b1b0d6a0ac4131407986761cba007c007000a01e45b2800e811b0ddc05740818656339c02686950156039c1dc84e1083d01e603c800f801e0ae419d879d0f260dfc1bb8bb50d561a145eb879707120e9a03cc383001e0cec3ce878907aa0e0411c808b015e32a43ca8427181d003e19d8720800f00140038015071e003c03c8081066a1c22040c005000e00541c7800f00f20e1419a885f0ea619ac45c407986da1edc3e08c2b0d5a188c573879f070a017e1b287b8801f001c00a838f06da0202003c33b001e001c002833306ca1f62007c007000a0cec19987df0e520afc335857d0f4a2e0c23d8bf70d561a143418bd7084e1f6c26a84e2800f0014199833b0f2100160038015001e00141c7836d070e1c4404083650eaa00de33588c0800f003c002803700be009c0038365000e00dc1c3836d173e04a45ac80a91119001e01b8387173e001c1b6812916b201e4405405f801e10b424f8159089e017c257838d017501e609480790bd2127c06685a102d2119c1c483150a8e03a41c68a00806f00dc1b28037011a2e7c09480c9111a199c0138577027e109c06740c982fe02a4334855b1772199c01340a982fe13443bf80cd0a720a744878bb9004e16f45d284410622) (q (ReplayFast.packedGroup 6 0x20cc1618834801f0d9c0008049004e0b141c7836d001e114c1778b58801f00040248027058a0e3c1b68cdf001e1dac19b8052801f0004076848d01ce04a4618820704f61122006c0cd01a2201a003c5830ff2060c4094005838a12f40378039186d0006002800f038a0b04000822d001a125c22781a5005e07d44798383000e07ec2bb8389004a365460e815d1b3d003e00282c1000208b400684d3092e113c0008005058207ec00780371836005402386c700262d340e481c702ba012c56f8199051e0dc4124404b87120c546038d9f0095011e2bb84a909ea176c02381c700a2013c21d8bd480a334242698497089e228418a83a1091e012e16582348027134c24b802f0026301c0f28236808f2d042698497005e004c2478d76806f003c006849700020014160842d173e0564035813d026e31b41c785771b2a007401281c9043e00dc5a18419065100de2bb84d3092e113c69086e108020fe418a80b3051e027c261834109ea176c1de8130804b0034269844f000a0b0401780b302ea0a246378d21069e0e8a006c005058200041168025001900ae0e282c1060e015c66585f71baa129c6b285ee801b001400681c5001e0004160838f0056355c6888d071a8233241c48bf11aed00ae18383030bee0c6c18c831700562d22012c1fb001a131c00281c5001e009c00082c1093e2e7c6e0806b026a31b41c7812906da00dc1188bed013a009418184d5062a278416885ef05120d041d18b590b120d942de819b12d500de1c78159093e0c8418b83031aae34446a0826b01ed009600282c1071e0db40008b9f025231b40068135093e01ac6e081fb098e07140078027013a27842f7855d16b211b200cc3650ab100362e5800f004e000400282c1071e0db41c38019001a051c229857110620e743c740198b96009c264849f085a2e7c0ac8c6d00ee04a40a480af024217041b38ad1043e0ca42e98b5906122132007c001064e0012006c367001a37244408bcd0ee9003625180bb09990006000800d000a07140078007092e113c16081a5005e07d400c8577071203ac2378d9f008e2fc200cc44f038a0c0469688a10246367c2374007892e001a007c005001a071400082c1097a01bc61b8389016e00dc00281c5058204ec6a48d4119a100360008005058200340078019071e00942bb802f038e014421d82e700950146269849718361b4c02786c70da231e45ed870a809f134c24b844f09522d0427d85ad1a92028411d828e805f134c24b805100060b5a012c38f06da009c176801180220d940958b59121d0046012858c801f003400080050582127c69f838f00d60cf413c815506da04a404180771b4600446ca800f026e15dc0ce801c801f009c1b0836716b22122006c001000a0b04007800d195a0e3c1c4836d002200bc0e481c70096311c2a085270a52033a017c06f188a2b4200cc019009e00ba00cc36106ce1b02009c44f114211843638d611aba2d3412483ff1a21003600282c10002003c1c7838906da003427a82db003200460548365095601ec487400d800a0b04000800f00260e246ca838f06da01bc0e38079001a004416c808101c20eea040c0190152118c1b284ab00f7022c4864019828e0d9c00c836105761cea037cc370a8236b44c7401380260d9c027c3650ad621e2007c4d5093e34fc1c484e3062a01ac19e827902aa365400d807708aa003c09b801d030e013c1f384f309ea346a027c4d5077a12246be85df0b620772007c6bb02b60522000c00f000200140e282c1009e01bc24b84d3034a11bc0dc85270a56120c117406f800a0714160807b1a1e01bc0e98bf11a0e17ba03dc1c5016e3324214404f800a0714160849d009e06941c4805189a6091411f80e4809f001401ec1c5058200f4687807b186e011627482b10bee2e5a01ec1c5058200e605b8cc90c1614f424e83d100f617dc0a2858703820474244402f804a20ba009c01306720cb2009c4530e6e1ff43c78c8f076d0006007800505820e3c1b68385000200f40e481c70026012c01385cb028e00bc1b38081008a00e4026c5bd05e101160228235009a01445818589009d011610f80448103012c0428079046a13cc5e88531009e035c2b683d8809f172c07484630afa260c4f58a8b14be03d43bb404b889e125c0258c451afa01e4368847317aa08d402780f680f30214262404b892e113c6558b41001a04746038ca7046900be2e581470101004e002800f000200f40e381c9058231341c7838503f60e24017801303160d3443d8cab1abe0a3a017c389004e172c228802f00960d9c05185bd0afa2a2a009c389093a113c2bb84d3195a066421d81ef15fa0a3c62280bf002632aa025c0270b961144017845303fa03a42de80d30afa283201ec00505820e3c1c2836d046230dc1f0823700de13a4622852f0a62033c013814700c600f460e81d3181602a4340815f16060dac23181910afa285a01ec38900f6359c08a4001800a0b041c7838506da003c01e8001001a1b4402581c9044201e462385411956149429480270a9602041b382eb01d2035c01c852d014902062b880a880f3001411586d10a6a0b041c7836d071200e403c836705ee038a03cc389093a001429a82c1071e0db404784b9069a138c14783d31abe3484040404b801e00f4368800d000214d400282c1071e) (ReplayFast.packedGroup 6 0x132004c3db0012005e00d84fd072a13dc2c280d6801313bc27e856d0a02171c00480170002009437f82471592096c4ef820b01810156000805186d20092026c4fd002e091c026404f80020ad4012404d852206f4012403f87ca2c842064025809e009401f836706ca237c46b804d08ae19e42e588d5070601342de838114e100fe012804f06ce00fc1b2886b16ca235a01fc36706ca235c4358d0d007d0096012804f009a115c1b2803f098e01442eb849f009a0154246844b00ae23c41e485451a1a23fc3468877062a05445ca890280af175c24f804d00aa16f424684d10bce19e429b827b0bca11041b6868d0d1e04a4351869b00ae0cf42fa83150d65015e00d809b181221ca028c49f009a015447485d50792122c471864f062a1974472403f807e1f1402885d511d10146026889715e61a3c2458054807f013402a85450966175c0268055091a112c346868f0d462bcc5c38bf708b6142444b87a10af21f2c5c18c7d029a2e543e64025809e009401f804d08ae131c028838706ca23c437e809b1b921f1a028c36510d900fe027802500aa01341b288f10baa00fc3798b9e807f16f4225849109ba13443e38509029e04b4308866507821102012c383163637741678b71035a00fc1c78a27162a0c04028804903f60092028cd571996091a027c04f00a21fec4168415105a0df40274051905a0e04027c055009a14dc248827b10590136013805100920134027875f06ce1cd2027c04d00ae1cd4392804f06ca1d8a027c1ad009d0146013804d00921d1c39a83670ebe015c028872480af0124026876d0aee109c02a83bf092e059c62783150ed1014602680490e6a05fc0a78bbd0ed9013e19a8760809b013402b87fb00ae013c026849710ee01542f383bf06ce0854435805110e5015e0278577084e134c0aa8d1d0436343402b861706ca0d9c46b405780aa20b464785370119013e02a8537086e013c06587d0809f013c02b80ef018615cc053882c80af10dc29b80ca809f125c26983150412240c2ea80590d521a82026c04d009e015c5cf813f06ce19ac46f4057809e013402b87030e021f4419c88df06ca0cec47881e30649015e335804f809a20b42f385d5009e2fcc3c6404f8baa179c24b8b9f027e015429b881f092208542df88290bca0c54347837307e6209a026c497009a01541df804f104220b419785e7042a207c4148051862a313a027c0550922125c0bf804f02a219e42eb865912060c546e9404f80aa0efc24b88e90bce08544728367062a313c46a404d809a05fc027866911d1013e02686790965013641083350f19012e40a881905aa2072023c25d13d90116022826f04da26d2022c9a504e628d201ec24f134211644e4403784ce096c50f8459157100be4de8211139500b647c824f02ed00ae015826104de2972015ca2d04d228d2012c1e3059100564d582611349004e17d814080230c7c0b7400f98062112003c59706de20f2002c0370f39000600082c5000e37141c280dd001e00f40088049004e0db41c38015000a004c012812d16b200040248027002a004c0038dc5070a0e1c1b682c5001e037401e8011000a009419d82fe804b00940f4805e804b00ac3e0401380020b140038dc5070a0374007803d002201241c3800506da00ba008c33d04f2055424f889d030a01f402d81011905003e00082c5000e371466f838500920e1c05c8445022e036408d838909aa0a5c012802d01120014013836d001e0d9c008400f8002012416280071b8a337c1c283870172111408b80d902360e2426a8297004a00b40448005004e0db42298b59001e04bc009400f80020b140038dc519be0e1402483870172111408b80d902360e2426a8297004a00b40448005001e1e3a01ec4f1036a13fc13a403988560b8c2bd867f0b3d00960c482928033152425a814a800f001c00a8001058a01241c7802706da00941c18039007a00041628018807b123401e836504f62d640968db6807b021c1b288c080730004162838f004a0e0c0038049004e0db40768cdf173e04a41b28b5906250096012800100920b141c7836d000e005401e80270996123400082c50b7a00e40f4827b16b2349429a812d0aba1edc3cf839f023100f600082c500920714039803d008a30dc5f685f7016d00e617f833b00570ccc3ef40258002012401382c5071e0054003838b0002127c0328049098e082c0388cdf058a10f4599801d016a08f4144828f03a235046b38afd05f20132003c01500020b14024838f06da009401c8047000e00660e2802b1aae34446838d41199602e410940078002012401385bd00320cec0034019891a00643c9879d039e1e22023c0010092009c66f8b9f02522d64233846c8073009406a8000806f0cd4421402f80020124013802f006e0cec0f4879c806f00040248027005e03b466f8207191e13242de81e9074a194a012c001058a0e3c1b68049004e00541c18025005e07140338073007a011461b8aeb1b5a10ba017c811066a0062012c05d0ffd00663c58cdf00a500560008049004e0b141c7836d001e004c1b28015004a0e0c00c8dc9121d00960008049004e0b141c7836d001e00542de8013099612342e58d7104f634942cc8a60802b123400080ed19be15fc5ac827b02520802009c48d107613242de827b1a4a14e429b8563101e)))) (q (q (ReplayFast.packedGroup 6 0x10c01d876700ae007c12d8978803f01c41f6803d04b601045258a4d017610043198a4f0c120f1c00f403d80ba00f2038c25b147501761e2864b0c62010405d845e807b291452a829f14dd00ee0218519080a00cc051895d12be164c4b040219aa6006416380130186000200cc0c90001004e0008013058e0322009c001003201c41c6801301b6262458a802104e6269c000838d162a004c4c480db003201c4010827301960aa44cd40219486032c15489e8803300041c680650452004c06d8989162a032c0108a4305562a1a009c00100fa06d41c680050712135413e806507ee1044056803b082608a4113807509c207341d7858900ba00640098021007a01b45f3402184e60082056c07d000602b2065ca6d04e626b2063c95b12aa11644b1403d807a00844da406f80de0002010c021136d011e4f9826f008e27ca061c50b1715028e28580bd0816025404f40a1958e0954558405d889e134c03e807f018e017201bc037058e18bc0528cb106be0e2405080a30ee21ddc29b89dd04da2aba051c62f006e0b1c1c4841d18fa028c2be8462814700dc163846317ee1aac342842301860af2050c0a10c5e0e2404140a1806e08a40224083815236b2037c3890c5d00de03780c9002a028413e80850106028c01b802681930014032406f801e01bc5c540c3886e244a060c02d0182099c130824f145631cc4d440c1948e096c12a89ab18e628b205fc0bf04ba095455440bf952a09bc5624029805200c40b94003813a000c70240bb840a0782059c5b5016502e6201800080a7320402940b785f201da05ac06315a2051c0908caa81670d4c1a040158166099c00a40b3802a09b451640b1861a2922057cb210a2e0d12056c0850825014628c8050808714641258b34804b092c021400180020092055c24b066102a61258780814f092c20740a584960d42051c24b13ad0286125820c813f092c0c0409d84962c6204dc24b17f5024e1258c628123092c374408f849609c2046c24b0265022e12581a88113092c65a408784961b5a042c24b1791020e12580ac8103092c3be407f8496382a03ec24b172501ee125816280f3092c6a340778496361a039c24b03fd01c61258b1280df092c65f406d849631fa034c24b0c01019e1258afe80cb092c164405d8496090a029c28900490146125856e8097255c127825512c901264d58269136900f601e817304e628544c08a6d061606443c8403d84e62992017c02f02e100e60b8802f004d00de1b5826704a209cc2f0402f806e00f42f040098012026a00ec00900d1006600481e2802f002400e40058002014400282c7000200bc00c80170072012421f84210a8e019c1b9857315aa0e345698381100a10cc4014049800a00e400b8019005e0b1c00083730ae616242a380670afa2b6201cc017003200bc00282c7009200042a38067007216240be403998fa198c59a8108802f006400282c70566005c3c5803916fe11e423d804b071a0cd406f832b102100e60178005058e15f400c88150092009c0008025102e159c0cb881908421fe41c08052803300bc00282c70092009c00b800107120dcc00c803900a60ddc23b403986761e5c3cc85e70a7200e2017c005058e207400b8470800b015400b802f000a0e3c1b6857d0002009402480270992179c2b285fb0d4e1a6c2de85f4805f0e3c0008025070600bc1b18848805f15f40008025056a297c0008025056a198c59a88f8802f00bc1638017071e017403e8279071501763b5802e802f0024017807d051a0b1c70b8001004a127c66f876b071e01ac6178573002e01cc0a9801d012610fc26f81ef005900be0248055001200bc40e86d5004e0174000802508d6337c04d88150ae60eac40b87f9070215a202eccdf00920e3402a838f06da00bc0298026808713c46e6402f808601940f98001005e01c428d8173026a01742a38d99012212845cd806d090a01bc67f81f31b1600040128077041e080c4dd827316ea2a4203bc1f31b160004012807704da09cc5ba898c80ef25bc0fb897080df002408880b107bd017629c802f00e2010c03281f30002009402e8cd903ae13ac28c806f04062664139825d12e60f344ca406f956e09cc12e89c5079a2aca02ec065071a010c0178173185207cc000802500de01dc1cb8cf319ea017454c89f1054e2ab202ec25500b901de021842c80df0be414c83e2805f01bc29c802e80df07cc2358546805f010c032802f00860004012806f04aa09bc107899904fe2652037c00103e603c4519402f83e6000401280f1021e00bc12d826d1532262c0f68203151d010e032806f008601fc0f9854680870c3c0f9804300021e04677402f83e6270412a81f7005e07b44e2406f80ca041c03f810d03e60004012854700de043c0fc84e90cc633bc54189e7055a2902037c07f000200941b4806783e6081a032c06503e60004078807103ae144c28c858080cb0e3c0f98001004a019400d8e0d012e091c27584f30a86105c0f58383002101960008cdf0ae5004600080110049017e000882300490176107899480b7135c658846880b3327c0d381a115d1015e4db89a9054a26b2026c0010ae5006e145816f0049005e00082c7186201f400d80170c1634ec0ed401b8012002c0a14017846a37d41174009802e000427e84ef0aea331c004839310ea) (ReplayFast.packedGroup 5 0x14004826704b6291a004cb85135500160008007000a09f400a4005800a297413389b4800b09cc0244003801604940048003006606ec04a801700020014053400b80060004004804d002202dc2058499004e146402684090002031c00c4003801a0004004801300d20134203800305f2001c02880a5015209f42a8801d003e04941a4874105c2063c18b800b000a0d6c0378c0b161d004e004804d0006004c17c80010022001c013827d005d004e26b86f0800701340048001002201e442d8077010a001c01c80030001004603685af05f637e4042805a801f09fc015400980220134004840b000e003a004c00700020024029801306a601fa009c0110012001c02985550002004c0484009802209fc0044011800e006c0088347001900460038010803f0ff405740138026099c1368964803b255c12d824f12a5004e4a9826112a1003e00a80008013017c0098515000e00040258053004a18bc05480190012003c575801d0101003e003805300be004c000862f080a06cc044800e8013001c000805300be004c3178405036601ec2a880a900120224025809b01022284575800f957a16742c9800e8027001c000805f00a60024002804b071e004c04d84c10032360c1a583030181003e00788e08033002404f4013860e0302007c25515490036003838e8013102c3174007800a0024000800d06d2001a006c001001a142c1c4843918fa15dc174400d9a9e02a458f8c7c800f0e340098009001a1624000850b010e0eb41c484d50156003c01a80311a12007c0108019193e336c00380be804315944c08a0b0f5a1c8200fcd07010202d4419801f106d003e00680010a160e2405584d5075a029c046858900ca02f458080950132159405080a50152003c1e58409010611d424b8253007e08cc04081450be207c4513806308ba20cc00fc2090e6d00362c4800100ca00a424f806b001e003423e8159173e0bf411183230242005c04b8822801b040c7038001160212dc0068046801f353c26a840509c50026009838d0002007c012862f0152008424f8009062a0994074800f00aa0eb425b800d133a09b44fa400f8002127c31784d5015205641118323065611fc007855501660242010c01f00de000404180650026008401d803d0aaa027403d841b144e08cc05a8036807b003c000403b8026007c0008073001d008600f800100de020c0328013007608cc20d8020807702a40f8800b00430274007401f8002004c022401980fa022c0e1806700b1004e1c68019003e0874000801304ba290c000829f0395004e009801f02ee000200fc021003208741138229058e07cc009838d0002)) (q (ReplayFast.packedGroup 2 0x2934006897901f60f0c0088a3b0442002a008c023008202c403086050c0e18c432681b109ca0e42006c22b001716745284009800e0004016800507d6002410f8a3d0016023c4f1400b800e0a8452340098002001c002802d009a101452c83eb001208840b582948013296c11a8593083a297a002c0070002) (q (ReplayFast.packedGroup 1 0x31404980b90aae297c1ec858f0862110c52c4009800e0014001800f0001000e0038001005a01341f68005080a1024001817b07d607cc004824f149e) (ReplayFast.packedGroup 0 0xe013c0028003001209fc52e80970002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18647 : (runProg 6 (evenMask 217) (s18647,get4 s18647 0) p18647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h62 h64 h78 h80 h87 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u112 := (R u128 (R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127) 128)
  have u96 := (R u128 (R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127) 128)
  have u32 := (R u96 Z1625 96)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have good : Claims4 f s18647 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5062 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,Z7113,Z996,Z996⟩,Z1981,Z3322⟩,⟨⟨Z186,(R Z5246 u127 127),Z186,Z186⟩,⟨Z1133,(R (R Z7388 u16 16) u80 80),Z1133,Z1133⟩,(R u107 Z2234 107),Z3827⟩,⟨⟨Z380,Z5488,Z380,Z380⟩,(R (R Z1354 u92 92) u94 94),(R u113 Z2518 113),(R Z4366 u127 127)⟩,⟨⟨(R u45 Z628 45),(R (R Z6775 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u23 Z1592 23),(R u23 Z2807 23),Z4870⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5090 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,Z7227,Z1019,Z1019⟩,(R Z2044 u111 111),Z3464⟩,⟨⟨(R u65 Z239 65),Z5321,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1160 23),Z7429,(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u107 Z2277 107),Z3878⟩,⟨⟨(R u65 Z440 65),Z5657,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1404,Z2575,(R Z4733 u78 78)⟩,⟨⟨Z761,Z6904,Z761,Z761⟩,Z1768,(R (R u56 Z2862 56) u64 64),Z4922⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5132 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1088,(R (R Z7315 u16 16) u80 80),Z1088,Z1088⟩,(R u112 Z2086 112),Z3582⟩,⟨⟨Z296,(R Z5372 u127 127),Z296,Z296⟩,⟨(R u96 Z1238 96),Z7575,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u109 Z2327 109),Z4056⟩,⟨⟨Z505,(R Z5742 u127 127),Z505,Z505⟩,(R u30 Z1467 30),(R (R Z2675 u120 120) u124 124),(R Z4762 u78 78)⟩,⟨⟨Z905,Z6941,Z905,Z905⟩,Z1847,(R u62 Z2965 62),(R Z4951 u127 127)⟩⟩,⟨⟨⟨Z164,Z5197,Z164,Z164⟩,⟨(R u30 Z1106 30),(R (R Z7341 u16 16) u80 80),(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2202,Z3686⟩,⟨⟨Z344,Z5445,Z344,Z344⟩,Z1306,(R u128 (R u112 Z2478 112) 128),(R Z4160 u78 78)⟩,⟨⟨(R u107 Z557 107),(R (R Z6282 u16 16) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u62 (R u30 Z1526 30) 62),(R u62 (R u56 Z2745 56) 62),Z4801⟩,⟨⟨Z960,(R (R Z7054 u16 16) u80 80),Z960,Z960⟩,(R u45 Z1892 45),(R u60 (R u28 Z3061 28) 60),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5067 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1000 28),Z7160,(R u28 Z1000 28),(R u28 Z1000 28)⟩,Z1988,Z3357⟩,⟨⟨Z191,(R Z5257 u127 127),Z191,Z191⟩,⟨(R Z1142 u94 94),(R (R Z7393 u16 16) u80 80),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R (R u107 Z2241 107) u111 111),Z3831⟩,⟨⟨Z386,Z5591,Z386,Z386⟩,Z1360,(R u49 Z2529 49),Z4492⟩,⟨⟨(R u109 Z660 109),Z6781,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1610,(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5095 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R (R Z7293 u16 16) u80 80),Z1028,Z1028⟩,Z2050,Z3489⟩,⟨⟨Z262,Z5343,Z262,Z262⟩,⟨(R u23 Z1165 23),Z7464,(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u45 Z2307 45),Z3883⟩,⟨⟨Z459,Z5674,Z459,Z459⟩,(R Z1410 u92 92),(R u113 Z2604 113),Z4739⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z6919 u16 16) u80 80),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1775,Z2916,Z4928⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5147 u78 78) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1094 u87 87),(R (R Z7321 u16 16) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R Z2098 u120 120),Z3620⟩,⟨⟨Z300,(R Z5389 u127 127),Z300,Z300⟩,⟨(R (R Z1250 u87 87) u120 120),Z7628,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,(R u62 (R u45 Z2335 45) 62),Z4092⟩,⟨⟨(R Z510 u78 78),Z5817,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1504,(R (R Z2680 u120 120) u124 124),Z4771⟩,⟨⟨Z922,Z6964,Z922,Z922⟩,Z1858,(R (R Z2994 u124 124) u126 126),Z4957⟩⟩,⟨⟨⟨Z174,(R Z5207 u127 127),Z174,Z174⟩,⟨(R u30 Z1110 30),(R (R Z7371 u16 16) u80 80),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2206,Z3710⟩,⟨⟨(R Z350 u87 87),(R Z5453 u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u30 Z1313 30),(R u113 Z2506 113),(R (R Z4188 u78 78) u127 127)⟩,⟨⟨(R u28 Z573 28),Z6677,(R u28 Z573 28),(R u28 Z573 28)⟩,(R u62 (R u30 Z1539 30) 62),(R u62 Z2754 62),Z4806⟩,⟨⟨(R Z983 u87 87),(R (R Z7064 u16 16) u80 80),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u109 Z1931 109),(R u62 (R u45 Z3115 45) 62),Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5076 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1004 28),(R (R Z7177 u16 16) u80 80),(R u28 Z1004 28),(R u28 Z1004 28)⟩,Z1993,Z3433⟩,⟨⟨(R u1 Z200 1),Z5286,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1146 u94 94),Z7407,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u60 (R u43 Z2250 43) 60),Z3860⟩,⟨⟨Z395,Z5617,Z395,Z395⟩,(R u28 Z1368 28),(R u113 Z2551 113),(R Z4552 u127 127)⟩,⟨⟨(R u30 Z688 30),Z6801,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u49 (R u1 Z1688 1) 49),(R u56 Z2844 56),(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5116 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u92 92),(R (R Z7299 u16 16) u80 80),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u56 Z2059 56),Z3498⟩,⟨⟨Z277,Z5352,Z277,Z277⟩,⟨(R u23 Z1174 23),Z7483,(R u23 Z1174 23),(R u23 Z1174 23)⟩,(R u45 Z2312 45),Z3976⟩,⟨⟨Z478,Z5687,Z478,Z478⟩,(R u28 Z1421 28),(R u113 Z2617 113),(R Z4751 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6926 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1782,(R u113 Z2930 113),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5166 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,(R (R Z7327 u16 16) u80 80),Z1098,Z1098⟩,(R u109 (R u107 Z2139 107) 109),Z3654⟩,⟨⟨(R u23 Z310 23),(R Z5402 u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1284,Z7799,Z1284,Z1284⟩,(R u62 (R u45 Z2339 45) 62),(R Z4120 u127 127)⟩,⟨⟨(R u43 Z531 43),Z6042,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1509,(R u113 Z2712 113),Z4786⟩,⟨⟨Z927,Z6975,Z927,Z927⟩,Z1873,(R (R Z2998 u124 124) u126 126),(R Z4965 u127 127)⟩⟩,⟨⟨⟨Z178,Z5214,Z178,Z178⟩,⟨Z1114,(R (R Z7375 u16 16) u80 80),Z1114,Z1114⟩,(R u43 Z2224 43),Z3716⟩,⟨⟨Z354,(R Z5463 u127 127),Z354,Z354⟩,(R u30 (R u28 Z1320 28) 30),(R u113 Z2510 113),Z4232⟩,⟨⟨Z606,Z6717,Z606,Z606⟩,Z1584,(R Z2783 u120 120),Z4829⟩,⟨⟨(R Z988 u87 87),Z7077,(R Z988 u87 87),(R Z988 u87 87)⟩,Z1956,(R (R Z3153 u126 126) u127 127),(R Z5035 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5081 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R (R Z7186 u16 16) u80 80),Z1008,Z1008⟩,Z2020,Z3454⟩,⟨⟨(R u65 Z227 65),Z5315,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1154 23),Z7418,(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u107 Z2270 107),Z3873⟩,⟨⟨(R Z404 u80 80),Z5626,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1398,(R u113 Z2555 113),Z4628⟩,⟨⟨(R Z747 u16 16),Z6874,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1731,(R u56 Z2853 56),(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5121 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R (R Z7305 u16 16) u80 80),Z1042,Z1042⟩,(R u112 Z2077 112),Z3540⟩,⟨⟨Z289,(R Z5362 u127 127),Z289,Z289⟩,⟨(R u56 (R u23 Z1208 23) 56),Z7571,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,(R u109 Z2317 109),Z4020⟩,⟨⟨Z495,Z5726,Z495,Z495⟩,(R u60 (R u28 Z1429 28) 60),(R u60 (R u56 Z2646 56) 60),(R Z4756 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6930 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z1827 107),Z2946,Z4941⟩⟩,⟨⟨⟨Z159,(R (R Z5182 u78 78) u127 127),Z159,Z159⟩,⟨Z1102,(R (R Z7337 u16 16) u80 80),Z1102,Z1102⟩,Z2175,Z3677⟩,⟨⟨Z331,Z5435,Z331,Z331⟩,⟨Z1301,Z7843,Z1301,Z1301⟩,(R u45 (R u43 Z2393 43) 45),(R Z4148 u78 78)⟩,⟨⟨(R u107 Z548 107),(R (R Z6262 u16 16) u80 80),(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1515 u94 94),(R u113 Z2725 113),Z4791⟩,⟨⟨Z933,Z7023,Z933,Z933⟩,Z1884,(R u43 Z3018 43),Z4991⟩⟩,⟨⟨⟨Z182,Z5236,Z182,Z182⟩,⟨Z1125,(R (R Z7383 u16 16) u80 80),Z1125,Z1125⟩,(R u107 Z2229 107),Z3763⟩,⟨⟨Z366,(R Z5480 u127 127),Z366,Z366⟩,Z1341,(R u113 Z2514 113),Z4280⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z6766 u16 16) u80 80),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1588,Z2787,(R Z4848 u127 127)⟩,⟨⟨Z992,Z7087,Z992,Z992⟩,Z1970,(R Z3234 u64 64),(R Z5057 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5064 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z997 28),Z7114,(R u28 Z997 28),(R u28 Z997 28)⟩,Z1982,Z3337⟩,⟨⟨Z187,Z5247,Z187,Z187⟩,⟨Z1134,(R (R Z7389 u16 16) u80 80),Z1134,Z1134⟩,(R u107 Z2238 107),Z3828⟩,⟨⟨Z382,(R Z5493 u127 127),Z382,Z382⟩,(R (R Z1355 u92 92) u94 94),(R u113 Z2519 113),(R Z4368 u127 127)⟩,⟨⟨(R u45 Z634 45),(R (R Z6776 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u96 Z1599 96),(R (R Z2834 u120 120) u127 127),Z4877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5091 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,Z7233,Z1021,Z1021⟩,(R Z2047 u111 111),Z3465⟩,⟨⟨Z244,(R Z5326 u127 127),Z244,Z244⟩,⟨(R u23 Z1161 23),Z7430,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 Z2300 45),Z3880⟩,⟨⟨(R u65 Z446 65),(R Z5662 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1407 u92 92),(R u49 Z2579 49),Z4735⟩,⟨⟨Z764,Z6905,Z764,Z764⟩,Z1770,(R (R u56 Z2864 56) u64 64),Z4924⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5137 u78 78) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1089 u87 87),(R (R Z7316 u16 16) u80 80),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z2088,Z3585⟩,⟨⟨(R Z297 u78 78),Z5382,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1239,Z7576,Z1239,Z1239⟩,(R (R u109 Z2328 109) u111 111),Z4058⟩,⟨⟨(R Z506 u78 78),Z5790,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u30 Z1468 30),(R (R Z2676 u120 120) u124 124),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨Z906,Z6942,Z906,Z906⟩,Z1850,Z2982,Z4953⟩⟩,⟨⟨⟨Z165,Z5199,Z165,Z165⟩,⟨Z1107,(R (R Z7345 u16 16) u80 80),Z1107,Z1107⟩,Z2203,Z3688⟩,⟨⟨(R Z347 u87 87),Z5446,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1307,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z4164 u78 78)⟩,⟨⟨(R u107 Z558 107),(R (R Z6286 u16 16) u80 80),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u62 (R u30 Z1528 30) 62),(R u62 (R u56 Z2748 56) 62),Z4802⟩,⟨⟨Z970,(R (R Z7056 u16 16) u80 80),Z970,Z970⟩,(R u109 Z1918 109),(R u60 (R u28 Z3067 28) 60),(R Z5011 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5072 u78 78) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,Z7167,Z1001,Z1001⟩,Z1989,Z3392⟩,⟨⟨Z192,Z5262,Z192,Z192⟩,⟨(R Z1143 u94 94),(R (R Z7395 u16 16) u80 80),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u43 Z2244 43),Z3835⟩,⟨⟨Z389,(R Z5597 u127 127),Z389,Z389⟩,(R u28 Z1361 28),(R u49 Z2532 49),Z4528⟩,⟨⟨(R u109 Z663 109),Z6788,(R u109 Z663 109),(R u109 Z663 109)⟩,(R (R Z1624 u87 87) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5096 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z7294 u16 16) u80 80),Z1031,Z1031⟩,(R u56 Z2052 56),Z3493⟩,⟨⟨Z263,Z5344,Z263,Z263⟩,⟨(R u23 Z1166 23),Z7479,(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u45 Z2309 45),Z3884⟩,⟨⟨Z471,Z5680,Z471,Z471⟩,(R Z1411 u92 92),(R u113 Z2605 113),Z4740⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6920 u16 16) u80 80),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1779,(R u113 Z2921 113),Z4929⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5159 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R Z7324 u16 16) u80 80),Z1095,Z1095⟩,(R u45 (R u43 Z2103 43) 45),Z3632⟩,⟨⟨(R u23 Z306 23),Z5390,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1254,Z7669,Z1254,Z1254⟩,(R u45 Z2336 45),Z4096⟩,⟨⟨(R Z511 u78 78),(R Z5827 u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1505,(R u49 Z2688 49),Z4772⟩,⟨⟨Z923,Z6966,Z923,Z923⟩,Z1862,(R (R Z2995 u124 124) u126 126),Z4958⟩⟩,⟨⟨⟨Z175,Z5209,Z175,Z175⟩,⟨Z1111,(R (R Z7372 u16 16) u80 80),Z1111,Z1111⟩,(R u43 Z2216 43),Z3712⟩,⟨⟨(R Z351 u87 87),Z5455,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u30 Z1314 30),(R u113 Z2507 113),Z4220⟩,⟨⟨(R u28 Z579 28),Z6702,(R u28 Z579 28),(R u28 Z579 28)⟩,(R (R u30 Z1540 30) u32 32),Z2770,Z4807⟩,⟨⟨(R Z984 u87 87),(R (R Z7065 u16 16) u80 80),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1939,(R u45 Z3121 45),(R Z5028 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5077 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R (R Z7180 u16 16) u80 80),Z1005,Z1005⟩,Z1994,Z3434⟩,⟨⟨(R u65 Z221 65),Z5292,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u94 94),Z7411,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u43 Z2251 43),Z3861⟩,⟨⟨Z398,Z5618,Z398,Z398⟩,(R u28 Z1369 28),(R u113 Z2552 113),Z4600⟩,⟨⟨(R Z693 u16 16),Z6802,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u113 (R u65 Z1714 65) 113),(R u56 Z2846 56),(R Z4910 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5118 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1039 u92 92),(R (R Z7302 u16 16) u80 80),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u56 Z2061 56),Z3505⟩,⟨⟨Z283,Z5354,Z283,Z283⟩,⟨Z1201,Z7496,Z1201,Z1201⟩,(R u109 Z2314 109),(R Z3980 u78 78)⟩,⟨⟨Z485,(R Z5697 u127 127),Z485,Z485⟩,(R u60 (R u28 Z1422 28) 60),Z2626,(R Z4752 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6927 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z1789 43),(R u113 Z2934 113),Z4937⟩⟩,⟨⟨⟨Z139,(R (R Z5171 u78 78) u127 127),Z139,Z139⟩,⟨Z1099,(R (R Z7328 u16 16) u80 80),Z1099,Z1099⟩,(R u109 (R u107 Z2140 107) 109),Z3656⟩,⟨⟨(R u23 Z320 23),(R Z5407 u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1286,Z7808,Z1286,Z1286⟩,(R u112 (R u109 Z2356 109) 112),(R Z4124 u78 78)⟩,⟨⟨(R u107 Z542 107),Z6054,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1510,(R u113 Z2713 113),Z4787⟩,⟨⟨Z930,Z6977,Z930,Z930⟩,Z1875,Z2999,Z4980⟩⟩,⟨⟨⟨Z179,Z5215,Z179,Z179⟩,⟨(R u30 Z1115 30),(R (R Z7379 u16 16) u80 80),(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R u43 Z2225 43),Z3719⟩,⟨⟨Z356,Z5473,Z356,Z356⟩,(R u30 Z1324 30),(R u113 Z2511 113),(R Z4252 u127 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6726,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1585,(R (R Z2784 u120 120) u126 126),Z4832⟩,⟨⟨Z989,Z7078,Z989,Z989⟩,Z1964,(R u62 (R u30 Z3176 30) 62),Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5082 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1009 28),Z7191,(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2021,Z3458⟩,⟨⟨(R u65 Z231 65),Z5316,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1155 23),Z7419,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u107 Z2272 107),Z3874⟩,⟨⟨(R Z405 u80 80),(R Z5631 u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1399,(R u113 Z2556 113),(R Z4648 u127 127)⟩,⟨⟨(R Z748 u16 16),(R (R Z6885 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1742,(R u56 Z2856 56),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5126 u78 78) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,(R (R Z7307 u16 16) u80 80),Z1067,Z1067⟩,(R u112 Z2080 112),Z3575⟩,⟨⟨Z292,Z5364,Z292,Z292⟩,⟨(R u56 (R u23 Z1211 23) 56),Z7572,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,(R u109 Z2324 109),Z4028⟩,⟨⟨Z499,(R Z5731 u127 127),Z499,Z499⟩,(R u60 (R u28 Z1433 28) 60),(R u56 Z2647 56),(R Z4757 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6932,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u107 Z1828 107),(R u62 Z2953 62),Z4943⟩⟩,⟨⟨⟨Z160,Z5193,Z160,Z160⟩,⟨(R u30 Z1103 30),(R (R Z7338 u16 16) u80 80),(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z2176,Z3680⟩,⟨⟨Z333,Z5436,Z333,Z333⟩,⟨Z1302,Z7844,Z1302,Z1302⟩,(R u45 (R u43 Z2394 43) 45),(R Z4156 u78 78)⟩,⟨⟨(R u107 Z551 107),(R (R Z6266 u16 16) u80 80),(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1516 u94 94),(R u113 Z2726 113),Z4793⟩,⟨⟨Z934,Z7027,Z934,Z934⟩,Z1885,(R u107 Z3041 107),Z4994⟩⟩,⟨⟨⟨Z183,Z5238,Z183,Z183⟩,⟨Z1127,(R (R Z7384 u16 16) u80 80),Z1127,Z1127⟩,(R u107 Z2230 107),Z3769⟩,⟨⟨Z372,Z5481,Z372,Z372⟩,Z1342,(R u113 Z2515 113),(R Z4312 u127 127)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z6767 u16 16) u80 80),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u23 Z1589 23),(R u56 Z2795 56),Z4851⟩,⟨⟨Z993,Z7092,Z993,Z993⟩,Z1972,(R Z3235 u64 64),(R Z5058 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5065 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z998 28),Z7115,(R u28 Z998 28),(R u28 Z998 28)⟩,Z1985,Z3351⟩,⟨⟨Z189,Z5250,Z189,Z189⟩,⟨Z1137,(R (R Z7390 u16 16) u80 80),Z1137,Z1137⟩,(R u107 Z2239 107),Z3829⟩,⟨⟨Z383,(R Z5498 u127 127),Z383,Z383⟩,(R (R Z1356 u92 92) u94 94),(R u113 Z2521 113),Z4472⟩,⟨⟨(R u109 Z657 109),(R (R Z6777 u16 16) u80 80),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u96 Z1601 96),(R (R (R Z2835 u87 87) u120 120) u127 127),Z4883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5093 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z7234,Z1025,Z1025⟩,(R Z2048 u111 111),Z3467⟩,⟨⟨Z247,Z5340,Z247,Z247⟩,⟨(R u23 Z1163 23),Z7431,(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u45 Z2301 45),Z3881⟩,⟨⟨(R u65 Z449 65),Z5672,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1408 u92 92),(R u113 Z2602 113),Z4736⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z6917 u16 16) u80 80),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1772,(R (R u56 Z2865 56) u64 64),Z4925⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5140 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1090 u87 87),(R (R Z7317 u16 16) u80 80),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u112 Z2090 112),Z3602⟩,⟨⟨(R Z298 u78 78),Z5383,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 Z1241 96),Z7608,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2329,Z4080⟩,⟨⟨(R Z507 u78 78),Z5796,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u30 Z1471 30),(R Z2677 u120 120),Z4768⟩,⟨⟨Z920,Z6954,Z920,Z920⟩,Z1853,Z2992,Z4954⟩⟩,⟨⟨⟨Z172,Z5200,Z172,Z172⟩,⟨Z1108,(R (R Z7349 u16 16) u80 80),Z1108,Z1108⟩,Z2204,Z3707⟩,⟨⟨Z348,Z5447,Z348,Z348⟩,(R u30 (R u28 Z1308 28) 30),(R u49 Z2490 49),(R Z4166 u78 78)⟩,⟨⟨Z559,Z6302,Z559,Z559⟩,(R u62 (R u30 Z1529 30) 62),(R u62 (R u56 Z2749 56) 62),Z4804⟩,⟨⟨Z971,(R (R Z7060 u16 16) u80 80),Z971,Z971⟩,(R u109 Z1924 109),(R (R u60 Z3073 60) u64 64),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5073 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z7170,Z1002,Z1002⟩,Z1990,Z3395⟩,⟨⟨Z193,(R Z5267 u127 127),Z193,Z193⟩,⟨Z1144,Z7399,Z1144,Z1144⟩,(R u60 (R u43 Z2245 43) 60),Z3858⟩,⟨⟨Z391,Z5599,Z391,Z391⟩,(R u28 Z1362 28),(R u113 Z2549 113),Z4530⟩,⟨⟨(R u109 Z664 109),Z6789,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u128 (R u96 Z1660 96) 128),(R u56 Z2841 56),(R Z4906 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5101 u78 78) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1034,(R (R Z7295 u16 16) u80 80),Z1034,Z1034⟩,(R u56 Z2055 56),Z3495⟩,⟨⟨Z267,Z5345,Z267,Z267⟩,⟨(R u23 Z1167 23),Z7480,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u45 Z2310 45),Z3885⟩,⟨⟨Z472,Z5681,Z472,Z472⟩,Z1412,(R u113 Z2614 113),Z4745⟩,⟨⟨(R Z776 u111 111),(R (R Z6924 u16 16) u80 80),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1780,(R u113 Z2924 113),Z4930⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5164 u78 78) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R (R Z7325 u16 16) u80 80),Z1096,Z1096⟩,(R u45 (R u43 Z2114 43) 45),Z3633⟩,⟨⟨(R u23 Z308 23),Z5391,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1258,Z7678,Z1258,Z1258⟩,(R u62 (R u45 Z2337 45) 62),Z4098⟩,⟨⟨Z512,(R Z5842 u127 127),Z512,Z512⟩,Z1506,(R u49 Z2694 49),Z4778⟩,⟨⟨Z924,Z6967,Z924,Z924⟩,Z1863,(R Z2996 u124 124),Z4959⟩⟩,⟨⟨⟨Z176,Z5211,Z176,Z176⟩,⟨(R u30 Z1112 30),(R (R Z7373 u16 16) u80 80),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u43 Z2222 43),Z3713⟩,⟨⟨(R Z352 u87 87),Z5456,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u30 (R u28 Z1318 28) 30),(R u113 Z2508 113),Z4224⟩,⟨⟨(R Z587 u16 16),(R (R Z6715 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1572,(R (R Z2781 u120 120) u126 126),(R Z4812 u127 127)⟩,⟨⟨(R Z985 u87 87),Z7069,(R Z985 u87 87),(R Z985 u87 87)⟩,Z1943,(R u109 Z3150 109),Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5079 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z1006 28),(R (R Z7184 u16 16) u80 80),(R u28 Z1006 28),(R u28 Z1006 28)⟩,Z2017,Z3451⟩,⟨⟨(R u65 Z225 65),(R Z5302 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1149 23),Z7415,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u60 (R u43 Z2252 43) 60),Z3866⟩,⟨⟨(R Z400 u80 80),(R Z5624 u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1386,(R u113 Z2553 113),(R Z4620 u127 127)⟩,⟨⟨Z724,Z6813,Z724,Z724⟩,(R u113 (R u65 Z1720 65) 113),(R u56 Z2847 56),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5119 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u92 92),(R (R Z7303 u16 16) u80 80),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u56 Z2065 56),Z3517⟩,⟨⟨Z285,Z5355,Z285,Z285⟩,⟨(R u56 (R u23 Z1205 23) 56),Z7507,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,(R u109 Z2315 109),Z3984⟩,⟨⟨Z488,Z5719,Z488,Z488⟩,(R u60 (R u28 Z1423 28) 60),Z2628,(R Z4753 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6928 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z1815 107),(R u113 Z2937 113),Z4939⟩⟩,⟨⟨⟨Z141,(R Z5172 u78 78),Z141,Z141⟩,⟨(R u30 Z1100 30),(R (R Z7329 u16 16) u80 80),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u109 (R u107 Z2141 107) 109),Z3671⟩,⟨⟨Z328,Z5431,Z328,Z328⟩,⟨Z1292,Z7833,Z1292,Z1292⟩,(R u112 (R u109 Z2357 109) 112),(R Z4126 u78 78)⟩,⟨⟨(R u107 Z545 107),(R (R Z6170 u16 16) u80 80),(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1513 u94 94),(R u113 Z2714 113),Z4788⟩,⟨⟨Z931,Z6978,Z931,Z931⟩,Z1876,(R u60 (R u43 Z3005 43) 60),Z4985⟩⟩,⟨⟨⟨Z180,Z5216,Z180,Z180⟩,⟨Z1122,(R (R Z7380 u16 16) u80 80),Z1122,Z1122⟩,(R u107 Z2226 107),Z3735⟩,⟨⟨Z359,Z5474,Z359,Z359⟩,(R u30 Z1325 30),(R u113 Z2512 113),Z4262⟩,⟨⟨(R Z613 u80 80),(R (R Z6732 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u23 Z1586 23),(R Z2785 u126 126),(R Z4837 u127 127)⟩,⟨⟨Z990,Z7079,Z990,Z990⟩,Z1965,(R (R u62 Z3179 62) u64 64),(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5087 u78 78) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,Z7200,Z1016,Z1016⟩,Z2032,Z3460⟩,⟨⟨(R u65 Z232 65),Z5318,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1158 23),Z7420,(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u112 (R u107 Z2273 107) 112),Z3875⟩,⟨⟨(R u65 Z434 65),(R Z5637 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1400,(R u113 Z2557 113),(R Z4672 u127 127)⟩,⟨⟨(R Z749 u16 16),Z6898,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1754,(R u56 Z2859 56),(R (R Z4920 u78 78) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5127 u78 78),Z87,Z87⟩,⟨Z1076,(R (R Z7308 u16 16) u80 80),Z1076,Z1076⟩,Z2082,Z3578⟩,⟨⟨(R Z294 u78 78),Z5365,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 Z1217 56),Z7573,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 Z2325 109),(R Z4048 u127 127)⟩,⟨⟨Z500,Z5732,Z500,Z500⟩,(R (R u28 Z1434 28) u32 32),Z2664,(R Z4760 u78 78)⟩,⟨⟨Z883,Z6933,Z883,Z883⟩,Z1833,(R u62 (R u60 Z2958 60) 62),Z4944⟩⟩,⟨⟨⟨Z161,Z5195,Z161,Z161⟩,⟨(R u30 Z1104 30),(R (R Z7339 u16 16) u80 80),(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2178,Z3683⟩,⟨⟨Z335,Z5437,Z335,Z335⟩,⟨Z1304,Z7849,Z1304,Z1304⟩,(R u45 (R u43 Z2395 43) 45),(R Z4157 u78 78)⟩,⟨⟨(R u107 Z554 107),(R (R Z6270 u16 16) u80 80),(R u107 Z554 107),(R u107 Z554 107)⟩,(R Z1517 u94 94),Z2734,(R Z4798 u127 127)⟩,⟨⟨Z936,Z7029,Z936,Z936⟩,Z1887,(R u107 Z3045 107),Z4996⟩⟩,⟨⟨⟨Z184,Z5239,Z184,Z184⟩,⟨Z1128,(R (R Z7385 u16 16) u80 80),Z1128,Z1128⟩,(R u107 Z2232 107),Z3823⟩,⟨⟨(R Z377 u16 16),Z5482,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1343,(R u113 Z2516 113),Z4328⟩,⟨⟨Z618,(R (R Z6771 u16 16) u80 80),Z618,Z618⟩,(R u23 Z1590 23),(R u56 (R u23 Z2796 23) 56),Z4853⟩,⟨⟨(R u28 Z994 28),Z7095,(R u28 Z994 28),(R u28 Z994 28)⟩,Z1975,(R Z3236 u64 64),(R Z5060 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5066 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z7149,Z999,Z999⟩,Z1986,Z3352⟩,⟨⟨Z190,Z5252,Z190,Z190⟩,⟨Z1140,(R (R Z7392 u16 16) u80 80),Z1140,Z1140⟩,(R u107 Z2240 107),Z3830⟩,⟨⟨Z385,Z5587,Z385,Z385⟩,(R (R Z1359 u92 92) u94 94),(R u49 Z2525 49),Z4488⟩,⟨⟨(R u109 Z659 109),Z6779,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u96 Z1604 96),(R (R Z2836 u87 87) u120 120),(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5094 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,Z7246,Z1027,Z1027⟩,Z2049,Z3488⟩,⟨⟨Z261,Z5341,Z261,Z261⟩,⟨(R u23 Z1164 23),Z7442,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 Z2306 45),Z3882⟩,⟨⟨Z455,Z5673,Z455,Z455⟩,(R Z1409 u92 92),(R u113 Z2603 113),Z4738⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z6918 u16 16) u80 80),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1774,(R (R u56 Z2866 56) u64 64),Z4926⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5142 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),(R (R Z7320 u16 16) u80 80),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u112 Z2093 112),Z3613⟩,⟨⟨(R Z299 u78 78),Z5384,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u96 Z1244 96),Z7627,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u45 Z2334 45),Z4088⟩,⟨⟨(R Z508 u78 78),(R Z5806 u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1503,(R (R Z2679 u120 120) u124 124),Z4769⟩,⟨⟨Z921,Z6959,Z921,Z921⟩,Z1856,(R (R Z2993 u124 124) u126 126),Z4955⟩⟩,⟨⟨⟨Z173,Z5202,Z173,Z173⟩,⟨(R u30 Z1109 30),(R (R Z7351 u16 16) u80 80),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2205,Z3708⟩,⟨⟨(R Z349 u87 87),Z5448,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u30 Z1312 30),(R u49 Z2505 49),(R Z4168 u78 78)⟩,⟨⟨Z565,Z6674,Z565,Z565⟩,(R u62 (R u30 Z1538 30) 62),(R u56 Z2750 56),Z4805⟩,⟨⟨Z982,(R (R Z7063 u16 16) u80 80),Z982,Z982⟩,(R u109 Z1925 109),(R u62 (R u45 Z3108 45) 62),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5075 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1003 28),(R (R Z7173 u16 16) u80 80),(R u28 Z1003 28),(R u28 Z1003 28)⟩,Z1991,Z3417⟩,⟨⟨Z194,Z5279,Z194,Z194⟩,⟨(R Z1145 u94 94),Z7406,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u43 Z2246 43),Z3859⟩,⟨⟨Z392,(R Z5607 u127 127),Z392,Z392⟩,(R u28 Z1365 28),(R u113 Z2550 113),Z4532⟩,⟨⟨(R Z665 u78 78),Z6794,(R Z665 u78 78),(R Z665 u78 78)⟩,(R u96 (R (R (R Z1672 u80 80) u92 92) u94 94) 96),(R u56 Z2843 56),(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5115 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u92 92),(R (R Z7296 u16 16) u80 80),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z2056,Z3496⟩,⟨⟨Z276,(R Z5351 u127 127),Z276,Z276⟩,⟨(R u23 Z1172 23),Z7481,(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u45 Z2311 45),Z3886⟩,⟨⟨Z475,(R Z5686 u127 127),Z475,Z475⟩,(R u60 (R u28 Z1417 28) 60),(R u113 Z2616 113),(R Z4750 u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6925 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1781,(R u113 Z2928 113),Z4931⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5165 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1097 30),(R (R Z7326 u16 16) u80 80),(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R u109 (R u107 Z2129 107) 109),Z3641⟩,⟨⟨Z309,(R Z5396 u127 127),Z309,Z309⟩,⟨Z1281,Z7683,Z1281,Z1281⟩,(R u45 Z2338 45),Z4100⟩,⟨⟨(R u43 Z519 43),Z5957,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1507,(R u113 Z2708 113),(R Z4783 u127 127)⟩,⟨⟨Z926,Z6969,Z926,Z926⟩,Z1870,(R Z2997 u126 126),Z4960⟩⟩,⟨⟨⟨Z177,Z5213,Z177,Z177⟩,⟨(R u30 Z1113 30),(R (R Z7374 u16 16) u80 80),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u43 Z2223 43),Z3715⟩,⟨⟨Z353,Z5458,Z353,Z353⟩,(R u30 (R u28 Z1319 28) 30),(R u113 Z2509 113),Z4228⟩,⟨⟨Z593,Z6716,Z593,Z593⟩,(R u23 Z1583 23),(R (R Z2782 u120 120) u126 126),Z4827⟩,⟨⟨Z986,Z7074,Z986,Z986⟩,Z1949,(R u109 Z3151 109),Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5080 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z1007 28),(R (R Z7185 u16 16) u80 80),(R u28 Z1007 28),(R u28 Z1007 28)⟩,Z2018,Z3452⟩,⟨⟨(R u65 Z226 65),Z5314,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1152 23),Z7417,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u112 (R u107 Z2269 107) 112),Z3868⟩,⟨⟨(R Z403 u80 80),Z5625,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1397,(R u113 Z2554 113),Z4626⟩,⟨⟨(R Z746 u16 16),Z6824,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u113 (R u65 Z1723 65) 113),(R u56 Z2852 56),(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5120 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1041 u92 92),(R (R Z7304 u16 16) u80 80),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u56 Z2068 56),Z3521⟩,⟨⟨Z286,Z5357,Z286,Z286⟩,⟨(R u23 Z1207 23),Z7557,(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u109 Z2316 109),Z4016⟩,⟨⟨Z489,(R Z5724 u127 127),Z489,Z489⟩,(R u60 (R u28 Z1428 28) 60),(R u60 (R u56 Z2645 56) 60),(R Z4755 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6929 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z1819 107),Z2942,Z4940⟩⟩,⟨⟨⟨Z158,(R (R Z5177 u78 78) u127 127),Z158,Z158⟩,⟨Z1101,(R (R Z7335 u16 16) u80 80),Z1101,Z1101⟩,Z2155,Z3672⟩,⟨⟨Z330,Z5432,Z330,Z330⟩,⟨Z1293,Z7837,Z1293,Z1293⟩,(R u109 Z2360 109),(R Z4140 u78 78)⟩,⟨⟨(R u107 Z547 107),(R (R Z6242 u16 16) u80 80),(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1514 u94 94),(R u113 Z2720 113),Z4790⟩,⟨⟨Z932,Z6980,Z932,Z932⟩,Z1882,(R u60 (R u43 Z3009 43) 60),(R Z4990 u127 127)⟩⟩,⟨⟨⟨Z181,(R Z5221 u127 127),Z181,Z181⟩,⟨Z1124,(R (R Z7381 u16 16) u80 80),Z1124,Z1124⟩,(R u107 Z2228 107),Z3756⟩,⟨⟨Z365,Z5475,Z365,Z365⟩,(R u30 Z1326 30),(R u113 Z2513 113),Z4272⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z6764 u16 16) u80 80),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u23 Z1587 23),(R (R Z2786 u120 120) u126 126),Z4843⟩,⟨⟨(R u28 Z991 28),Z7083,(R u28 Z991 28),(R u28 Z991 28)⟩,Z1967,(R Z3232 u64 64),(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5089 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z7215,Z1018,Z1018⟩,(R Z2043 u111 111),Z3463⟩,⟨⟨(R u65 Z237 65),Z5319,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1159 23),Z7428,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u112 (R u107 Z2275 107) 112),Z3876⟩,⟨⟨(R u65 Z437 65),(R Z5642 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1403,(R u113 Z2558 113),(R Z4692 u127 127)⟩,⟨⟨Z750,(R (R Z6901 u16 16) u80 80),Z750,Z750⟩,Z1755,(R (R u56 Z2861 56) u64 64),Z4921⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5130 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1077,(R (R Z7312 u16 16) u80 80),Z1077,Z1077⟩,(R u112 Z2084 112),Z3581⟩,⟨⟨(R Z295 u78 78),Z5367,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 Z1220 56),Z7574,(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u109 Z2326 109),(R Z4052 u78 78)⟩,⟨⟨Z501,(R Z5737 u127 127),Z501,Z501⟩,Z1466,Z2670,(R Z4761 u78 78)⟩,⟨⟨Z904,Z6934,Z904,Z904⟩,Z1837,(R u62 (R u60 Z2959 60) 62),Z4946⟩⟩,⟨⟨⟨Z162,Z5196,Z162,Z162⟩,⟨Z1105,(R (R Z7340 u16 16) u80 80),Z1105,Z1105⟩,Z2201,Z3684⟩,⟨⟨Z341,(R Z5442 u127 127),Z341,Z341⟩,Z1305,(R u128 (R u112 Z2475 112) 128),(R Z4159 u78 78)⟩,⟨⟨(R u107 Z556 107),(R (R Z6274 u16 16) u80 80),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1518,(R u62 (R u56 Z2736 56) 62),Z4800⟩,⟨⟨(R u23 Z941 23),Z7032,(R u23 Z941 23),(R u23 Z941 23)⟩,Z1888,(R (R Z3047 u124 124) u127 127),(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z185,Z5241,Z185,Z185⟩,⟨Z1131,(R (R Z7386 u16 16) u80 80),Z1131,Z1131⟩,(R u107 Z2233 107),Z3826⟩,⟨⟨(R Z378 u16 16),(R Z5487 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1353,(R u113 Z2517 113),Z4340⟩,⟨⟨(R u45 Z622 45),(R (R Z6774 u16 16) u80 80),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1591,(R u56 (R u23 Z2797 23) 56),(R Z4858 u127 127)⟩,⟨⟨Z995,Z7103,Z995,Z995⟩,Z1979,Z3237,(R Z5061 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18647 ok18647)
