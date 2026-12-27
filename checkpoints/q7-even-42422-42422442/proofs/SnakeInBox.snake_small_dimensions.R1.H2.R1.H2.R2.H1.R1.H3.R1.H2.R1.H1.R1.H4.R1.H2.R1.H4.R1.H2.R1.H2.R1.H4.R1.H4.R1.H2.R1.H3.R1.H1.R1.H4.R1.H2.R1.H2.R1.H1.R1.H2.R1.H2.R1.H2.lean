import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s39603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 882806692772347960) (lf 57349)) (node (lf 15503515783) (lf 927851485340483656) (lf 9003074071839315427408) (lf 15503515783)) (node (lf 106115557171361) (lf 8855274919476792344620) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013430876934635680) (lf 1153035862943596552) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 110511187370119) (lf 3359067) (lf 7674674287159932289060) (lf 110511187370119)) (node (lf 59927477723173) (lf 918834389206007862) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 7600977398250670227520) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 1098971775351734284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013723795) (lf 107215269789760) (lf 7674692304856976687146) (lf 12013723795)) (node (lf 4093943829) (lf 7822239225953552613400) (lf 4093943829) (lf 4093943829)) (node (lf 53331750412361) (lf 950373882530496562) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974511) (lf 8560136005003482988558) (lf 1974511) (lf 1974511))) (node (node (lf 14765490336) (lf 864783491727163427) (lf 8560145035292481929272) (lf 14765490336)) (node (lf 103916399648923) (lf 7822284265248361283614) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630359) (lf 1044923083607834632) (lf 1630359) (lf 1630359)) (node (lf 140753864818904) (lf 855787287454646292) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1062953976402378814) (lf 1597579)) (node (lf 3825541129) (lf 1080987066810892384) (lf 3825541129) (lf 3825541129)) (node (lf 55531042054213) (lf 8265096202707324796972) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 97859890479116) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399558) (lf 3211625) (lf 7674728330355460833316) (lf 7379454317793767399558)) (node (lf 16040583339) (lf 1080969473349779520) (lf 16040583339) (lf 16040583339)) (node (lf 15772262603) (lf 8855365006862502707272) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 140749836845068) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 1153049059365027882) (lf 10671546515)) (node (lf 101717107957927) (lf 7527172385566955733016) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 1099008065611399276) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194665) (lf 107762877497364) (lf 7584194665) (lf 7584194665))) (node (node (lf 855771900802187406) (lf 918841537910636588) (lf 9003083065844430651448) (lf 855771900802187406)) (node (lf 35738222026797) (lf 8855392005370522796062) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777865) (lf 8560036922513145774088) (lf 1777865) (lf 1777865)) (node (lf 1711434936395595836) (lf 1098992666072973332) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 1071986464424575084) (lf 13221568645)) (node (lf 1044936279962452104) (lf 774706006990356510) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8412670170696942895236) (lf 7822338321638029361206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 127554087092236) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270128132100) (lf 3277175) (lf 1153014974235623462) (lf 9887797121270128132100)) (node (lf 1369155863667114024) (lf 6198817661073102192664) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 130306155323595) (lf 116009482878988) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1098992666072973324) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 954852741401444376) (lf 8707709977384637136946) (lf 101715094462601)) (node (lf 3825655833) (lf 7084306415907579953182) (lf 3825655833) (lf 3825655833)) (node (lf 696403) (lf 1062924286097981448) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 1071946878649925652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 106113677861009) (lf 1080963977066709046) (lf 8781587031169715273788) (lf 106113677861009)) (node (lf 35738356211743) (lf 8855256902879259574312) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 8560090965708674318344) (lf 1728667) (lf 1728667)) (node (lf 17248952545) (lf 936838893184614436) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7674611236765148987428) (lf 7305658333200028598407)) (node (lf 4094009387) (lf 927833891879370792) (lf 4094009387) (lf 4094009387)) (node (lf 57729796874309) (lf 8265042167208377647162) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 140748494503948) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892706443) (lf 89620802043934) (lf 9003074048749571244070) (lf 13892706443)) (node (lf 4094107699) (lf 7600815246673852039192) (lf 4094107699) (lf 4094107699)) (node (lf 100949364644899552838074382) (lf 950357388916310052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 6789140487533087719438) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302683) (lf 900809546275553310) (lf 8781695112063214223410) (lf 1302683)) (node (lf 12953526425) (lf 7379517371482252951582) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269854716114) (lf 801715503818244104) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443662549) (lf 846774590507466772) (lf 16443662549) (lf 16443662549))) (node (node (lf 774711505958748292) (lf 1080966176089964602) (lf 9003056047545201262654) (lf 774711505958748292)) (node (lf 12819325087) (lf 7822338313941447966760) (lf 12819325087) (lf 12819325087)) (node (lf 1810645) (lf 8707709954294892953608) (lf 1810645) (lf 1810645)) (node (lf 3178761) (lf 846770199171924010) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 1071957877122252856) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 954875282128011340) (lf 8781713156148537688168) (lf 2751782949)) (node (lf 1153027620231151800) (lf 7822284272944942678060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 9003083039456151584776) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 3408225) (lf 9002839860469435924516) (lf 110510650499205)) (node (lf 130303739125925) (lf 864793392700719162) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 7822347334334842257472) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145191) (lf 882803388063301644) (lf 16175145191) (lf 16175145191))) (node (node (lf 5704425491) (lf 112163273441356) (lf 9002857878166480322602) (lf 5704425491)) (node (lf 11363716799950966112292) (lf 7379535382582227583000) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 62127843418185) (lf 1062965522885083192) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 8560145012202737745934) (lf 16040911055) (lf 16040911055))) (node (node (lf 10551960982613777399830) (lf 954870334661230632) (lf 1153029269094957112) (lf 10551960982613777399830)) (node (lf 105015911276715) (lf 7600959365160463040542) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 6125057697579801018376) (lf 5973385289) (lf 5973385289)) (node (lf 140753059381432) (lf 1062952873400696852) (lf 140753059381432) (lf 140753059381432)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1044942876427747396) (lf 1089541)) (node (lf 92919941079177) (lf 756688309945958424) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7379535399074901999670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 114354578161676) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3178861) (lf 8707800041680603316260) (lf 2885787659)) (node (lf 16040386703) (lf 1008916277358231624) (lf 16040386703) (lf 16040386703)) (node (lf 8634004080183119200394) (lf 8265069198701746569292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 1044938474622779404) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159239) (lf 774702703288090648) (lf 1153055656434892842) (lf 12282159239)) (node (lf 105015642841255) (lf 8855337958876459368472) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 74768132964360) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 130852622024724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805829777) (lf 1008900885470511148) (lf 8560145037491505184828) (lf 10805829777)) (node (lf 4362575917) (lf 7084324435803647606824) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 6936741458422261956616) (lf 1007709) (lf 1007709)) (node (lf 1711431637323710524) (lf 1099005860212703252) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 140753864228980) (lf 1006706695)) (node (lf 10994736873683535806474) (lf 900806796556959774) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6912860231) (lf 8265096208204882935862) (lf 6912860231) (lf 6912860231)) (node (lf 6778560549) (lf 747687700647411724) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794823) (lf 3375485) (lf 8560118003799113007142) (lf 43432789794823)) (node (lf 1466419) (lf 7084261376612771282968) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 116011093688332) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194605) (lf 140753058463756) (lf 7584194605) (lf 7584194605))) (node (node (lf 828750302635278472) (lf 1080953530968047640) (lf 8707718984583891894322) (lf 828750302635278472)) (node (lf 4362543145) (lf 8264898036627138740254) (lf 4362543145) (lf 4362543145)) (node (lf 1745107) (lf 6051171642093026263048) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 1062940778772611092) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 864793387533336634) (lf 8781695117560772362300) (lf 352291)) (node (lf 12953575611) (lf 7600896320263237877800) (lf 12953575611) (lf 12953575611)) (node (lf 1126020867216195738) (lf 1153019370268934152) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 17248821441) (lf 1098968479770247204) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40133852209157) (lf 3375437) (lf 1153014974101405732) (lf 40133852209157)) (node (lf 24741897609229) (lf 819749699845537836) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 8855355991966666555450) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 1044926379994693644) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892837519) (lf 94567664025635) (lf 7231925411090868355114) (lf 13892837519)) (node (lf 4094058533) (lf 6862963498122637312024) (lf 4094058533) (lf 4094058533)) (node (lf 113813078204559) (lf 1098994318561935396) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 9002749776382260445198) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 927848736225869854) (lf 1153051258925187122) (lf 10671579283)) (node (lf 34638710399027) (lf 8264961087021922041886) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 882780298318872584) (lf 974937) (lf 974937)) (node (lf 7986798647) (lf 1044932977064558612) (lf 7986798647) (lf 7986798647))) (node (node (lf 1026915284114751620) (lf 918839888039215168) (lf 9002947964452679057476) (lf 1026915284114751620)) (node (lf 1564831) (lf 8855392010868080934952) (lf 1564831) (lf 1564831)) (node (lf 778271) (lf 7231979435594699227144) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 1098971778305130538) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 936852087324147772) (lf 1335429)) (node (lf 2751782921) (lf 1008919579315667022) (lf 1153052362060709992) (lf 2751782921)) (node (lf 565315) (lf 7600959372857044434988) (lf 565315) (lf 565315)) (node (lf 843843) (lf 747675606019325964) (lf 843843) (lf 843843))) (node (node (lf 92919001391241) (lf 3514795) (lf 7674692301558441803812) (lf 92919001391241)) (node (lf 129753983303844) (lf 954865385248292922) (lf 129753983303844) (lf 129753983303844)) (node (lf 7969930299079227113608) (lf 8855392024062220468288) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145189) (lf 1098976173398310924) (lf 16175145189) (lf 16175145189))) (node (node (lf 1237015) (lf 116561319952468) (lf 8560172049193664806954) (lf 1237015)) (node (lf 34638441930791) (lf 8264979098121896673304) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 1062965523153518652) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 1153051256509267982) (lf 1974385) (lf 1974385))) (node (node (lf 105014166282395) (lf 837764093187670060) (lf 1153035866164822072) (lf 105014166282395)) (node (lf 7010609527555859234970) (lf 7600977379558972555294) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 7231862342004387381256) (lf 5973286937) (lf 5973286937)) (node (lf 1007675) (lf 1062953972912341012) (lf 1007675) (lf 1007675)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 1044949473497514064) (lf 4630585349)) (node (lf 128104447402121) (lf 864774701003046936) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 8855274924974350483510) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 17180033036) (lf 1597603) (lf 1597603))) (node (node (lf 11476885643) (lf 3162479) (lf 8781695104366632828964) (lf 11476885643)) (node (lf 130853293572238) (lf 1008918476381487180) (lf 130853293572238) (lf 130853293572238)) (node (lf 59928820162629) (lf 8855446073854818779212) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 140750105313292) (lf 15906726091) (lf 15906726091))) (node (node (lf 31337759285257) (lf 837753097467224088) (lf 7674674294856513683506) (lf 31337759285257)) (node (lf 855785096552530086) (lf 7822347312344609701912) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 132505178546321) (lf 765686706262343688) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 801730896981164052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 106113677910169) (lf 878304194132918326) (lf 7674728343549600366652) (lf 106113677910169)) (node (lf 106115557187757) (lf 7822194198753371848744) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007643) (lf 8707628889501600137224) (lf 1007643) (lf 1007643)) (node (lf 17181917422) (lf 140753461166100) (lf 17181917422) (lf 17181917422)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 7674593222366639472676) (lf 10134560903)) (node (lf 15772000427) (lf 1008893187614048286) (lf 15772000427) (lf 15772000427)) (node (lf 15503843527) (lf 7527136375461634375738) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 846766893925957644) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956875) (lf 3506557) (lf 8560136018197622521894) (lf 9731956875)) (node (lf 102816619585683) (lf 7822131139562495524888) (lf 102816619585683) (lf 102816619585683)) (node (lf 1062970472097464516) (lf 116009885581332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873069) (lf 140753461166092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7969822190145161576584) (lf 774708756708950046) (lf 8560172053591711318066) (lf 7969822190145161576584)) (node (lf 106115288719529) (lf 7084324430306089467934) (lf 106115288719529) (lf 106115288719529)) (node (lf 1744981) (lf 7231763262812585050120) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 846770192460890132) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 918841538850160698) (lf 9003074060844199149628) (lf 1400995)) (node (lf 12953575583) (lf 7527136365566029725736) (lf 12953575583) (lf 12953575583)) (node (lf 794717) (lf 8560117987306438590472) (lf 794717) (lf 794717)) (node (lf 3219847) (lf 855775199403425830) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152082650513412) (lf 3408207) (lf 7231925407792333471780) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 918828891647868972) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485861384) (lf 8265096210403906191418) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 801734195516096524) (lf 16040911047) (lf 16040911047))) (node (node (lf 114909770817679) (lf 100065222352950) (lf 1153019372550635562) (lf 114909770817679)) (node (lf 7852154917) (lf 7600833261072361553944) (lf 7852154917) (lf 7852154917)) (node (lf 936862535504150670) (lf 950360687853895722) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1648379043718709326) (lf 1153014972625010702) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 12550627467) (lf 1008913529518686238) (lf 7231970454783723536440) (lf 12550627467)) (node (lf 34638576050203) (lf 7527109338470707314718) (lf 34638576050203) (lf 34638576050203)) (node (lf 581655) (lf 1098953083653881864) (lf 581655) (lf 581655)) (node (lf 17248985273) (lf 846777889042399252) (lf 17248985273) (lf 17248985273))) (node (node (lf 88859811120682653817520134) (lf 954868685058244672) (lf 9003074065242245660740) (lf 88859811120682653817520134)) (node (lf 4362575929) (lf 7379517379178834346028) (lf 4362575929) (lf 4362575929)) (node (lf 1585320401457348696) (lf 9002866866674037407752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293453) (lf 882803394237464626) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1098981673909780540) (lf 1335431)) (node (lf 3825541157) (lf 1008922877850550356) (lf 1153055660998295662) (lf 3825541157)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 10737582092) (lf 1990885) (lf 1990885))) (node (node (lf 6198790635083801870468) (lf 3260771) (lf 1153024869706203172) (lf 6198790635083801870468)) (node (lf 12819194023) (lf 918839886764146752) (lf 12819194023) (lf 12819194023)) (node (lf 8560262142083443753096) (lf 8265060189303468556360) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145161) (lf 936849882931986444) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268893331) (lf 131952335257712) (lf 9002947950159027896362) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 7600923333064909127704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178595529) (lf 140751649865788) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 97867272699924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87421577519247) (lf 864785690951942188) (lf 1153049060304551992) (lf 87421577519247)) (node (lf 9224218816401005428890) (lf 7822347315643144585246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 9002749773083725561864) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 1071964470836232212) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 1062977066146562152) (lf 2483200005)) (node (lf 828755251310133384) (lf 954846693550620696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 101165807632396) (lf 7852597349) (lf 7852597349))) (node (node (lf 1206988890263601156) (lf 3457393) (lf 1153051257985663012) (lf 1206988890263601156)) (node (lf 7583670313) (lf 1080977169931173966) (lf 7583670313) (lf 7583670313)) (node (lf 59928551661581) (lf 8855446078252865290324) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1062957271447273484) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560988168) (lf 878307490654584856) (lf 9002839868166017318962) (lf 10330573028832560988168)) (node (lf 855784546461073558) (lf 8855446045267516456984) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8855378520966094717072) (lf 855758700151930888) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347153) (lf 882795691481792532) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15100813465) (lf 927848737836482614) (lf 9002893916859104002108) (lf 15100813465)) (node (lf 105565801365676) (lf 7084369471799921393704) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056413) (lf 6936777487219280986120) (lf 2056413) (lf 2056413)) (node (lf 16779165886) (lf 801730904363253796) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 6789167521225479897124) (lf 11208351879)) (node (lf 15771984011) (lf 837761899331797032) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 8855301948771138011194) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1044925280483049484) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124972175) (lf 107214866432035) (lf 8560226090190170095654) (lf 113810124972175)) (node (lf 1089973376620322978) (lf 6715371531134182948888) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644900102929465414) (lf 116011228725310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 1098956382188765198) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080595979) (lf 837759151492251678) (lf 8707800049377184710706) (lf 2080595979)) (node (lf 12416639145) (lf 7822194193255813709854) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632852) (lf 9002650693891923230728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679253) (lf 1062942977795899412) (lf 7852679253) (lf 7852679253))) (node (node (lf 88255274378863047984037892) (lf 954865381221621818) (lf 1153055657642852412) (lf 88255274378863047984037892)) (node (lf 105015911309471) (lf 8855301938875533361192) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 7010609499510527197192) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 1062940782262845478) (lf 3293443) (lf 3293443)))) (node (node (node (lf 84122371432583) (lf 3391829) (lf 9002812838871671652388) (lf 84122371432583)) (node (lf 4094009357) (lf 1080958478233501740) (lf 4094009357) (lf 4094009357)) (node (lf 128107132035271) (lf 7600959383852160712768) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 882798990016725004) (lf 1908841) (lf 1908841))) (node (node (lf 114358941237384) (lf 102264245608506) (lf 8707691958588081111082) (lf 114358941237384)) (node (lf 7852236857) (lf 6863008534118911098904) (lf 7852236857) (lf 7852236857)) (node (lf 1712209) (lf 1098994318964588586) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 7674674275065304383502) (lf 16175194343) (lf 16175194343))) (node (node (lf 14765260954) (lf 878296496611885096) (lf 8781496956978144444472) (lf 14765260954)) (node (lf 94905178124558541550600218) (lf 8855274911780210950174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777863) (lf 801728703729385480) (lf 1777863) (lf 1777863)) (node (lf 17248887001) (lf 1062950674377408532) (lf 17248887001) (lf 17248887001))) (node (node (lf 100616656707719) (lf 1080969474624847936) (lf 8781695128555888640080) (lf 100616656707719)) (node (lf 141300197744829) (lf 8855256905078282829868) (lf 141300197744829) (lf 141300197744829)) (node (lf 123709622460577) (lf 8560226073697495678984) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 1098976176351641650) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 936849888300892216) (lf 90117)) (node (lf 127005875298439) (lf 954873085252239432) (lf 1153051260938453072) (lf 127005875298439)) (node (lf 141300197728441) (lf 7379562415175108132908) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214430691488) (lf 1153049057083326472) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 110512261111943) (lf 3391835) (lf 8560118002699601379364) (lf 110512261111943)) (node (lf 59926403915789) (lf 954863186225037366) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 7822338327135587500096) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 140748897206284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013756563) (lf 109960827043907) (lf 8560136020396645777450) (lf 12013756563)) (node (lf 7852236837) (lf 8264961083723387158552) (lf 7852236837) (lf 7852236837)) (node (lf 62127843434569) (lf 1062965522482430002) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 8707709957593427836942) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302559) (lf 864783498371137576) (lf 8707718987882426777656) (lf 1302559)) (node (lf 138001394393267) (lf 8265006123018195828766) (lf 138001394393267) (lf 138001394393267)) (node (lf 118761350283414) (lf 1062937482117349384) (lf 118761350283414) (lf 118761350283414)) (node (lf 140753864818872) (lf 882808885621522452) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1335443) (lf 3162411) (lf 1071961175657136190) (lf 1335443)) (node (lf 7046897705) (lf 1080987063388209219) (lf 7046897705) (lf 7046897705)) (node (lf 55531042086981) (lf 8855392013067104190508) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 101158828015628) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399556) (lf 3228009) (lf 8781532974780047196196) (lf 7379454317793767399556)) (node (lf 16040419471) (lf 918844284810657864) (lf 16040419471) (lf 16040419471)) (node (lf 13758980235) (lf 8265096218100487585864) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 855787287454646284) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 878294296514854936) (lf 9003074050948594499626) (lf 12282159251)) (node (lf 101717107957911) (lf 7600959361861928157208) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579145) (lf 140753326932051) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194641) (lf 114359947362324) (lf 7584194641) (lf 7584194641))) (node (node (lf 855771900802154638) (lf 927848737165393964) (lf 1153055657374416952) (lf 855771900802154638)) (node (lf 4362575931) (lf 8855446048566051340318) (lf 4362575931) (lf 4362575931)) (node (lf 14564270233) (lf 1153012773199069192) (lf 14564270233) (lf 14564270233)) (node (lf 1711434936395464764) (lf 140751447654420) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 1099008062188847212) (lf 13221798021)) (node (lf 1400875) (lf 819742003264143390) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 129753110380556) (lf 7315693605) (lf 7315693605))) (node (node (lf 1207006484530044932) (lf 3449251) (lf 8707664934791293583398) (lf 1207006484530044932)) (node (lf 167133283975208) (lf 6346391613663047041048) (lf 167133283975208) (lf 167133283975208)) (node (lf 130305886871749) (lf 116009885581324) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194667) (lf 140751447654412) (lf 7584194667) (lf 7584194667))) (node (node (lf 101715631349897) (lf 954870333587488792) (lf 9002857882564526833714) (lf 101715631349897)) (node (lf 35737953558569) (lf 7379454321087469649950) (lf 35737953558569) (lf 35737953558569)) (node (lf 680003) (lf 1071931485486940168) (lf 680003) (lf 680003)) (node (lf 1153054011731837136) (lf 1098968476816801812) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 8265006124671624741008) (lf 1080971125167358006) (lf 9002947960054632546364) (lf 8265006124671624741008)) (node (lf 34638576148511) (lf 7084387486198430908456) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 8707664918298619166728) (lf 2056395) (lf 2056395)) (node (lf 17248952513) (lf 1044925284241702948) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3424585) (lf 8560054952304818077732) (lf 1122313)) (node (lf 3020251149) (lf 954855489643642920) (lf 3020251149) (lf 3020251149)) (node (lf 44535120437257) (lf 8855337977568157040698) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 765703198936973324) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480967) (lf 86871082819614) (lf 1153051258119880742) (lf 10671480967)) (node (lf 3825623077) (lf 7822176175558769311768) (lf 3825623077) (lf 3825623077)) (node (lf 131405666967755) (lf 950360687451242532) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994218401956012) (lf 7231862345302922264590) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1269907) (lf 900827138461597726) (lf 9003056040948131495986) (lf 1269907)) (node (lf 12416524441) (lf 7527091324072197799966) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 828737101985120264) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443547861) (lf 855781789896425492) (lf 16443547861) (lf 16443547861))) (node (node (lf 1026915284316102818) (lf 1080971125435793466) (lf 9003074061943710777406) (lf 1026915284316102818)) (node (lf 12819292319) (lf 8855355982071061905448) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 8781496930589865377800) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 882798996190953514) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1098979474886524984) (lf 1106053)) (node (lf 22542605918217) (lf 954875284275494988) (lf 9003074085033454960744) (lf 22542605918217)) (node (lf 1153027620231151776) (lf 8265006130714777223212) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876645) (lf 1153052355618258952) (lf 876645) (lf 876645))) (node (node (lf 92919001325701) (lf 3440993) (lf 1153022670682914852) (lf 92919001325701)) (node (lf 130304812884139) (lf 900822189719748666) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013001) (lf 8265069192104676802624) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257865) (lf 936846584397053964) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677893637) (lf 113259361976387) (lf 1153024870108856362) (lf 1677893637)) (node (lf 11363716799950966112276) (lf 7527109335172172431384) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62128917192781) (lf 1098994319904112696) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958119) (lf 8781532962685419290638) (lf 1958119) (lf 1958119))) (node (node (lf 10551960982613777367054) (lf 1080971124227833896) (lf 8560226100085774745656) (lf 10551960982613777367054)) (node (lf 105015911211163) (lf 7822320294045380313118) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 6567779555349635563528) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 1098981670956531732) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3326251) (lf 1062957274937262148) (lf 872488965)) (node (lf 128104447402149) (lf 774702708455473176) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 7527109351664846848054) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 127550328307724) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3244397) (lf 8781587017975575740452) (lf 2885804043)) (node (lf 16040583311) (lf 1080973871396290632) (lf 16040583311) (lf 16040583311)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 8255266859) (lf 1062952873400696844) (lf 8255266859) (lf 8255266859))) (node (node (lf 6715326495144419672198) (lf 878296495538143256) (lf 6936804531906789441586) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 7822338305145354944536) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579089) (lf 87970057125896) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363565) (lf 134151156957204) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12953329823) (lf 1008913530458210348) (lf 8707718990081450033212) (lf 12953329823)) (node (lf 532541) (lf 7379472340983537303592) (lf 532541) (lf 532541)) (node (lf 761883) (lf 7231889363602151653384) (lf 761883) (lf 761883)) (node (lf 17249034479) (lf 1071986461069115412) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 6789149506826970382372) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 918821195066474526) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893181639) (lf 8855392018564662329398) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 765702099425329164) (lf 15906709733) (lf 15906709733))) (node (node (lf 1215988393071165446) (lf 3391869) (lf 1153022670817132582) (lf 1215988393071165446)) (node (lf 3959873587) (lf 7379409281792660979736) (lf 3959873587) (lf 3959873587)) (node (lf 990906280989769924) (lf 134154579509260) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722466349) (lf 1099008059235991564) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 972865490711134344) (lf 1080971123154092056) (lf 9002866889763781591090) (lf 972865490711134344)) (node (lf 4362543129) (lf 8855193846986918133790) (lf 4362543129) (lf 4362543129)) (node (lf 1728707) (lf 6124958618387998687240) (lf 1728707) (lf 1728707)) (node (lf 7986913395) (lf 140748628738068) (lf 7986913395) (lf 7986913395))) (node (node (lf 417827) (lf 878307492936286266) (lf 9003056046445689634876) (lf 417827)) (node (lf 12953575611) (lf 7822257249148155150376) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 6936804508817045258248) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 140748495519780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134925950981) (lf 3391821) (lf 6789203550022498926628) (lf 40134925950981)) (node (lf 59926403964965) (lf 837764098355052588) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877828) (lf 7822347331036307374138) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1062940778772611084) (lf 16040927463) (lf 16040927463))) (node (node (lf 7600770206283894702214) (lf 94567664214060) (lf 8560090984400371990570) (lf 7600770206283894702214)) (node (lf 4094058517) (lf 7084324427007554584600) (lf 4094058517) (lf 4094058517)) (node (lf 131405532717199) (lf 140751649669156) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929871) (lf 7231871352502177021966) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671579275) (lf 954852741804097566) (lf 1153052358436831282) (lf 10671579275)) (node (lf 34638710399019) (lf 8855256897381701435422) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 936823494652624904) (lf 729111) (lf 729111)) (node (lf 1684411689229664310) (lf 1062947375842476052) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 10846928731713944436742) (lf 918841539252813888) (lf 1153035866970128452) (lf 10846928731713944436742)) (node (lf 1581121) (lf 8855446054063609479208) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 140748898172970) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1044938478381236284) (lf 1597573)) (node (lf 7046766631) (lf 1080977173353726030) (lf 1153055660595642472) (lf 7046766631)) (node (lf 581699) (lf 8265042159511796252716) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 846754799297871884) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3539297) (lf 8560136017098110894116) (lf 110511187435657)) (node (lf 129754989961386) (lf 1008908580776837178) (lf 129754989961386) (lf 129754989961386)) (node (lf 8560226109437932765320) (lf 8855446067257749012544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 140749434142732) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080579607) (lf 123156242235488) (lf 8707746001783609655338) (lf 2080579607)) (node (lf 34638441930775) (lf 8855274908481676066840) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178595533) (lf 1062952873400983612) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 90170691190804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88521357582479) (lf 878304193461829676) (lf 8707908139066776682552) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 7822338308443889827870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272277) (lf 7674584199774221926408) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 1098982770468175892) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1062963872007028816) (lf 1409392645)) (node (lf 101716168319113) (lf 900803498022076440) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 7527136373262611120182) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 90170691190796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3285391) (lf 9003056033251550101540) (lf 13624500363)) (node (lf 130854635782286) (lf 1080976070419546188) (lf 130854635782286) (lf 130854635782286)) (node (lf 44535388872717) (lf 8265096221399022469198) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 936853181466918924) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330428896601853558792) (lf 837759151089598488) (lf 8560118010396182773810) (lf 10330428896601853558792)) (node (lf 855785096552530070) (lf 8855364980474223640600) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 132506252353681) (lf 801715503818178568) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363537) (lf 828752495148040212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 106113677910161) (lf 864791194952532022) (lf 8560172059089269456956) (lf 106113677910161)) (node (lf 12953559227) (lf 8264916056523206393896) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608356753915930) (lf 9002776794681489833992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17181917374) (lf 140753863868436) (lf 17181917374) (lf 17181917374)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 102815948431499) (lf 1080950781652107294) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165191) (lf 7600923351756606799930) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 855774093314916364) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3539325) (lf 8707709970787567370278) (lf 9731956871)) (node (lf 133603213631667) (lf 8264852997332330070040) (lf 133603213631667) (lf 133603213631667)) (node (lf 1062970472298815684) (lf 116011630624788) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307900154029) (lf 140753863868428) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878685320454280) (lf 878296495940796446) (lf 8707746006181656166450) (lf 972878685320454280)) (node (lf 106115288719513) (lf 7379472335485979164702) (lf 106115288719513) (lf 106115288719513)) (node (lf 64327135043605) (lf 7674485120582419595272) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 882798990016725012) (lf 16846315699) (lf 16846315699))) (node (node (lf 1466531) (lf 927848738104918074) (lf 1153051259596275772) (lf 1466531)) (node (lf 1581247) (lf 7600923341861002149928) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 8707691939896383438856) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 882796797167697958) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 7674647265562168016932) (lf 79791760605869319544422404)) (node (lf 4094009381) (lf 927836090902626348) (lf 4094009381) (lf 4094009381)) (node (lf 114912455614661) (lf 8855392020763685584954) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 828755793682972684) (lf 16040911015) (lf 16040911015))) (node (node (lf 114909770817673) (lf 107214598701110) (lf 6936804527508742930474) (lf 114909770817673)) (node (lf 7852154901) (lf 7822194189957278826520) (lf 7852154901) (lf 7852154901)) (node (lf 1071971074416656526) (lf 950367284923760682) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1648379043718676558) (lf 8560090969007209201678) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 12684894363) (lf 1080953531370700830) (lf 7674692312553558081592) (lf 12684894363)) (node (lf 94902964506261946789871642) (lf 7600896314765679738910) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974871) (lf 140746615324680) (lf 974871) (lf 974871)) (node (lf 16443580633) (lf 855785088431357972) (lf 16443580633) (lf 16443580633))) (node (node (lf 12282306727) (lf 954870336271843392) (lf 1153051260133146692) (lf 12282306727)) (node (lf 1441187619047702584) (lf 7527091331768779194412) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 7674728314962298044424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326221) (lf 936846589766008882) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 140750106132540) (lf 1597575)) (node (lf 2751766537) (lf 1080980469741125716) (lf 2751766537) (lf 2751766537)) (node (lf 1663171) (lf 8855355984270085161004) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 90162369560588) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 8560145024297365651492) (lf 7379382255801213173892)) (node (lf 11476983951) (lf 927847086018904128) (lf 11476983951) (lf 11476983951)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 1044936275599491084) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671562903) (lf 131951059927107) (lf 1153035865225297962) (lf 10671562903)) (node (lf 93696104730989123407855654) (lf 7822284261949826400280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858284177) (lf 140750105600060) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584211049) (lf 101165807632404) (lf 7584211049) (lf 7584211049))) (node (node (lf 105014031999119) (lf 878307491996762156) (lf 8781713129760258621496) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 8265069173412979130398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 1153011673687425032) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 1044949469739221012) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 1071984265401319528) (lf 4630683653)) (node (lf 1044936279962468516) (lf 1008889889079164952) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412670172896167502018) (lf 8855301946572114755638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 103364830920716) (lf 7047258181) (lf 7047258181))) (node (node (lf 1207006482449645572) (lf 3482023) (lf 9003083054849314373668) (lf 1207006482449645572)) (node (lf 7583834157) (lf 1008922874427998292) (lf 7583834157) (lf 7583834157)) (node (lf 100344827939109294114947140) (lf 950352988990685192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 1098986069003108364) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573028832560971784) (lf 900827138058944536) (lf 1153022671622438962) (lf 10330573028832560971784)) (node (lf 1515577) (lf 6346436652957855711262) (lf 1515577) (lf 1515577)) (node (lf 8855446076609906966672) (lf 882780298318807048) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419314385) (lf 936838887815544852) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12953329809) (lf 954870335600754742) (lf 1153029269363392572) (lf 12953329809)) (node (lf 1564735) (lf 7527091329569755938856) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 7010564463514253410312) (lf 1810587) (lf 1810587)) (node (lf 2105585) (lf 828752502127525924) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 6936741473815424745508) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 864783497096069160) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 7527172404258653405242) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1062939679260966924) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892722831) (lf 89620399390744) (lf 9002947947960004640806) (lf 13892722831)) (node (lf 1089971177395601554) (lf 6862945483724127797272) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 100948774286038799349235726) (lf 127557510103144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 738678309348737038) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3959676955) (lf 878304192522305566) (lf 9002947954557074407474) (lf 3959676955)) (node (lf 12416639129) (lf 8264916051025648255006) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 87970057191432) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 1098971775351734292) (lf 7852564565) (lf 7852564565))) (node (node (lf 95119098552453) (lf 954870335869190202) (lf 8560172060188781084734) (lf 95119098552453)) (node (lf 12819325111) (lf 7527172394363048755240) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 7231970428395444469768) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 1098969579281874982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 3424597) (lf 1153019372147982372) (lf 92918464454791)) (node (lf 7315365933) (lf 837769595913191478) (lf 7315365933) (lf 7315365933)) (node (lf 114912455614601) (lf 7822320312737077985344) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 936842186350477324) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114359947894926) (lf 107214867136570) (lf 9002839863767970807850) (lf 114359947894926)) (node (lf 3825508373) (lf 7084369463003828371480) (lf 3825508373) (lf 3825508373)) (node (lf 44535523156041) (lf 140751649718314) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 1153022669206519822) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120958896832666) (lf 819747502097350696) (lf 9002857885863061717048) (lf 120958896832666)) (node (lf 105016045559987) (lf 7379562407478526738462) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777815) (lf 855771899257929736) (lf 1777815) (lf 1777815)) (node (lf 17248886969) (lf 1071957873766367252) (lf 17248886969) (lf 17248886969))) (node (node (lf 127005875314855) (lf 1080971125838446656) (lf 9003056057440805912656) (lf 127005875314855)) (node (lf 106115691389089) (lf 7084387488397454164012) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345441441) (lf 8707800026287440527368) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375385) (lf 140749435043890) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 1044936279357980728) (lf 90119)) (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 1153052360450097232) (lf 8486322021408760414342)) (node (lf 141300197728417) (lf 7527136367765052981292) (lf 141300197728417) (lf 141300197728417)) (node (lf 1153045214430625952) (lf 9003074032256896827400) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 84122371432581) (lf 3318163) (lf 8707691955289546227748) (lf 84122371432581)) (node (lf 59927477723149) (lf 1008906381753581622) (lf 59927477723149) (lf 59927477723149)) (node (lf 119310502109321) (lf 8265060184905422045248) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960348811304) (lf 828760191729549324) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 945853788618670227) (lf 109964250185800) (lf 8707709972986590625834) (lf 945853788618670227)) (node (lf 7852236821) (lf 8855256894083166552088) (lf 7852236821) (lf 7852236821)) (node (lf 62128917192783) (lf 1098994319501459506) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 9002857862773317533710) (lf 16040943823) (lf 16040943823))) (node (node (lf 34636696870927) (lf 864783491928686632) (lf 7674728341350577111096) (lf 34636696870927)) (node (lf 103916399583387) (lf 8855301933377975222302) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1098966279136378888) (lf 1777753) (lf 1777753)) (node (lf 140753864687800) (lf 936852081955274772) (lf 140753864687800) (lf 140753864687800)))) (node (node (node (lf 1597587) (lf 3195179) (lf 1098982773421408318) (lf 1597587)) (node (lf 7046766601) (lf 1080987068958376032) (lf 7046766601) (lf 7046766601)) (node (lf 46734412128261) (lf 8855446056262632734764) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 103358119706636) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3309929) (lf 9002893903664964468772) (lf 1138699)) (node (lf 12819161231) (lf 927851484065415240) (lf 12819161231) (lf 12819161231)) (node (lf 15772278987) (lf 8855392028460266979400) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 882808885621522444) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 774702701744513048) (lf 1153051258388316202) (lf 10671546503)) (node (lf 105015777091751) (lf 7822320290746845429784) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 140753864646772) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584161873) (lf 127554087092244) (lf 7584161873) (lf 7584161873))) (node (node (lf 855771350710796430) (lf 954857689941966892) (lf 7231979464182001549372) (lf 855771350710796430)) (node (lf 499771) (lf 6715389554328785485864) (lf 499771) (lf 499771)) (node (lf 1777817) (lf 6567806576947399835656) (lf 1777817) (lf 1777817)) (node (lf 1711434935858593852) (lf 1062977062656868372) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 107763146489989) (lf 3522875) (lf 140753327358060) (lf 107763146489989)) (node (lf 10994520700901422022666) (lf 837756401773658142) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1630279) (lf 8855355989767643299894) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 134151156957196) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3187075) (lf 6936804525309719674918) (lf 1171471)) (node (lf 167133284139048) (lf 6715326495137909162008) (lf 167133284139048) (lf 167133284139048)) (node (lf 130306155323589) (lf 116010422517772) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 1062977062656868364) (lf 7584194661) (lf 7584194661))) (node (node (lf 119309428072601) (lf 1008895936929988632) (lf 1153024870645727282) (lf 119309428072601)) (node (lf 35737953558553) (lf 7527028273677414498334) (lf 35737953558553) (lf 35737953558553)) (node (lf 942163) (lf 1098953083653816328) (lf 942163) (lf 942163)) (node (lf 1153054011731804368) (lf 140748494503956) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 303139) (lf 864793387331960867) (lf 1153035866433257532) (lf 303139)) (node (lf 1432179320012849182) (lf 7379535391378320605224) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1663131) (lf 8781451894593591590920) (lf 1663131) (lf 1663131)) (node (lf 17248952545) (lf 1062939682751217700) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 40133852209159) (lf 3457353) (lf 8707628904894762926116) (lf 40133852209159)) (node (lf 7315234859) (lf 1008898685172187176) (lf 7315234859) (lf 7315234859)) (node (lf 57729259970569) (lf 7822338323837052616762) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 801731996492808204) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 107212988088350) (lf 6789203553321033809962) (lf 113810124955783)) (node (lf 3825623061) (lf 8264898033328603856920) (lf 3825623061) (lf 3825623061)) (node (lf 114912858267791) (lf 950362886474530852) (lf 114912858267791) (lf 114912858267791)) (node (lf 1067481769849749676) (lf 7674584203072756809742) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269899) (lf 918823944785068062) (lf 8781713126461723738162) (lf 1269899)) (node (lf 864792845495894168) (lf 7600878300367170224158) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1098999269653364932) (lf 846751500763037704) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706416615636) (lf 882803388063301652) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8412490009117514285188) (lf 900825489529700416) (lf 1153051259730493502) (lf 8412490009117514285188)) (node (lf 1564855) (lf 7822347321140702724136) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 9002857859474782650376) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 1044928582776586282) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 140749837697080) (lf 1138821)) (node (lf 57727112241189) (lf 1080976073842098252) (lf 1153051262549065832) (lf 57727112241189)) (node (lf 1153027620231119008) (lf 8855301941074556616748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942181) (lf 1153055654153191432) (lf 942181) (lf 942181))) (node (node (lf 110511187370117) (lf 3473761) (lf 7010609514903689986084) (lf 110511187370117)) (node (lf 130304812884133) (lf 918836588229263418) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 8855365002464456196160) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257833) (lf 1044932977064558604) (lf 15638257833) (lf 15638257833))) (node (node (lf 5704458261) (lf 113262785069134) (lf 8560145027595900534826) (lf 5704458261)) (node (lf 1499191) (lf 7600896311467144855576) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 950373883201585212) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 9002947934765865107470) (lf 16040911055) (lf 16040911055))) (node (node (lf 86441664369572064459407374) (lf 837764092583575587) (lf 8707800052675719594040) (lf 86441664369572064459407374)) (node (lf 138001528610987) (lf 8265042151815214858270) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 6789140484234552836104) (lf 6510288969) (lf 6510288969)) (node (lf 1007731) (lf 140750105313300) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1098986071956291652) (lf 1409359877)) (node (lf 101716168335497) (lf 819738704729260056) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 7822257256844736544822) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 129749619998732) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3309933) (lf 9002947946860493013028) (lf 11476787339)) (node (lf 104465014505614) (lf 927853683088670796) (lf 104465014505614) (lf 104465014505614)) (node (lf 44535388921925) (lf 8265096220299510841420) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 1071960072789655564) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 819744752580083736) (lf 7010591508201761865778) (lf 1253401)) (node (lf 100617327796375) (lf 8265060162915189489688) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 738665108095467528) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 17181179924) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15100813471) (lf 1080971124496269356) (lf 9002866895261339729980) (lf 15100813471)) (node (lf 4362575917) (lf 7527046293573482151976) (lf 4362575917) (lf 4362575917)) (node (lf 1007691) (lf 7674611221371986198536) (lf 1007691) (lf 1007691)) (node (lf 17249034431) (lf 1099008059235991572) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 6936723459416915230756) (lf 2617368583)) (node (lf 12550774955) (lf 927828394321231902) (lf 12550774955) (lf 12550774955)) (node (lf 15503794375) (lf 8855446061760190873654) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 801730896981164044) (lf 16443580645) (lf 16443580645))) (node (node (lf 1216014781350232070) (lf 3416479) (lf 7231970444888118886438) (lf 1216014781350232070)) (node (lf 7717969971) (lf 7526983234382605828120) (lf 7717969971) (lf 7717969971)) (node (lf 1062963875027697860) (lf 17181597708) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315497005) (lf 140753326931980) (lf 7315497005) (lf 7315497005))) (node (node (lf 972878685320454294) (lf 756694358199435294) (lf 1153025970157371442) (lf 972878685320454294)) (node (lf 3825541145) (lf 6715389548831227346974) (lf 3825541145) (lf 3825541145)) (node (lf 1990867) (lf 6272532570977943535624) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 801734195516096532) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 900827140340645946) (lf 1153049060572987452) (lf 1351843)) (node (lf 12953575607) (lf 8264979106917989695528) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 7010591485112017682440) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 765703206855852070) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 6936777502612443775012) (lf 40134926082057)) (node (lf 33538124898317) (lf 864785696119324716) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135164195684672269221896) (lf 8265069188806141919290) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 1098969576328445964) (lf 15638257863) (lf 15638257863))) (node (node (lf 88520417992841) (lf 107213927612460) (lf 8707664936990316838954) (lf 88520417992841)) (node (lf 7852236851) (lf 7379472332187444281368) (lf 7852236851) (lf 7852236851)) (node (lf 131405532684431) (lf 950352991003951142) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856897103) (lf 8560036925811680657422) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12550660251) (lf 954870333990141982) (lf 1153055656971763762) (lf 12550660251)) (node (lf 33539064487979) (lf 7084387480700872769566) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 1062924286098046984) (lf 680007) (lf 680007)) (node (lf 17248985321) (lf 1098976173398310932) (lf 17248985321) (lf 17248985321))) (node (node (lf 10847144912192706764834) (lf 927847087293972544) (lf 8707908145663846449220) (lf 10847144912192706764834)) (node (lf 4362592317) (lf 6863008545114027376684) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 8560145008904202862600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 828760198708920370) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1062952876890751036) (lf 1138823)) (node (lf 57728185999399) (lf 1008922871206674467) (lf 1153052362329145452) (lf 57728185999399)) (node (lf 614467) (lf 7600977387255553949740) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1071934784021839884) (lf 1892581) (lf 1892581))) (node (node (lf 110512261177481) (lf 3195235) (lf 8707709969688055742500) (lf 110512261177481)) (node (lf 1062952877763674276) (lf 1080966174814896186) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 7600977402648716738632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 846777889042399244) (lf 15638241449) (lf 15638241449))) (node (node (lf 3691192343) (lf 123154966773827) (lf 1153029268155433002) (lf 3691192343)) (node (lf 65425170178103) (lf 7379562404179991855128) (lf 65425170178103) (lf 65425170178103)) (node (lf 114912858316945) (lf 1071972722408276028) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946257) (lf 91270202834964) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 105014166282391) (lf 864785690750451747) (lf 8781695115361749106744) (lf 105014166282391)) (node (lf 9224227824150620029082) (lf 8265060166213724373022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 8560027915313891016712) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 936856480001851412) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 1098992669026058320) (lf 2483134469)) (node (lf 128105521160357) (lf 918817896531591192) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 7600923349557583544374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 91270202834956) (lf 1876069) (lf 1876069))) (node (node (lf 909820593553129611) (lf 3342703) (lf 1153049058962374692) (lf 909820593553129611)) (node (lf 130854635749518) (lf 954876380364570702) (lf 130854635749518) (lf 130854635749518)) (node (lf 59928820162573) (lf 8855392031758801862734) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 1044939574134423564) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573011789929414664) (lf 878304192119652376) (lf 8707691962986127622194) (lf 10330573011789929414664)) (node (lf 828762948696850582) (lf 8265096191712208519192) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8855446076609906966728) (lf 828737101985054728) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419347177) (lf 846766893925957652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805780625) (lf 878307492667850806) (lf 8707746011679214305340) (lf 10805780625)) (node (lf 12685107373) (lf 8855211866882985787432) (lf 12685107373) (lf 12685107373)) (node (lf 1810643) (lf 1153014972222357512) (lf 1810643) (lf 1810643)) (node (lf 140754267521214) (lf 747687708834709540) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 1153012775078117412) (lf 13355786375)) (node (lf 12550758539) (lf 774711504548495400) (lf 12550758539) (lf 12550758539)) (node (lf 15503777927) (lf 7822284280641524072506) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 882795691481792524) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431687) (lf 3383707) (lf 1153024869840420902) (lf 113809185431687)) (node (lf 133602945163411) (lf 8855148807692109463576) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 116012436029460) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 738668406630416398) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269787) (lf 819744752982736926) (lf 8781532982476628590642) (lf 1269787)) (node (lf 12953526455) (lf 7527046288075924013086) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632900) (lf 8559928836122088685576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1126034063570387122) (lf 936842186350477332) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1351717) (lf 954865381221548067) (lf 9003083068043453907004) (lf 1351717)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 761941) (lf 9002839845076273135624) (lf 761941) (lf 761941)) (node (lf 3252619) (lf 936839992696242214) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152083657170950) (lf 3539279) (lf 8560090981101837107236) (lf 9740205152083657170950)) (node (lf 3020201997) (lf 954857688666898476) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 8855446063959214129210) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 846770192460890124) (lf 15503777959) (lf 15503777959))) (node (node (lf 87970662170760) (lf 102264245534755) (lf 7674674290458467172394) (lf 87970662170760)) (node (lf 4094107685) (lf 8264916047727113371672) (lf 4094107685) (lf 4094107685)) (node (lf 1071971074416623758) (lf 1044951123436044330) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194347) (lf 8707664921597154050062) (lf 16175194347) (lf 16175194347))) (node (node (lf 14832607393) (lf 1080971123556745246) (lf 8560136028093227171896) (lf 14832607393)) (node (lf 94905178124558541550665770) (lf 7822257243650597011486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038938879508502) (lf 747685508200841224) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443580601) (lf 882806686598234132) (lf 16443580601) (lf 16443580601))) (node (node (lf 11342766215) (lf 1008911880586788928) (lf 1153052359644790852) (lf 11342766215)) (node (lf 106115691421881) (lf 7822239236948668891180) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457315920) (lf 8781532959386884407304) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162383) (lf 1044932980823097394) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 936853186835775550) (lf 1204363)) (node (lf 7046766629) (lf 1080980471888609364) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 7822347323339725979692) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 91262015406092) (lf 1876131) (lf 1876131))) (node (node (lf 7379454313395251101828) (lf 3342691) (lf 8707718976887310499876) (lf 7379454313395251101828)) (node (lf 16040419495) (lf 954868683783176256) (lf 16040419495) (lf 16040419495)) (node (lf 5302231115) (lf 7822347338732888768584) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 1062950674377408524) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268893319) (lf 131954482741360) (lf 8707908131370195288106) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353743) (lf 1098994320709419076) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211025) (lf 103364830920724) (lf 7584211025) (lf 7584211025))) (node (node (lf 720663361889681550) (lf 918828887084204067) (lf 9003074058645175894072) (lf 720663361889681550)) (node (lf 1548349) (lf 8855364983772758523934) (lf 1548349) (lf 1548349)) (node (lf 1843417) (lf 6936723444023752441864) (lf 1843417) (lf 1843417)) (node (lf 7852630077) (lf 1062963868517138452) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 1099005863165591656) (lf 4630814725)) (node (lf 1044928033423917192) (lf 1080947483117223960) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7822338331541218279556) (lf 8265042165009354391606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 107762877497356) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 3506545) (lf 1153055656032239652) (lf 9887797121270128132100)) (node (lf 7583834153) (lf 1080980468466057300) (lf 7583834153) (lf 7583834153)) (node (lf 100344827939109294114947084) (lf 950373879711924232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 140750642249740) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520954929289) (lf 918841536568459288) (lf 7010609522600271380530) (lf 88520954929289)) (node (lf 4362543159) (lf 6715371534432717832222) (lf 4362543159) (lf 4362543159)) (node (lf 8855446076609906933904) (lf 936823494652559368) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014928) (lf 1044925280483049492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15100813457) (lf 1008906383028650038) (lf 8560226102284798001212) (lf 15100813457)) (node (lf 35738356244535) (lf 7822239234749645635624) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 7231925392399170682888) (lf 1728715) (lf 1728715)) (node (lf 2105569) (lf 846766900637040676) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 7010528450110397169700) (lf 11208417415)) (node (lf 1417261) (lf 900812294115098664) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 7600959380553625829434) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1071946878649925644) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 83572547936280) (lf 1153035864956862502) (lf 10671480971)) (node (lf 1089973376418857106) (lf 7084306412609045069848) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 100949364644900102929465358) (lf 129756533358700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152652) (lf 6125057700878335901710) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3959644179) (lf 864780749256523806) (lf 1153035865762168882) (lf 3959644179)) (node (lf 106115288604825) (lf 8855211861385427648542) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002018649834406084) (lf 738665108095533064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958565) (lf 140748897206292) (lf 958565) (lf 958565))) (node (node (lf 125905692598437) (lf 1008908582051905594) (lf 8707746012778725933118) (lf 125905692598437)) (node (lf 12819325087) (lf 7822320299542938452008) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 7674692286165279014920) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 140748629737510) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499207) (lf 3490133) (lf 6936804524210208047140) (lf 110510650499207)) (node (lf 7315234829) (lf 864791193677463606) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040712) (lf 1044928579017981964) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114359947894920) (lf 105564056191040) (lf 1153022671085568042) (lf 114359947894920)) (node (lf 7852204069) (lf 7379517368183718068248) (lf 7852204069) (lf 7852204069)) (node (lf 53331750412365) (lf 950360688390766642) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 7231970431693979353102) (lf 16175194343) (lf 16175194343))) (node (node (lf 120958896832666) (lf 837761900606865448) (lf 1153024871048380472) (lf 120958896832666)) (node (lf 105016045559979) (lf 7527136360068471586846) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728711) (lf 882793497022201864) (lf 1728711) (lf 1728711)) (node (lf 17248755897) (lf 1098979471933243412) (lf 17248755897) (lf 17248755897))) (node (node (lf 12282290311) (lf 918844286085726280) (lf 1153049061915164752) (lf 12282290311)) (node (lf 141300197744825) (lf 7822257251347178405932) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345375905) (lf 8781587002582412951560) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408153) (lf 846777895753318456) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548871) (lf 3473695) (lf 1062950677867495480) (lf 548871)) (node (lf 1384489) (lf 1080973874818842696) (lf 1153055658985029712) (lf 1384489)) (node (lf 141300197695649) (lf 7600923344060025405484) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214162190496) (lf 1153051256106614792) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 92918464454789) (lf 3375457) (lf 8781478931584518651940) (lf 92918464454789)) (node (lf 103915460059301) (lf 1080963975791640630) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595131529) (lf 8855355995265201438784) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960214593576) (lf 846774590507466764) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 46730922074131) (lf 112159850332227) (lf 8781496949281563050026) (lf 46730922074131)) (node (lf 7852040213) (lf 7084387477402337886232) (lf 7852040213) (lf 7852040213)) (node (lf 53331750395977) (lf 140751649783858) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958123) (lf 1153024868229808142) (lf 1958123) (lf 1958123))) (node (node (lf 10551960965571011592206) (lf 878307491728326696) (lf 9002893914660080746552) (lf 10551960965571011592206)) (node (lf 138001394393259) (lf 7527172388865490616350) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 140748226887688) (lf 6510288981) (lf 6510288981)) (node (lf 134155989614776) (lf 1044938474622779412) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 936856485370658884) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 711652313672171544) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 7084387493895012302902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 107756703088652) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3342697) (lf 8560226089090658467876) (lf 1006739467)) (node (lf 16040583335) (lf 954873081829687368) (lf 16040583335) (lf 16040583335)) (node (lf 13893197963) (lf 8855446071655795523656) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 936852081955274764) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282224791) (lf 774708756306296856) (lf 1153052357899960362) (lf 12282224791)) (node (lf 101717107859607) (lf 8265042148516679974936) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353741) (lf 639585914816921608) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 129753110380564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805829785) (lf 954870334929666092) (lf 7674701321951836094524) (lf 10805829785)) (node (lf 4094124077) (lf 6862963506918730334248) (lf 4094124077) (lf 4094124077)) (node (lf 761931) (lf 6789167505832317108232) (lf 761931) (lf 761931)) (node (lf 14020074998952721350716) (lf 1071984262045827092) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1105927) (lf 3277119) (lf 1099009161700474990) (lf 1105927)) (node (lf 10994736881380184383522) (lf 864777999537930270) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302198343) (lf 8265069186607118663734) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 17181179916) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 3219847) (lf 7010591501604692099110) (lf 43432789794827)) (node (lf 1369155863667114024) (lf 6862900447727854010392) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 130306960662733) (lf 116010825220108) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 1099005860212703244) (lf 7584194637) (lf 7584194637))) (node (node (lf 119309428007049) (lf 1008913529116033048) (lf 7674701316454277955634) (lf 119309428007049)) (node (lf 31339772715033) (lf 7822176178857304195102) (lf 31339772715033) (lf 31339772715033)) (node (lf 679955) (lf 140746615259144) (lf 679955) (lf 679955)) (node (lf 1153054011597586640) (lf 936839987327189012) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 319523) (lf 864793393975787578) (lf 8707908141265799938108) (lf 319523)) (node (lf 106115691405495) (lf 7527109343968265453608) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 9002812823478508863496) (lf 2056347) (lf 2056347)) (node (lf 17248952513) (lf 1071946882005975076) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40134925950983) (lf 3539273) (lf 9002776810074652622884) (lf 40134925950983)) (node (lf 33538124898341) (lf 1080956279210246184) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 8265060181606887161914) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 846767993437601804) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892706439) (lf 107213659177000) (lf 6936777505910978658346) (lf 13892706439)) (node (lf 7852204083) (lf 6715389545532692463640) (lf 7852204083) (lf 7852204083)) (node (lf 131405666967695) (lf 950373881590972452) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994217999302828) (lf 8781388847497343172622) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1532059) (lf 918841536971112478) (lf 9003074055346641010738) (lf 1532059)) (node (lf 1531963) (lf 7822239229252087496734) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 855758700151996424) (lf 729159) (lf 729159)) (node (lf 7986896951) (lf 936846584397053972) (lf 7986896951) (lf 7986896951))) (node (node (lf 1026913085091496068) (lf 900827140743299136) (lf 8707800059272789360708) (lf 1026913085091496068)) (node (lf 12819292319) (lf 8855364989270316662824) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 1153024867827154952) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 1062942981286101034) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 855787294031331388) (lf 1204357)) (node (lf 3825541159) (lf 954876383787122766) (lf 9003083092232709718120) (lf 3825541159)) (node (lf 1597507) (lf 7527172396562072010796) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 738668406630367244) (lf 876647) (lf 876647))) (node (node (lf 110512261111941) (lf 3490145) (lf 7231970443788607258660) (lf 110512261111941)) (node (lf 103365704237220) (lf 927843787484020794) (lf 103365704237220) (lf 103365704237220)) (node (lf 8560262142083443769540) (lf 8265096213702441074752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 1062947375842476044) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5704425477) (lf 116559172468820) (lf 8707718980185845383210) (lf 5704425477)) (node (lf 34638441930803) (lf 7822257240352062128152) (lf 34638441930803) (lf 34638441930803)) (node (lf 114912858317001) (lf 1062952873400885308) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958095) (lf 8781695092272004923406) (lf 1958095) (lf 1958095))) (node (node (lf 88521357615247) (lf 837764099630121004) (lf 9002947957855609290808) (lf 88521357615247)) (node (lf 102816351084699) (lf 8855337962174994251806) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 6936714436824497684488) (lf 6510288921) (lf 6510288921)) (node (lf 1007723) (lf 1044939574134423572) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 140750643003460) (lf 2483101701)) (node (lf 128105521160359) (lf 837753103238774808) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 8264979114614571089974) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 134148203380748) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3342701) (lf 1153035864822644772) (lf 13624270987)) (node (lf 130854635782310) (lf 954875280852942924) (lf 130854635782310) (lf 130854635782310)) (node (lf 42336231399437) (lf 8855392030659290234956) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 1098981670956531724) (lf 16846266603) (lf 16846266603))) (node (node (lf 13745439023113) (lf 878301993096364056) (lf 7231952437086679138354) (lf 13745439023113)) (node (lf 105015642742935) (lf 8855355973274968883224) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085524113) (lf 747672307484426248) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363561) (lf 765702099425329172) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88521357598865) (lf 837769597188259894) (lf 1153025970828460092) (lf 88521357598865)) (node (lf 499757) (lf 7600833269868454576168) (lf 499757) (lf 499757)) (node (lf 614427) (lf 8560054936911655288840) (lf 614427) (lf 614427)) (node (lf 17248936127) (lf 140753326931988) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 7231871364596804927524) (lf 9597689991)) (node (lf 11611234443) (lf 954849992085504030) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 7379562422871689527354) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 828752495148040204) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3441021) (lf 7674692302657953431590) (lf 87420906365067)) (node (lf 92487031319406406267060242) (lf 7600770210677578252312) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1062970472298815690) (lf 116009482878996) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 110016382146554406048989228) (lf 1099009158747635724) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 972878684850667656) (lf 878294296917508126) (lf 7674728338052042227762) (lf 972878684850667656)) (node (lf 35737953443865) (lf 6862963501421172195358) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728659) (lf 6936615357632695353352) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 828755793682972692) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 918836589504331834) (lf 8781713131959281877052) (lf 1368227)) (node (lf 12953575607) (lf 8855274917277769089064) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 7674674271766769500168) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 801732003874881574) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098481635332) (lf 3359055) (lf 7010564478907416199204) (lf 9740061028098481635332)) (node (lf 59927477723179) (lf 900814493138354220) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877768) (lf 8855364999165921312826) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 140748628738060) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059465) (lf 100066498052150) (lf 9002812842170206535722) (lf 114908697059465)) (node (lf 3422855189) (lf 7527046284777389129752) (lf 3422855189) (lf 3422855189)) (node (lf 1071971074416656582) (lf 950357389318963242) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1648379043718709350) (lf 8560054940210190172174) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 12550627475) (lf 1008895937332641822) (lf 7010609525898806263864) (lf 12550627475)) (node (lf 34638576115755) (lf 7379535385880762466334) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 1071931485487005704) (lf 679959) (lf 679959)) (node (lf 17248985305) (lf 140749434142740) (lf 17248985305) (lf 17248985305))) (node (node (lf 10847144904496058220550) (lf 927848738507571264) (lf 1153049061109858372) (lf 10847144904496058220550)) (node (lf 4362592313) (lf 7084369473998944649260) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 8781505937789120135176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 846774597218435122) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1071960076145508412) (lf 1204359)) (node (lf 57727112241161) (lf 1008922871206674499) (lf 1153055660864077932) (lf 57727112241161)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1098956382188716044) (lf 1925349) (lf 1925349))) (node (node (lf 110512261243017) (lf 3228003) (lf 9002857874867945439268) (lf 110512261243017)) (node (lf 129754989961380) (lf 900825488254632000) (lf 129754989961380) (lf 129754989961380)) (node (lf 8560262142083443769480) (lf 7822338331533634011208) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 855785088431357964) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3691241495) (lf 123158389719136) (lf 8707800044979138199594) (lf 3691241495)) (node (lf 34638307680295) (lf 7527136356769936703512) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 140750105501756) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211053) (lf 93469226123284) (lf 7584211053) (lf 7584211053))) (node (node (lf 105014166282383) (lf 864785697394393132) (lf 9003056044246666379320) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 8855355976573503766558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777877) (lf 8781388844198808289288) (lf 1777877) (lf 1777877)) (node (lf 2056379) (lf 1062957271447273492) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630618117) (lf 3195187) (lf 140751448309840) (lf 4630618117)) (node (lf 128104447385737) (lf 927825095786348568) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 7822284278442500816950) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 93469226123276) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217674763) (lf 3375473) (lf 9003074047650059616292) (lf 42334217674763)) (node (lf 4362444841) (lf 1008919575893114958) (lf 4362444841) (lf 4362444841)) (node (lf 59929625468997) (lf 8855446074954330406990) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 1044942872669356044) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560988180) (lf 864780748853870616) (lf 8781478939281100046386) (lf 10330573028832560988180)) (node (lf 855785096552431766) (lf 8855392002071987912728) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8265082710607389065360) (lf 846751500762972168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507057856721) (lf 855774093314916372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12953329817) (lf 927841589735833654) (lf 8781532987974186729532) (lf 12953329817)) (node (lf 12953559213) (lf 6863008542915004121128) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 6789203534629336137736) (lf 1810635) (lf 1810635)) (node (lf 17181819070) (lf 765702107344224292) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 6567806592340562624548) (lf 10134610055)) (node (lf 15772115115) (lf 819747500822282280) (lf 15772115115) (lf 15772115115)) (node (lf 8486430125394151096454) (lf 8265006138411358617658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 936838887815544844) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671497359) (lf 10939924547) (lf 1153029267886997542) (lf 10671497359)) (node (lf 837769598262853778) (lf 6346436649659320827928) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 61028331806735) (lf 129756532932628) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 1062927584632930318) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080595987) (lf 878301993499017246) (lf 8560226096787239862322) (lf 2080595987)) (node (lf 101717107875993) (lf 7600833264370896437278) (lf 101717107875993) (lf 101717107875993)) (node (lf 102762089264516544363790356) (lf 8781289765007005958152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 1044928579017981972) (lf 2007157) (lf 2007157))) (node (node (lf 3020234789) (lf 954865386523361338) (lf 1153052359107919932) (lf 3020234789)) (node (lf 12819325111) (lf 8265006128515753967656) (lf 12819325111) (lf 12819325111)) (node (lf 761933) (lf 1153022668803866632) (lf 761933) (lf 761933)) (node (lf 3260675) (lf 1044926383753330726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205152083657170948) (lf 3375445) (lf 8707664933691781955620) (lf 9740205152083657170948)) (node (lf 7315234853) (lf 1008900884195442732) (lf 7315234853) (lf 7315234853)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071984270166769830) (lf 855777391849848844) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 936836693155233928) (lf 102265521307706) (lf 8560118005998136262698) (lf 936836693155233928)) (node (lf 4094107669) (lf 8855211858086892765208) (lf 4094107669) (lf 4094107669)) (node (lf 1071970524325265550) (lf 1062965521945559082) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194347) (lf 6936804512115580141582) (lf 16175194347) (lf 16175194347))) (node (node (lf 12617777306) (lf 774711505823563816) (lf 8707709980683172020280) (lf 12617777306)) (node (lf 94905178124558541550665754) (lf 8264979101420431556638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777875) (lf 765699906710355976) (lf 1777875) (lf 1777875)) (node (lf 16443449529) (lf 936849882931986452) (lf 16443449529) (lf 16443449529))) (node (node (lf 15503532199) (lf 1008913531800387648) (lf 8707908152260916215888) (lf 15503532199)) (node (lf 106115691421857) (lf 8264961094718503436332) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709890896033) (lf 1153029265873731592) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244303) (lf 1062947379332612146) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1044939577892864062) (lf 1335435)) (node (lf 57727112224777) (lf 1080987063388209187) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 8265069181109560524844) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 93461307097100) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793297612932) (lf 3178857) (lf 9002866882067200196644) (lf 7379454317793297612932)) (node (lf 12819193999) (lf 1008911879311720512) (lf 12819193999) (lf 12819193999)) (node (lf 13893214411) (lf 8265069196502723313736) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 1098979471933243404) (lf 15638012073) (lf 15638012073))) (node (node (lf 12282175639) (lf 734173610880778264) (lf 9003056036550084984874) (lf 12282175639)) (node (lf 105015777091763) (lf 8855301930079440338968) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595473) (lf 1098994321514725456) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 104464342564884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 855771900802187414) (lf 918828892922937388) (lf 1153051259327840312) (lf 855771900802187414)) (node (lf 4362575931) (lf 8265096195010743402526) (lf 4362575931) (lf 4362575931)) (node (lf 15101272217) (lf 7674593206973476683784) (lf 15101272217) (lf 15101272217)) (node (lf 1711434936395595868) (lf 1071971067906097172) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 140753058922600) (lf 11074084997)) (node (lf 1044936279962468488) (lf 756691608480841758) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8412634141899923931268) (lf 8855337975369133785142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 114359947362316) (lf 7852630117) (lf 7852630117))) (node (node (lf 1207006484530044938) (lf 3252619) (lf 8707628905994274553894) (lf 1207006484530044938)) (node (lf 167130062749736) (lf 1080987065535823968) (lf 167130062749736) (lf 167130062749736)) (node (lf 114912724082885) (lf 14160134156) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1062963868517138444) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715631349911) (lf 927848735823216664) (lf 8560136024794692288562) (lf 101715631349911)) (node (lf 3825655849) (lf 6862945487022662680606) (lf 3825655849) (lf 3825655849)) (node (lf 8855446076609772716176) (lf 1044909887320064008) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1153054011731837160) (lf 1062939679260966932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15101075617) (lf 1008913531129298998) (lf 8707800054874742849596) (lf 15101075617)) (node (lf 35738356244511) (lf 8264961092519480180776) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 7674647250169005228040) (lf 2056403) (lf 2056403)) (node (lf 2105537) (lf 882795697656070180) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 7231889378995314442276) (lf 13356032135)) (node (lf 3020251173) (lf 918826692624613416) (lf 3020251173) (lf 3020251173)) (node (lf 57729259986953) (lf 7822320309438543102010) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 1098968476816801804) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955787) (lf 107212585435160) (lf 1153049059096592422) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 7527028270378879615000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644900102929432590) (lf 950352990869733412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152620) (lf 6272631653468280750094) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3959644171) (lf 878307491057238046) (lf 8707908135768241799218) (lf 3959644171)) (node (lf 12953526441) (lf 6863008537417445982238) (lf 12953526441) (lf 12953526441)) (node (lf 990910679573217476) (lf 765686706262409224) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 828760191729549332) (lf 958549) (lf 958549))) (node (node (lf 125905424130181) (lf 1008913531397734458) (lf 8707908142365311565886) (lf 125905424130181)) (node (lf 1564859) (lf 8855337967672552390696) (lf 1564859) (lf 1564859)) (node (lf 14832804045) (lf 8560136001704948105224) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 828755800662409258) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 7231952429390097743908) (lf 92919001325703)) (node (lf 33538124849165) (lf 900819990696493110) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 8855337980866691924032) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040680) (lf 1062942977795899404) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3422724115) (lf 105562780491840) (lf 7231970447087142141994) (lf 3422724115)) (node (lf 7852204053) (lf 7600878297068635340824) (lf 7852204053) (lf 7852204053)) (node (lf 62127843434573) (lf 950367285460631602) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 7674692289463813898254) (lf 16175194319) (lf 16175194319))) (node (node (lf 14765490330) (lf 878304193193394216) (lf 7674701319752812838968) (lf 14765490330)) (node (lf 103916399648939) (lf 7600923336363444011038) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 936836692550746120) (lf 1728663) (lf 1728663)) (node (lf 15638143161) (lf 140749836845076) (lf 15638143161) (lf 15638143161))) (node (node (lf 15503646887) (lf 918844288233209928) (lf 8781713142954398154832) (lf 15503646887)) (node (lf 141300197744801) (lf 8264979109117012951084) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214430691536) (lf 9002947931467330224136) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3424537) (lf 855785095008075832) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p39603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c42d87f10856043406080a91b5a0a1c6ee82f705d6373c6df875105b61dd43b8835b0e8e2cba003c3891b7e001c0efd2c91b9d001e1c48dbf03be001c14482351bf237ec3908637044e367c3328207254608d46fc8dfb0e4218dc1138d9f0cca081c18b8deb25761f3440b829f03de01346a94007912a08d46fc82271b3e19941c48dbf040e36b496092af059a20943e8881903de001c3a68dfb0c6e22723a6c1df071236fc1468ddd05d635aa0efc895046a37e41138d9f0cca0e246df8207039a1d34006800f0052010c0ef8d3d1be635ac208863b05d637749558dad25664ab493582cd104e12ac25c87d51bf6225c30986a30dc94aae6f9863b0cca267c359825b0dbe0df43888deb062e4a8e0f6926da57a205a4cfcdf31a7a37ec26684b9133d1d3644a82351bf2089c6cf8665071236fc0e681e90c6a195c32e865b1bf637cc6ff84110e9a22749368dac90371f5440d526d839a07a432e8df30cae37ec69e84cd097249b4373489da58e1a9c41586130fba227244ac895255636b244ac25d046a37e41138d9f0cca0e246df8207039a4b349678dfd25a207a430b86350cae197432d825b1bf637cc6ff827b0d4a10443a68ddd0c260df444a8deb0fa20c5c95152d1a59e097411a83891b7e077c69e8d6b04fa0bcc6fd8dff0d661b7c3b88744a59f09741138d9f071236fc10381cd05460a846a98deb009a0c5c0f5881710321f343e8889f0f9e4b3c0f48029008634f46f98d6b014e104407f8008a59f08d46fc82271b3e199410386350cae37ec390867ea59b09740e6800d03d24b2e69e865704fa37ea964c2e51ad513b620c805b09da19c422b4389871235aa939d2731b594b1e3538246a58b1b74961c6af0d62172295ac721256a37e2194c22b065237e46f5872107de0b02960d2b31b594ac640b88c51059080e31980270406009c933c129066d0e2610392671b5a49c412e8287051237746fd82f7060a373c6ff8227046a367c6fc86650c6e1c8495883891bd60fb416088310faa228c33f52b18ea207341ac82d8a4e3073493886170c32196c6ff83051bba0dfc16e801d04b549c60e681e9001a003c93882dd0c4e096a938c1cd24e2373c1bf8ddd060a37fc1ac92b8a53734f400681cd04f209f46ee8dfb06fe4a6a933d2672557098c69e5267a5560c3495892b91bfe0bfc6e782351bf2089c6cf82072582195c32e92671bf637cc25c8d3ca58319940e681e9001e00a402182db1a7a37cc313926b095612e43728dfaa573073432d875103d2003c16d52b1840e097495c8dcf044e08d46cf8df90cca4ac46fd86a70c6e1c8412392bf90464af63e692bb913e19fa958c28d1bba0c146ff87711c014aae10392ab25724ac46e752b984ba081c17b82ff1bba37fc1468d3d1bf602a4353824b10461f3444f88a9256e08ac6fc86370e421b3c25584b91be64a7c22c8684a56f0cec11f92b58eda3802955d2b31b9e0bfc9558dfea567081c958c227046a367c6fc866503da20643e88825255f34f4956c0a904c60912955c207039a196c3a881e9001e004c014804305b634f46f980a904c6091441188250f9a1f4440c865f03e6367a32fc1ed0cbe199c93486331bfa12e43568dfaa5532064953c8c710494a960e681e8a54720640f652a1a5261faa94fc4170086197421f529d882e010c32e8440a5371acc12d52998b2e158a94bc1c703d94a560e6865103c54a4e4628822906f231c41b44d38af60cda266c4d30b6e1332948d24302fd4a3e456928d910a1fc2945c595251317842b0528784964a1641187cd24d14a0e3f79281917e216a93fc75105b949f60e681e0a4f70734021865d03c949e64559277917e20424cfc99f05ca0bbc6e78d9303d2078c11a8227133a37e293ac6bd0166096a939c37f1bb949c617b82e505fe37746df8dff06fe49be32d875105ba003c0f4526d8cf2267c0f486571bf60a8c3908741183526766cf867904262eb4332899d133e003c01481df1a7a1b9c9358dad054637f438d8c1b0e821acc372526b815249a43e68817104607b4122830d05960d9c16b8dbea4d31fac06052678c6a195c6fd86a70e42091c932c6cf24c7208c46288a8a4c30b5c16c800f0c3207a2373c0f914e11b8e37186170dcd497e0e4804d03dd497646a8802a4b7364c6ee83011ad549660e9816302ce0b7292bc04b0cca07ba92ac1d324a7490c0bc525182ca1bee05985c88bf718cc37d86e08bf317ec2fc87b10b8613ba432c8bb10c936662cd852f0c0135c610982091b2935766ae8d7105de36626aec2f305e23572241c161033911d624184750b05493e3928723232549361cc924b8f361e643195249a45e069424cc16b004d124e24c85790925491e0e6865d03d1491635b86b50b91490e0b18165004d49064448687919a21e2342c6870c121a1291fc16b016948f64668888a477112c24f850f09e148e622584f48f6b1e5c3da45218a42176c2ff52378f2e1ee491ac2a3072d48ce3cb875305b948c640188d50ff5054e1ad85a502a105260a9857b02910e4e1c280b104b50e461c985c7072148be0908169034948b60b6819ea4570cf41de82cb063948a60d39222a44f0f0491052258bca161c2e685f0a44705840cf5147877a0b2c8a35221822e062290fc58f0bd948760e281d8a437486c01a802f1a75486e72a802b1b21) (ReplayFast.packedGroup 6 0x2e9c3c8815b0aa20e742f487bf0f1219343b287930f660eec1e78ba505960ddc42088cd100a4882971c39d167616945d492d925be2e9408f92e2a5cb15243b192450c654b8e0a692e1836a295296fc5d10eae4b6e1e092db25bb0cf41f952db8bd2212c42688d5119a200c46592270b621e8a96cc39d0bd2169419d835b174a0f041f9884b109a214446a88cd1122200c465888f244e48942d585b117624b5e2a485e10ac21d5c3d148099122202296ac3f325a7200c46a884aa5a3047c19952cf8f7a2eca966c11b24594b2e2cb878483b300f40ec52c98b2a17842af52c78bbe10b42af52c180e2205e40b88c50fc14afe33a8582a57b1e5c3d9526f839e19d493752bb8c4e18ac08182dca56f12ac3674d6b80be36fc0038d9305de35aa959c6530dc902c605885c880bf017c6e7cdcf2537001c6c982fb1ad549ce31386dea4b716943c34dfd8d52367a6d6c0570b0517e62bc85f89b3f02ac1244d538b421a7c3c34d3d8bc205f265ec8290fe322143f880b8913b074c3a882da90bb221442e48238faa2032408c1d30c320b6a123c44f004d07b620885530851017e0038d9303da08246cf82070642074c10e8df90cde081402e805f197a4a6a0f6c1ed1a7a0d9c4088dad113a001c6c9825f038a091c6b58dfd00720aa40ec8d53101a02ac46288230489204669e837f24b5091e0038d93038a097c3548811048d37fe0e9801705b5204641388bf102249ca69ec1ed06424aca0f6c0071b2607140f688c5101a34f4939889d800e364c323889d1bfd34f60038d9304ea34f244ec0071b2618f444e5273a4e6076292dc00724b549ce01a8d3c83db367c0f69272a55f029c05c41ed9046205c0038d93038a0c340f681eb0c1e199c002804d1bfa354c95b8249255d4ade0038d9304be4abe1518daca4e7208c0e980071b2635ac95d92af000e364c95b827304be49ca95bc367000e364c0e28247256d4aee0038d931046205c6cf81c50c1e07bc00292b306ce4ad495bcdad06fe496a95ac1c504be0912959c0071b2635ac0e992af85b21d441838dfea5571c4436e41ed800e364c0e2830d0642367c10481eca54716542c1529b8efe160a943c64d0d414a1623a86a0a4e31ca4350526f80be0812935c75105b1498641888a3917e228a6fdc6ad0dbd05be0b8816f004d37ce22c84ab253d37ae39586de8fdb231c3f647cb8f9600224cfc817118a20b415f47cf8f9e00224cec6570dbd22be33088ab8e3619fa44bd2b10589200620886450aa610aa264c4c9098617223efc1390fbe2002412c5c3099d079e0e6865103cd1f6e32b87d1839a079a3e6c05b0b05110e20b84428e9b017c2c146e78cd61a8232fc6a7059b072437341e98fda231c41741e38cb607860e681e283bf1fac05c4007839a0784003836703be07a412e865f03ce003c3a68dff059a49fc144828d1b7e36b41b68ddc8e9b077c0e6865f03ce35ac69e802903d2097444a8df303c20c146ee8287051a36b46fd87db015212e494282488cbf34f40f4825d03be195c32f8dad0ca237e46fd87210fb618d444a8df303c21b9e05484b9115d07a60ef81cd03c6195c6fd87d10dcd077e0f0800706ce077c0f48dcf259236fc3e68389839a49ba0f4c1df03c2001c1b381cd0712196c0f4800f24fe35ac6df82eb1bba1d346d6836f1bd60fd41dc474d839a078400383670cb607a4007927f1b7e35ac69e8043001a096c3598dfb04fa267a1c4cdff104a36fc1c4874c904b0bcc6b5438983be078400383670652077c0f0800706ce0d441dc4329839a49820efc20703c2001c0e6825d112e36b40ef8dbf0652373c11382351b3e37e433283891bba0a3469e8dfb01521a9c31b8721257e09221c4c36706d637ac18f82d90ea20e246ff4329865237ec146882486530ca43e6cdff05fe35aa194c8971b5a09740ef8dbf1a7a02a4353820703c2001c1b381cd0ea20b6412488230f9a20b419492b683bf225c6d6825d03c2001c165836d1bba0a3469e8dfb01521a9c45581de915f1b3c45487cd10460922455cdad040e089c11a8d9f1bf219940f692a90491225e0f08007050e0e946ee47dd8fba22ba3eac8c5102d07860e381c91b3e36b40f082271b9e1f5414388259bba0bdc6b547d583c2072c6df81c91b5a49c46b541e1839236b40e681e10cbe195c14481e283c3072c6df81c91b5a073412e929b03c1197e16686e70faa37fa003c1cd000e197c12e92cb03c51f4613e8d3c8cbf001c44a8df3039a225c32b81e303ce0a34144800f002600a46ee8d3d1b5a35ac054830505ee0bac6ff8dcf1b7e1d4416d830d06424abc6cf8823104a1f343e888190cbe084c44ec7751bf1225e00388951be607346fd82cd1bfe1f6c37387d51b5a225c0f380291a7a02a425c9286912f001c1668dff0dce1f546d687db1bf618fc44a8df30ca237e43908d3d015212e4932824a912b0734021865d03cd216e31f8411006e12e43af842a8dcf37ec0e6927b03c607846f986511bf234f426687210972306c373899d05521d023edc2cd1bfe37ec35286a71bfa36b43ea927b1be634f426682a309721b9a3eac2870e9b37741c4c3051ad50b366fd81cd0cb6078c0f3800f0052010c69e8df3099a35ac1c482cd0d4e36b41438ddd05d636fc126927e87134ad46fd42cd9bf6190425c8411039a1b3c45588ad0faa)) (q (ReplayFast.packedGroup 6 0x178c28a849f09954d0e99f8bb50f220f945d2902311aa200c9a1933d822e4bfa811c5d10bca221c46485f30e461e92810cbb50f721e5c3ca8ba7267a408c38b871b2042407c80ec64b0dbd116e1d5845a99b70fc47ff445ba66e1ef45d985e50ba21eec5da8a550f5e1c3c5d785050be6223c44888bd11122334465888711aa21bc385870719b61ba443c845b07de40749a28787203e16843908bab0f4a111c2d684d8a68b2ed433c87270d821b1c9a28bac88b72ed422d90030d821b1c3908bad200a4d162f1852517561a84223864f09b24b3624d84d088b7400c5da90070f4a1c9c37186df0caa16b4292900109b2116c5d54cdba66e1ef45d985e50ba21ebc9668ad70b1e17c4447889110a20cec52a8cdb174e0e8c1f9933d877e0ef459d8ba519bb049c99c4cdba66e1ef45d985e50ba21ebc9668ad70b1e17c444488cd1196221c46a886f0efa1dec3d586e90f762ed452a887902ce0eac383870f175e141499e8cdb0bc2178c5d88bad0ebe1b1c3d44cdb99ba1b1c3908bad19b640c429285c91756126c22384d899bb3374821875f26914cf636086e30dbe19543d485e30ebe2ec496cc5490ab94b361ad8ba507564cf49668b3b07824b64807533d87560fac5d383b9077a403a99bc879267a1e1419d93450f661ec49a5933717662ed42e885e507760f7c3878ba7175e0e8c28283f3261e17ca9a6c891111d4cde99e8a55037a4cda9a5d32b268b295499e85b9268e2ecc3cb8ba7074616fc43c878506760fac9a28ba5077a0fcc4288891111e48949a4c56117614d1e0de8602a68b21e43c0897712f20ee48ec83e50ebe2ec49a0c5490f661edc2dc87950f2619ac2ae864f0c6548c69188136a67b169456b8a550af6165c5d8859d1766489444388d510064cf49a0934387d22cea9a0c11325fe4cfe1ef8ba6a67b1ecc3cb8ba726722cec99dc11325fd4ce60d49222a66f21e43c08a550c06181c29785290b7217642998bab175a1b8c3d88bb1176a1b1c20f866b0d42193c8f9533587d24cce38087b68147049422785828143028400580a2a6631e5c1dc46f58d221bd2938c66b0c9649c2970c56b0be149ae164835b07ca4b4243cc87915ae4b84935532f85964512996c7610ec64ca6383870b0c6521e643c8bb324d606f452a532782ce05fa43cc5d10b1e17942f88889119a232c9968757264e2ea49948bb526422e9c1ef87b30ee21db443c834b07561ea43909174a65b4c9c5d487570f764ca4995c7010f614ca63c587970f460e8c5d35327a5f649aa992c70f175d44f618683c322794c362ce930ca4d749ac1dd8879264a2ea43df840aa64b49ac43c83ab203621e43b8932387de3ff2990c79107461e8a89ec2d9074a0b2c89e526ba6422ea41e58879174e25dc1d2900f079e2e94165926b1fdd4c8643c83ab2036403c3b687bb0f5e404c5da871b202d4c7e2d2814ca5ef0eac97b531d91aa221a98dc3a50f454c6603c92e7810a490a0b5c5a525cd033e0b580cf03394bb62c5854125d94c5e912931587e64c3e44792f191222142971c5a10d321e223e4c59d0f9148861ec812724591f260df87c890f325dc4bc8879176248849718bb302e606fc0dc92f107714c0e2d587a2a5e317643b085970f2e1ef43d887b325ca0f6c33583650f114b8e9718ad70b1e48840b98879176217842e885e50ec20e743ab897712f217c4444888f119a224446588510f461e2c3c88ba707662ea41a583f307764c0a971d221034e06dc97152df8b1e17c2910c8791762165c2f0922116764bc45d4930f174a4b7c9858bb2a627235442583f2a5bf0e7496f530f90f22ec497883b902ce17843b0897712f21e5c1ed9303a6061ee2978d221167621e45d885e1073a25dc4bc83b3174e4b3c5d283550ec2165c3df83cf0f121ecc3db866b0b8e4b92967c15b0f2217a408b82cb07860ddc42088cd100a0622910c879176217843b0897702c24bc4090812705b648845d492cf0ec225dc4bc87bf0f6e4c0e38592e4a44305841f59221077206843cb87b905460e6a978d223259f48841ea8ba8a4430fac1f083b890f3175497885410eae4c0c4668879261e15640868ad70b4a4b3c9108bb30bba180a910d303119a150443c875724424bc49878559021a2b5c97183b926230f8496652cf8b4a4bc49108771029a046c97192cea61f16142c38bb3261b1774985c7bd0c054c0e9789221111248945d985dd0772059c0bc52f18a821d5c9818b3b034e06b456b8bb30b164bc2984c44b092d4c1e91e87a2a60b23344655303a442060c9818ad703724b8c5d95303a4422ea43ab81130b1615042ea834b021a4bb2980c58b0a824bc62e692f0a5ff17a41df815b0311488691092fb83762952910c3b3174e1e442ea8541073a1d5c91085850b4a4bec56b52218baa0ecc5d38541073a1d5c3e48bb30b0e4bf459d922115ae4bc608692f0a5fb1f245d992fd15ae0d8497452fd8b0e1e442ea854125f7043497d430b85960c2a3e4c5dd0f92180a97dc55925f321f444888d10f454bde3d1923d24494bd61658376836316941b081b090f7230c43d52f38a82161c978c55925df490491252ed8ab204dc3fec879119a1ff2975c3df0f650f2e3cb87bf07961eca0d8c1b125d3046c0a6523da47a232a37ac6890c661e5437a87b0a4430d842d29220a5cf047c0a652218766) (q (ReplayFast.packedGroup 6 0xd3408693b31123224409b538382264f6a2b0cc0d1816116c9c18c09069a4f642c785e50ba217c4444888b119a230c43587ff0ba217842a485a10b1e04e4031856125924b1c3b693c4a707116c9de8b51181630349c181a9275e2fbc1a390030a4a30149eec6e30d8e401a9decc0b0226116c9ee834d27794f76912888b11861ffc2c793dd08b608849d953dd88b6044c5f7834727b7043409b53d9822604545a893af17dd4f5e2268582a7ab178c0bc53d38d8e3eba9dccc0b0ba20cec575858f0bca116c2f8888b11861ffc1b293b3181217849dc8c0300da04e40898b5102c229b49e8c1a902f14ee66058aeb0b1e17442f285f11116230c3ff8889119a21ac9dc93d114da17842a4833b0b1e158496392c90ee2301420e843527a6018c23b81390222160a9e9c7610a621a642f0899713364f3424b8c07089e113424e84fd24864b9425d86c10e794f466058a6d181a17842a4858f0ba217942f88889119a21ac2b092c725924f443b88c050dc6120428586c724054f462f085490ba2158496392c90eea4f16602841d279a142c9e253cf830e16bc26d53c3a79a301c24b84950a4a10749e18c04a79b112c28d8496a79714149bc93c981b6301a9c1c50527064de29e3cc05278b301c9e1c6c72783127425d53bf822a487e2c785e502722eb490f53bd8b1e4edc91253bb893e133a9dcc59718122bac19d93b306c94ede3ef8892a76b1a643c053b38b1e4894086888b11861ffc09b811316a24ebc53653b181ae05b41ee81a903414ebe1f38cdca75b0c1c6b153ab8a4a12429d4c5e102f14e9e17f830720f94e9623e8582912304545f7486d91a2224443653a390fa23429d0c6510d414e7e3dd939d8f2e4baa9cdc5e50be14e662f4811303114e5e280937ca72b11ec05053939186218a9c8c59102714e3e3ff88c3109e0fca9c6c11b035e024c0a5538b8e064dfa9c4c4fb18314e1e9378582a70b0d6c3c452cd8e4e136436092cca7070364603538187ce1eca430c86f10c14dfe07492388aaf15042ab537d888e11ba9bdc7890cdb19b42c153798a1614342828c05180648ec60347d9801222143ec4bb38bd22eca9bbc113026d4dd62c0814a90fb224443e486f91aa21ba09dc2bd14f104ce09d856b02654dce3c088690de94dc641e884aa67f152499f536f8a924b1a45dc42f099922e645d88b8a6db15ec3c24b3b8bd22cea9b5c3bf02264da61f992d325fd4d9e982884ca6cb05b40d253638b020cca9b0c49f0b914d7e08992eca6bb047c2cc814ca6b70e8c1f9535987b64af29abc08500f2009a9aac79125f14a2e2a4928a9083233442053518a82107c2aa483d91aa20f298cd319029121fe223857591aa21fc2ba48038782200c99e53138a5a2b5e2cd85fe9007200c1d1931290a72154429488f911e0e8c56b4873917621ca9a0c5330c094cde0d6922ca5f7043409a52f185fe04d2970c5e302f917b62c6850d0bd94b7e1a583f2a5ab19bc35052898b9a1d7c979522d824e0f8c91152298a3e13d2293c5db0a4e17fa89ec41f204d2ed6425885111aa2244401888f25c206225d9d2df0226224c0c4880b90aa202a5d8c5db0a5218025d7c30320f52eb64458bab91861ffa5d4c59d174f17748104ba58a92165c9444b3ba5aa062256bd2f107e5232e46688cb0f4925de425885111aa2244401888f031216ac2f8487982360f74914455d87ba48b222dc87908b62ea43df83cb174e15745d689770f0a15e42bd85a50b2e16742d08ad717622ecc5d585cd175e4bec2f28ba5227a2cec0ad811303124c7490f4baf89f214342808bb5175e127c97ec6ff09dd44f61dd840c974b0f544bcc19f0b8e1eca4bbc45b17520f2c5d387bf10f225dc19d836106aa2b5c5d282cb12f21e042bd85970b3a2ec45d9810d227a2cec1ea87b30b8e1e4c0cf82d908020e9497e513d822a4cda4bcc45b17520f2c1aa8ba50f7e44f44bc52fd8ebe450a4bcc8790aba2eb422d8ba906c22b5c3bf92fd06aa2e9408a833b07962e9c3e4897917662cec99bc3c326a14bf6086933692f3116c5d483cb174e1efc43c897712f20f549a08bb1074a1d7c97e535387aa488a89ecba712ee10041fd81ab0f662cec3c9913ca63b4c7440153518b1e17940ad92310311157622d8ba90f922ecc2e787bf10f225dc4bc83d30aba1ecc3db8bab0e1616849a586930f014d2e3ca87930c6521a62a687930ea9157622d8ba90f7e21e41e987b30f6e16e42df86e90e021c3c5da8baf0d8e14242f3849d088e136443788d510d212ec20e841f1762165c2ae52998a924a629a4c3e506654cde52a8bb0a64b1e5c1f087b894ab15242ef856088b7116c99b87bd176617443dd8bb514aa21e49a481a9036a222c59d8ad71186163c08987ff264a142c2868bad175616849a5532588b629540da8ad7266e1ef45d993250b2e2ec49a7c75f26014c9622d8a55036a2b5c99b87bd1766163c0d48b3b022621e42e893491116230c3ff888711aa200c97f8ba70f2e1eec5da888f11220f7c3dc86e9117a2224466886b10de17949a58bad264a1b1c24e84bb097a1c9c26e84d90c7600dc9578449088e1fbc4518682a697178c1a58137021a2ec4810c5490ac1116e99b87bd17661eec52a845b20414cfe216855ca0434cfc81053498bca48942f88bb10b0a4d0e2a49288a67f4d0c1d1933ea68b) (ReplayFast.packedGroup 6 0x1094601929f086e303434d851f0482301c223849d09b212ec81086e90d821dc439f44378b9e4f2c4458bab11124c14435858f0d8e12ec2d6879f0f4a0c1417c8136884b165c2b085310d3e11cc9e18c0c8847165c2f080d501e62bac0de8c0b0b1e149428a8c03180e111c167888b2726157c2cb85e115d6163c2b089971336107421c843708d64a9433c823d048207dc0fa924302fe40841dc877124964baa210caeb0b1e30242e693cb110e2224445868717560194602842108464efc601442390de49742a08aeb022617a42b082071332265422c85310a36168434f8495181a301c222849d118215d426c8049018e4b342ab8559026e108c212874b0c2510866048aeb083a4e9a034c64f0875019657585cd2796223445c888b17562224343888710de49742a0858f022617a44cc89950bc6149428a852b1806301c606806500d2111c4608575018e4bcc2ab8559026e107421084650e962314309c6ed0dd6184c3b58881062a1f640ab939881ab2bac0de8c0b0b1e06a45a881130ac2035497b85e10b2e231c60285cf2796487c4458bab026a0bec810855f000e1d8c0208095087d231e57581bd1816165c97d85e10b1e158446380ed012a495c2af53c78946009a97dc58f2726222c1675257883a300c92b846d099e111c24f8c06918f06f460581a9118e2d4297bcaeb037a302c2c781a916a2044c60488d58b9a4f2c4458bab25f517ee3e987ee88bb204c94680c281ab2bac0de8c0b03522d442b0806301aa1a6c22e8c090bc2165c4638c050b9e4f2c443888910de21ac46a855f1806165c2f085610d362bac089899713364a7c97b8241180e408432c87610ee21d1c2fd874491ab165c46a48c78b2e17842af80f915d6163c089842d1806231c972c887059d231e97b93c888bb2bac2c7845c81ab018c57581bd1816163c0d48b51181a4b942f08597118e0b3c444886b260a03542af8c050b9e303420e929f0d8e1b8c25d90a90b5a1e7c18187a481ab06f46058aeb0b1e30341678887118e300c0d48b510226035497b9345180d03560de8c0b181a231c6018aeb03522d4408989971336221c97b8c070bc2127c26784370872152436f86af01f2132406a9242a5ef21bc92e844725ed231e2cb856115d61a7c249842d180a173c9e5888910d6231a972caeb0b1e302422ec5cd2796221c444925d10de1a1c9728c0308ba30149dfc41f274f04342ab445d95d64b94601806302264bcc2ab841d08ba4d1460392f79182031407c52f3821a2baa972c06315d6044c2b082071332265422c85a10d3e4f3424b8493180e111420e88c10aae031c06492cd805a041c03887cf0fc54ab6225848e868f0d1c9df525798061074020865508da10fc2228447098613c460352378082157a6cfc1291ae301542c14bb5886e4b624bbc5d90bfd235624b8493279a111420e842d180e301424e84fd0976136436086e90e8123360918026918f124c9e6841d085a4f1a462c5e72599230e3b092e49183179c9e745fb8d5a17ea45fc5d125ed22d62f28976916717945da46f58f761bd2458c5cd25e5197e138865e914f0f5c91b489b860a4e9a09dc2b70275076632481d89133071c6cf4855842235c22fac21724ad07260e492ac83d7071c0f542cf8bca17d20e5c1cb059d07be0e381ee84930724124424583920912125c1c90495109e208842688531044214442b882210aa26dc5e709b515662a085588aab15042aa45f38bca17ca0c6c5e90319061e2f48186831717a40c544e18bce138226fc5e709bd13662f384d889bb179c26e484590aa21123e9c8bf0fa51f9645f87e48f9f231c3e74859918e2162407c8c7101d20e646188388faf23343eb486b919a21aa2d9c8d50b6520fe46a883e9093212445a48859092229a42fc84910bd1fe644287f88fcf22143f3476b91661daa423c8b3108d1f2e46287ca9107231445847f5918a1fd23b5c8c10ed5184e44c86129103226c30945b3910216ca3ebc8830b6500263eb80088fa71f4c00453e18cca07c60e381f08bdb17942f653df822e06262f48188a797163c2f7c5e50bdd4f1600e82dca77b1d44080832305b54cfe2ca85df267d4ee60b081a70236067a913c5e9244d4e162d29384a71b168c9c6538b8a324e2a9a9c1ab26a505ae1ad816aa59315249644801807620026fec1c91bf949fe1ac8d52a467074c93f4d9383a648ca21dc4170875110620b84408eab15343aa439383a20e4a082c54f020907960e681e4840b073c10245658a9215922afc5490abd158e2a485628953106c254443d882e10f221fc417087d115e20c845684b7074412d4007800e364a6dfc05f1b7d0b760e982dc85bf074c16f42db83a60b6a16bc1d305ad0b660e982d882a7047c0a9527583a249d2290c59b0a4103de04981b501ee034c9ea85c5248610c426553b3a79630322b0d3b30ac14d062ee81bd26814ece3ff8a6c90c7010426547ff8b3a17743de93468ac34ee4575856114d917c609383e303491586605858f0bca116c2b08c0300da218c606834d0f764ecc3ff88c3111617442f853b3a01a04e40d4811316a1218e036858f0bca143433d85f51116230c43187ff08de15c41a681388ac316842b08699258f1eec3c445618b42302c22d8561276630241a68549181a4b1c60286e30d8e467a9d9c58f08b6489444588c30ffe)))) (q (q (ReplayFast.packedGroup 6 0x1edca31946b8f121e543c9866b0c9a18caa34d34b0f61519e0f9823a8d2f023c013468f8d1e1a5c31954658d5a18caa31c7bf0f0951862f1817ea8bf17543af922511124c1498d83cb15d14c6e3c8931aa8bb220442e8426a8b71a5c217848ea8af0034a2b54598f2e0e52a2bc5e3252151569418426a8a71a7c3c4545184ae0e5aa27c5e30b9151361e7944ba6961ecaa24c1bb03562902a23d44715e6163c61054478b16161c57a5445837629da9fed3fd2449510e42f8814a88306ec53a543f8d361e0aa1ec7090e0a18caa1dc655087d50e63b88148a86f115c2c154038d8e107c8f953c391921e7a032d3c300ca1774a0154358f2216caa07d40f030d50ce32c843a908b0ddc42288d2a8631ef43c2542fa69a4e6aa16c7970f7150ae22584eea85304740a553ff8d8e4ffc25d542791a24d342f9406580ca17849e19402a84b01fc08e8a6ca84706d40498148a84312742d954178a56133a605c659088130262d2869b06c61e22602c5cd0b0e141c20f80d49807110432a84ce93370694071c0dd01c6009a032c0651806302c60485cd0b0e266c6028507083e17bc4448687282d507e1ed87b8a4531c0c914541d86c6506e0488148a833024407a54178ebe1552a0ac2d30ea9504e34a8632a767127c27b4a6d8b4a0d8c0a740f78cba110a032c06501ee4ecc0498a6ca82321cc446540f8ae2136aa06c4fd11894ece9e193b30a6229b29d9c0650b46052c2c093b29337266c9e1c065036a29b29d9c699092d30361e1815b27bd266e2f1940281ef302460580f714d9265e225853a81ef4ecc6068065012606d42d185cd0b0e265c4cd85ef111221ac07b814b0292301437185810d8e4f0c3ba877b0ebe485a07bc5250bc603daa05c0530475502644f940791061bbaa02c70b0ced21964328806a7474e8c3cf540382f206040b383b8a803049c1f1819e88df4e4c23752f7821a4bdc9f853ff8b5a1e7a9fec8890d0e4fc62ea810d27e14fee09383e706654fe62b88138a7ef170c26853f586ce0ee29f9c041013510ce2ca876308664b629f8c75f0ab14fb634f8695087d4f76027809aa7b30fa495e4b5182ce1e5c5a853c9821a4bb29dfc67909291ff602084cc82671ff409953a7894218ca9bcc3e324cd4bce1f287b292ef164c4bb44eba48a13ac254406580ca29b2929c115068204e290fc5a10b02123c3c38659088544f625184ca9aff111c26d4d53808210f25fdc3e90349181e32986de886f12842e4406580ca13e45fd8d53086e16743e286069aa710dc0328bfb1aa630146068509180617746cc48cd825223326a9c43717f6301e2ce8bb097f706f421b4aeba4ba221c9cd4561a482155221bc56100ca302c4cb899b086e2bac03d8087012a300c2838c0517df178c9294aeb80ca13e407e4891812a2baa21bcc0b0ba2019427c8561086e301c5f78c0d0d3622446018507180a127c5fd80ed0dfe13ca5fdcc0b0ba210dc603806509f2036c07c4befa6f214340768c0315d7168434f93cc912302542d093cc886f2bac2c7806509f2158428084fd1806301404a8421086e107460488910aae1a1c444939a9123158404a806509f210dc4484b518f62138c2e440d58aae1a1c44485ee80cb35fc0328533181a14a460280d50dc61b1c79380d500ca35fc29985290ac22bac4cb899b16a244f4098921f00f6021c2ee925296a31674575810d181217749e49346825f04840134065981604bc032461381ae03d2032c0d50ac2265c4cd806500f6021c04a9243180605e49ea85e1180a302421e841f1e41019606a806518124f740b38bfb07720e9478e40658c2603546ad8aeb0b1e35fc2b085cd0bde222434385590aae1d5c6a98c03083e30149ea816100ca2d42309caeb0b1e15849df83590c2630245f787fb022a49749d393dc825f302c06a8561132e266c9798c090b2e04bc03d8087012a4fc2097c12f05ca165c2f090210ec22bac09880d527ba49646bc521f980a303437186c71b0504be57585d1025e4f6490f412f95d6163c9798c090ba217bc443925d01aa158409793dd02ce4e9c5fd83b917de0e941ac8ffca7bb178406a8178a74f05540b3816117f62d441e18188a27b30149ee8c0c9aff4fb42b080d515d64e9c0988d7f012a021c03d913d1812265c4cd859727e31784921855f20424f549f7c659087d44f689e93ed81aa3c8a89ec551274e03542b08aeb132e266c0988d7f00f6021c04a924318064f5489e53eb893e13ba9f4c0c5088e137a9d3c0d527d24e9a89ecc05087a44f29f4c59d0bba18029f3c49d09b54f9631e921ca7c717bc9208558a74f4e9c60553cf824204129e4c77120414efe575858f0b9a04342f78bad0c254e9e575856101aa400c1ac8bef022a163c2e885ef11162eac09b810d181217842cb90210ee240da97dc7d911014bde3fe8134a5d71ba4972c1f30569499e0f98336a4af07e4933499980562662923c1f3047d2666957928d132b20cc15f48d58086491a463d25d25c9231624e84d891234bcc604474b8f0e107433c846a8c271584575833b06b2224221bc42d084110960f98330884713042e444218d3e124a06acaeb035206f45a88c0b0226163c06a80f30846302421088d4884703540798aeb037a302c0d48b51022617842cb84230abe2bac60285cf27962224435888710de165c2f08561083a) (q (ReplayFast.packedGroup 6 0x14c04c55c783a2096c3148026ab8b1f9441355c382b64e62ae0c651046e56fe01f81e4ab5f08c4ad755bd80e256ee3f38812aadf098cab755b98972303aadbc673040956d6246809cab67188c1008026ab63014c02782b08cbf190432f55af8cde56b60298204ab571a9c12455a98d4a1b3aad3c459095614d2ad2c4590a69568ea5880b8ab434a34957556d8d4e55b2acfc04b2b1956761889296901f203c41782c2ab3702ac1245599809607c2acbc6a90491565638d86610d01564e026958cab2301340f75565800a5592ac7c81b03dd563633381eeab171c44aa955898da618caac3c04d2b0b19940f754458b0e511298ed31d0315560e3409581910a2082abfca6109fa297a953d2a7057d167e2cf8602aafb16943c4457385ee0bec84b431ba11208748cb4319863615cc18c557b8b42169404f5579806e109c94180baaaef00bc90e55758cae0a2437252798c8655cc93c86ceaadf02a4ab75573806a4872ab8c481253d55be354956d85864a9e9538248aad30134ab4556b858607a405e55698cca559e1619565a56207baab1c6090c1e1b3aab0c85f0fd1557e05482489ebf557c7af830120d5557e17582e91e6506ce1e881b2aabb111c28084da836706cca66555b8f620a9c3d95555aab63ddc84082ef226132aeaaa8c9b0a0232aaaadd55b1ece0bec839555b85c60b9479d5559aab20bec1729076aab342141779134aaaf142caab4c9989fe140c64c55578a0a143464a555589fa141c65055538d5a1b72aa8c0ef0a7d553e7968fcb05f64032aa6cfa3215e0bec8c8554b890e193c0208440aa9316843c355478b0211f40a555458c96194c3c055438b1a14042f755418b1a0b3aa9fc599010a052a98ad315273554f634a8786aa7701043278487087d46368c6872123154106359865705121b8281dd0410e4240eaa9cc2892a4554de10e8213044a362282dd05b213209d4758505b84e609e4730427f84fe424c13a8ea884ff09e41398e5884db09b413f8e7504d6394213fc27120b509b6755909504d24412133c26704da09fc83242679cfe099c72d4039807200f401a8e26940b2814a9b8a070a1627faa9bc50d0a0e2832502ca25140a140c50853e38b0e4f8a886d10d06de0da4881510da3520db488654898b0e5222a9ac5110bfd54ce84882751d4d416e141905aaa63098c742552f9cbe09f485b552d85e23ecaa95ce6104fa42e2a94c2e31f9501fe045807f004d44e689c952720f20bfc798552785fa0bec7b65139a2723d7c183906aaa4b098c12f8e4ca0af39c413a9056aa47195c0f05521a9624872a8fc5d90b26180aa8ec5a70bdd146634e8518aa37173c2f740e58b9e142c2f740df81ca037c01355198e8e139c39f55178086157aa8ac6ff0a3e1d12a51d4a31111544e0b3817caa230b643a987b2aa1f07dc33b550d8896139c24b550b8a7a4dbc29d5509a45e54240d292490b8a114c27855098b0204942789507894e009aa82c4f509e616042e281a4a6df16549b755038d6212a20c0c5e10301540606980f4a9ff192c11e449983ea0ab20d1d4d9034606840928498a9fb112497d54fb81a2034c01354f98bc253de0b08178a9eb05940b1808700f6009a0bbc1770b760602a79c7910f4553c629280fca9df163c9cd54ed8766102aa75c61905b153a60b093d4a9cf036407d54e5910a2052a71c16d034153862bd85810929208e31e921d104607baa6fcb130a1614145858b0d268a28baa5cd4df29720bbc1758fbca9bf3c647f783011f714b3e1d292cea9bb510c21354db8a6203f29e7c169279d53660909222a9af05840bd54d58d0201c4a69c7e711495346273853aa99f13f426ec49d09b94bb608692ec825f049409754cd81ae0682302c5db0c09532e2dc94c987aa1eca43fc5e710fd531e380873e8c0b14a430254c58d8e1e443d25479821a51e2a61c163298312a42e454bf82c60b5aa5ec3d30f6d52ee0b1817aa9733c741748f12a5db175497652f9a5f21562a5bc25b054652d63ca87b8a967481c8ae82f1215d52c693b87eea95f162c2ea875f27e221ec467931a90771b343d2430b90760c2aa56c531092552aea55825f04ea09cc73a54aba956392c13c905aa957098c1308e50a953097c13a8e80a94f196c952535f8b9a4d7aa43d487026d48c60899231273112262e9855888f3122423c8582a94b17342ac54a390d612f2a50c2cb1509525e28784ca975f525ca508baf2289528617682f12131525e85e949723b1527e1748fcaa93b045409b4557883e155a3d3c87b119e1e9aa3cc5d528f1526e0558244a9331474302549785d245b29a3c5dd268d52561268396907721f441d430b874a0c2aa49c3071b15524616092a7a54e20ba28cc44b0a32125aa47c3c1022e523645a83f2a8b3149407c52c982ce516221ac4352591522e3ee86cea4c71b3c9318248a9134c74a2254879756222c91244dfa822137aa42c5a10d32123aa3cc1150ebe51e2975c0c525d5520e9828804a9030d543c2547fa60a1e8aa3ec0ad004d51ee24f80e909ed1b0e36192fa933b1acc4ce547986824bb2a3bc10d28eb0d0409b545f883617223dac7010f694b8e3e392e2a88b17342f753fd80ca06fc9fe944500c94ff603293fd28be2bcaa20c75f26354ff6032944727fa5102a39c3d30e1e1edaa38c66b269551be1aa946d8f66) (ReplayFast.packedGroup 6 0xf6ca1656e58caa10eab0bc5a3036a10d4b0b96e1abda105cb7056e3876a05dab70d2432ad120ee2eb83ad10755b7e2eb9320adbb0b9c1bb56db90361fba28bc59b0a2e17fa9b3d32126ce0fcab6cc7970df60e5c35ec6bd09515b5e1d587a0ada75b4c51756d580c608f2b69c7c10f6b0f7c3da42478832091ab68d3050f415b3e32a864b091d52663f687e2a04f0f943dc45f987ca4cca034d02700d240c228ec7c10dfe1474a4c85f90bfd5b3620e84baa5f3043497c56cb87ca1edab64c25f21311f6601687d8ad8f0af45df56c58bea012c96056b98b725ae2b61c5d7075a1b34b60c3f3167621342d888caad7f17140bf47d98fb2207a462c51b247115b624e886f0b6615b446256bda17a3ecc177916cad7703f427380f4ad73171c0bf56b7a2f60c048444f5f9ebe41f489582ef1ee12116422931aad6b53840a556b3a57e0812b4dc6152d35452e177914aad63107c63056af823e0cdaa6dc09329b503de02180f6a8d7058c16f409b8136020c1204ba78b262e9c9f7946aa32f46743909196ad5b1acc12d56ab839a0744147420383a60b4410156a9876e1b8ab53c2eb227507f60fe8338ad4b059c3cb8396ad47089c15756a18caa1ac436e569f876e1b8c821569d8d661b72b4dc61f0db95a663c892f8ad2f1e7490656958af60ccab49c04f01315a468038f270262360ab47c1f5047d5a360f9968b86620cdc09182dcad131c3c29d519ba3261c6c8cd5559aab23de479f82e31ed55a1e6068b02a7871e44a1a93c2ad0b07cc1565683a4664d0ab40c6530caa1592b3fc6190c4e1b72a1ac5e9286959f692e818cacf7195c952567981b648e2b3bc0db01f5094e1298396aceb1b341d787a0ace7196c3e856718bc2593e945964eacdf442c139906888a7114c27b514daa224532b36c5e10b914a8e22592a2acd7093415740e781ce009ab34c1bb2ccd026e04d8240accf0edc0bb5665a47a4c6aa05c44d0ced1b4636886328137502c04d566387a64cca3e1c3cf0f864ccab30c4fd1919265e24a89970925597e9338beaacbb014c04e45618a0e107c2b085eeacb70e4419082aeacb313cc27b844b0a7d595e32994b5aaa652d436e43fda3a60ff48d556558f2e1beca1696538b924914b2946fb8f2e1bec1cb56538e1e12a2b28c08f0089593e94f8564ac9b141c555564b8eae59262cc9342a48f0d449235647a6ee59165d694eeac8715ec1ba564182ce0ed40be563fa6ce1e828d3d00f0bfa469ab1ec2bd145158ee15e82bb08b54dc69b8831cac730e7c9b5520187424daa7ced2011f3a154c8f35637ac664052b1ac6c70f4158ce8e985fd237d58c61ef8797228152560f988cd049e0ab28a0c167076a5252887d141221e45241b691aaa2834504882836921d945061b7836b228158be12d8617254958b620c854b0b05530e00e854f298558aeaf6859927de4d0ab0ec0d303fa5872b14d189233e12e4750562784fa098c889562582320412b11c5b90b8e05e2253c165094e02d2b10ce2d04ee386ab0fc1d3039e0cd29bac57926e958762278060ac37142c27f8ab680ef15042e987d680eb01d40008076a86b056ca1a553fabda4d0ca9f93eea4cf0f9408f835724cd255e4aa8957004d58661df83c114f5585e08e80810295155e2e98556a4f30a0c93c5569836a4ea2927c2132ad14636927918ca5db1d7c97654c58bae5312a5bc0ad296d4bde2c592f6815f16dc05748bf8ebe22faad9c1cf2b6555d6131955e9957555c6554c998a0a32629f1c5cd27c5551e35995748ae70bfc2b955358af2551aa93c2e32a4d505e2f19416a863176ca9a513d8bc644f29f8c59d286107662c593f0838b07140ec40d58b0e173406a4d998bba3662a35c59328d5167e0dc859eaa0f13d427984532a0d05ee0b081a702f54a8e2a492a2ac2b140422384d8ac2749742f4879125fe056c2b785b289d71724057c0af09d536660de8d98a5d3069c97456118a9610642d28582ac1f0e8ca624cdb87da336ab06d1a707de45cab05d1771d2a12e48b854cd83520584a6641b382c206cab04c0db0a69581e27b8534ac0b163c2c58a18ac07105caf681bb0c5a188c30d87650b4a508ca0d96030d421e1ab01c5a50f8e1e12b00c0910d4157fe314861b2bf61b7cafec4170836178c29584caa5f31d7c97c49adabfa1b1c36689acabfb283436489a0abf7178c8fc55f98bc61342af6c5e12bd957de1b087bf2af957d629295e8a8c70d842d29462a3f3105c20d84d0a3ef47dc38b91f8abe714942654da1a2723df41718f4290ab54dc42a905304363682af8c4170832168c24a55ef8a9610643bb858285030754136828104cd0e2e1c585c8abdb16642af55eb8b9e13f424e94a3288957a620b84190126168c24855e78a3e4bf2af2ce9d04ca39ca97ec41b08324bf2a42c41708325212af1c15b031157862cb95df8bc2157aaeec5970abd576e2d2854b0832576608f8582a9130d8498f4189a9120622aebc127066d575678c82f11e25574e3dd87b0a747554c36e86af0f6115662ea93a30ab151ae2ec855e86eb07cc1eb833686e70dd42d88372a8271a34a0947a98b3a1ef4a1887b728d61eca3d0c7a10b521ea22cfc5dd0b3d57462d485b117651bde37e86f70c65573e262929eab9b2224a2255cb8882132a1ccc1d303a20e62ab3c04d2acd17d60e385f4ab93))) (q (ReplayFast.packedGroup 6 0x17442f587a30f425c4c2d686c1288e2bcc57897832c2a107457697858a4a1332ba1c3ab166e161c91288bf0ebe221c44485ad10de1a1c98297830f4210743609345099a2ccc29296151651286eb1883ab0ba217ac50d811707820cf4bd883f3291e2cec3af884d288e16c459b93052f5d286e5808b0515ce48943af9784916b2c6c58f92250ebe222498296e92e89080e9cf8399116a1e5c2f181670a92172425084a30ba2517cb74936f2f5a57743ab87630ec210e4bd88a1b07b64d64a0f877104065d0c19857b187564b6aa3fcb3b07e64bc62d88afda8fe213250dcb0515ce2bf4b89858d247a5d6a45ac7970bc6059c2a485c9093e4e7cbe181bb0732174458c8b1f0a0a17cc44493050bc65ba4bd697cd00c90e662e885e302ce1e5ca2f81130b1e53bc444888b0d0e2eac0ec8399273e4bc41a59781027222d403183bb2dd250b450d82bb2c762fd44d2835903e61c1cbd84a1ba85a286c6258c230e0e0adc5f4835903e65ec611f833105a6504a978c5e30ba253bc444868703b25f0c0dd8399273e222c5d59305110e21bc92e858f0226324499383b52f6201942d885ad2ba25c4c0c383bb25e20314a1680630dd25edca2c8c7aaf6f5854bdb8c8891031c04ae94399af8606ec2e894ef11162eac4449305110e21bc92e858f02261e5c0b385e30a92172424d849f07325f141ce83b526de5eb4aee8757097e1e8c3d085b12ba2061c1dd80c5285a1ba4bf0834b110204e2bf0c0650d923234b0a8c7e87335f0c0dd85d129de222498285e302ce1e5ca2f87bb07324af41dd95d0afbf1a6c3c457dd8ea25f6e32d8764916b163c08988b4af5f0ebcbd757d9883a4a62728c27d1ca15f5e3af9712afab07dc11f57d3975a04d2be8c37b066d5f3e3298764af9b1d5cb8957cb8f321e6cbe4d4130f0d5f1e3cf82f90f495f160b39460a5e34bc409c57c38bc6059c0c185eb03860ecc0bf57c18a9e153416d57bf8e1e5e3abdec8c32f5922ee29288baaf035e04bb846f98ca208ac96a43998f764d643cb95d30df2165cbdd875711861e8c1ce8398af771eec3c287812f731a6c1b257b3a69a5bfabb8c58f068a523a3fdc7fb1756497444597b29bf35dc46fc8c7eaee31434bb857b78a2a03e2bdad34d10125ecea7785ab27315ec60b396e902fe01941ce97af8d921e92bd6c59714a9591e2c796469103018c07c434780da0d1a3adc7590eb62202bd5c5d10be55ea6089818aaf4f163cb7f57a3812e5e8a987d30f059d5e962c08336af47168ca70814eaf430cec1994b318a0a2cc2bcfc50515695e7625180b4a8bf152ca2f579b8ba21e92bcad795152d5e6626884cd093e14f2bcbd1d104ca4422bcac50d15410dd61ab8374af27196426857918a0a314abc7c0db0a2a5e3624f84f2add3059cb74578b8f225e262e896ff2f0f48f43d25785a47a5c4abc1c5cd0aa95c2624f970909ed4be63c886c925f1505e36c9416916b22d41f99781873a05fabbfc1ff055d503e437925d0b6216b4a07577da38a1e7490140e781c2039abbdc5e30b8a1342bbcc681084e5dde42c88a0aa3b218c0bf54b7893e143ca154873a96e0aba403c80724ba21cc443951d09b55dd61e787b6ad7f5afc265535f821a4d7a914c44b24515dce2e694eeaecb0b440824df98a1a5d92105cdf9214e082c86c57718a0a31e2bb7c5c502f159862859660aedb31541e18c36aed70eec3dc54f1812a53c2bb4c1f304715d9e286850b18ed5d962808c8caec71954221576182ce0e62bafc8950ac95d767e582091fb907e60fc8060aeb714341675759910e55021d4c3a907e54ac616192b103d55d5e2af93ef20415d562239541110e21bca06542fa85e2142ba9c1170782062aba8c1d3039e0ce2ba7c0f501fa031427c84daae9b0844acf574b856e2faa0fec12903f95d2699f8b0aa01f336c807561d80fa04a4b0e439183a607441c84c6b985a5bdc6355747864a1ecab42c0c52d0948a606d9228ae8b5c4c0325743853a0e6aba0c44709f611b29b1d363091d5cfe15782b32e7b0164102573b8caa194c96c5739899e5cde32a86dea59b0124966573587862ecab99c61f0dbd572eae5850d0a0231baae5cc5d0a0a318a65ad5cb0a1a140465a55cb994a141464e53198bc64f540a493190b8a021430e95caae63059cb985319a6324f521c9c6b307255cc61d992e090c7178c2e288632485505e2e29416ae5f2254268572d8d8209f4af2572b8af65c32b89c3af2e254be61d387a49b5b175497c456f8ade063202dc05b1b592ece2e88bb2ae53126c26756478ba2591ab93c5a30a4a125a9ffc5d727fd5c9629580fc9807300c26557238a561332b90d28f0d9d5c7e30d8026ae3b1e5cb7e571b89365852b8cc49f0a2a133ab8bd6d1111104ee09d963b14cd5c5636686c717f15c4621c9710ae271b243d05711a46e545c022451d8a3a1bfc2dc87b0ae1f4ca4813570d83e60f9419b570b885a57b2a14d5690b3257b40b281630872009c9ab9428a5f7031c97d57098afa1722b83c81b2b195c160b393d4ae07024ca78567dacfa2322b80c3df25915bfe2e8939aadfb1c0481356fb9466140c51b56f982264bb2b7bc70f204d5bd642983f2ade7175c3d285ad09755bc61268290a7cf13f49f356ef85765bb6b188a74adb35b642e456eb8bc205fa28cc0970a315ba61da817eadcf) (q (ReplayFast.packedGroup 6 0x2af2c29c15b073e0d6c08f85d111660fcc1a4970d14c55ec6527985115760eacbd858518f7a167abd8c3c1022e0cf41f98b3b291e212c42885ab0ad2163492e883d269a17cc553818b063a0314bd882f31e5a1eec55e979f0a1648ec5575833949e0f0408b833d15224da61cf9368aeaf0fa49dc43d987b24ee2a2ec3e330654c3e1a5858f261e0fca991d2372ead17662ec9237174d403e208945c99b7403c66d9322b09f613c78e901905fe3ff2c27d84f1e360be4795584f85ee0c14805584d9472612e531806d154d566e353959a8dc30974370584985de0bcc7e45829b0523f2abf7c61f0d41450ebf787d09edb19bc17442ed8db21332174d26f040a01742c1426f85125702136c2ed04da09bc18182e91ed90bb61769143212e0bcc836514385d60c1483c42ed9e623cd41768f4284df09b47b082f11f1509b6183830105de450a04cc015001a0262133c26d04ce0a141378e4ab08f1c5cad447158e2a56a2c22d693009e4ee407555bb806256ec0385843904220acc20c1ef000a0922c1fc1270f7260f62e381a4aa0b0fa438780e92a0960ee1a2935aa93b0d14a4e56998baa5a62c1cc0ef306f05a40ce58358352120ac19c12701d260c60b081a48267043409981d8a5e316ac978553f8b32585c0da94292a7d60be1f193b8b05b0c7c16b582bb0560bec177913ab0573dfc1718f6eb0533cb41778ffa932f265c29f54a1a9422a4ac13d82730523d14175907ab0530c041748f6eb04f42647c682ef228960960db8148b047379c23291bab043113424a581f8b42167429f581d894a13dac0dc71b0e424852c0cc5050a162e42addd5bb03895fde2eb94a3893a13f436394a30be53f0ebfb8fc2aac318ec23280752ac2109ab8fc1cd2e3e1f42c0bc71d0e3647f2c0ac75105b106360ad811707860632a14c1b52851604e0249811805601c2c07c63b0bea109c42c8818aff3050c04c4e51aff23942b6cc7972db148d60b68797246a4c92acec20f2b39578e08b95e2af43221c449883f10a60ddc1f982c92f414d761a592ec86a706dc1a9935ca8df0f3c3df859728dd60362ce85dd0bfd602e2d28784b01357743b25807850e0dfcbf682dd003a58bac02c03f03cd600e10e9572b003014c114809e807300e4c008e1b00763952c00c033006e3ce2bffd0830426412a7e1cfbb04463f0abfecf3305e64222bfdc16103415fe613b827304ea3aaa728d7f904f63942bfcce5b04f24252bfbc21d04324012bfad2bf286d4ab637b873e8a1f143c95648b7916e22f4437934d0be60b3c2d3856709b150862f385cf2841468e7d991a305f642f2bf9c5490a9a1d92bf8c7970f615fbe007800b05b6188410257ed801e00341bf828704b6189c16e57eb805618dc25c97e988ca109abf3c2892cf53dc67b88f7d06063ccabf2c3612af94d6e1de935aa617167498557e38f763022bf0c9b32c3f047cb0f57cd8eae4c6a9f1c75f27c55f1e3df9472ac3f0d6cb0f57c5811a14f2be1c5d119124c7698e9444af7b4d2cb8757b78d261a2c9a55783a70a1e1432689b6aea3174497c4bb58ec6165c5da48c7918e570aba2c34b2c7102be2e280aea94b161ca5257318b0e5e0ab50c1bb2e61130e26196a08aaf16242ab5269806e49a2b07c5d72c1d5cdeb9b84caacc71efcb31566589421afaa0fd2250b9a4c76444930528812ad62e896652dfd26de3a8876491d717442c7888b17562224982879f0f4a5f1c182937691d3222434381d884071e5c4db941f0e1e2ad43cb89b7283e080c0da83db023e0d6c19b86730dd25d4498e85d10bc6059ca2f829d072e0e741da97bd2f3e221c44493c710de1a1c98285872e8a29cc47488eb0a0a22fc944875f281e16b43c7878d0212043cbc187a1018e032426c94fd8c8253f2bcfc5f3244a5e7aba2c6c90ebe1e829e3c2bb14e92ad64db820307b64e7c1ad92d105a2047c19b97510f2e507c98e870f075619cc37485a50bc6059ca2f81b515725ef40a78abd00a6161c91288bf0ebe221c44485ad10de1a1c98296152f061e84555841d0d8202349e384d0936f4c7410181b5273e5d0c3cb83df0f725d1437485d10bc6059c3cb945f2c621c2cbdb85f3244a14144db8ab4af6f221c92e886f2f6e489c15d85af0b6229ccb0a8a6f2e1622fc53a57b7857629a2ba2c5d115722a1cb188a79075a5d141e092dd9126214c96e5745a44a550c55e970b15554c7610181b5036e4e7c3cb81670bc62a8498e811f07b6507c1ad83372f6e4d842a48a9d244a1d7c444930516625d12bdbc673154223f42e885e302ce517c54d829d0a0a0e5c2f983b511125ef403293052fae2a7298ec203036e4e7c0da8aa10ba2178c0b38a7d022e5edc54d870f0f2e50b41dd931caf6f17442d287970a0a17cc444888d260a22e4b1883df00ca1ee436486e90e4e19e415c8a5b06c65f343c3531da6c215f4b8493eb018a13e498e57438e1e0e6298ed31d0be526deb24875711865ec44db5739a44a221c92e92270b6222faa23c73b0e6a1332598c167076a518250dc68b089a123a403c887100e21bc46048b5867a523a382c5970b050e661ef942c8407178c3cb83992f8606ec9cf8203116a286ca0f96310dd25d0c3828b3111124c14a234b31a44a2cc4bd547058bc614549a2849f0e0a5ce2a23c3ab288e1d7c15d8af2a88f2224343888710de) (ReplayFast.packedGroup 6 0x1d942f081672585623601584b32fd15606ac08682b1171f542fa58878cb609742cb92a50bc2545a815d03908ca40aac42c4b315453ede12e987d1c6e621c0148043007e3edc1318f171fc635dcc428fe90aa659c448758858cae078c37186e5040e1c4431387650d361544c428fe49f6f38dcc43803f008600a4c3e865704ba38f46958fb71c8a078c37186e5040e1c4431387650d361544c428e409f6f38dcc4380431c7a38642a9890f0eae59c271bcfb71c6e097c7194fb784ea098c7db588984c238dac43c25d2cf661f2c42c63b08ca10a4bbbd7770d09620e31386e48ab7529c3b298090ab6545ac3fc8a3104d61f6c3f987cb1030e0c3a982dcb0ff09f41318fe6b0fb390c1328e36b0f306d40bb51a7a34e46ba924c0e3249160e63c888beb06b1e441d194ed8b1636b21bac11f06e910f6b15843ca8a716841ac9452a887192421494430389539e0218564a46304bc2c14c4d8b32053a625c7bb30ae1e02241c11b034e035c2414c458d0e5cc261dc7810f0a504c1b24c318f7a4f625e0c11b035e033cc1c935695070f4c1b085a515052dae06b9834960b06a4a734a87821a48c24e0ca8713821ffc62649c1938230ec5e08b050b1e5bfc44493050d0e53b461883ab03b2312c2f0987903522dac1018c452dd2165cb8a93430eae1e82c3ccbc1160a163cb7f88890d0e076462594ed1862059c9d44bf98d6e12a25e0cbf9178260960da941c97f3270461d94ed186258c415b8bf8a9db270461d879129da2dacc128c4d117e312c2cb9879138230ec19d834b25d22c12c3cc9c118760e8cc128c4d0f2222fc62585970ba253b45b59879263661ee3ab9342b0f3270461d88d111a64d3442996ff07e6163c1dd93b916096096a768b6b2d4306b42ee94f6a9db270461d9745160a53b4c288c4ca9db270461d9745160a1e442e888bf189659243ab8c3fa6362324468925d269a4bfc2b596fe93831efc4e049c3875e40524e0d82516d630fc58287c9189a163c54381bb2dfe221c444925d0d0e076462585e113820eecae895c311d630c4b50964130f1270661f8b050f9231342c796ff11121a1c0ec8c4b0bc22a1c0dd89c129da30c24e0c58f2dfe222434381d918964c142e889c113864c6c3ab87b70e16165c96c87810f66193c9a55879ae2a3112c3bc15b176561ce3278780b0e3185433587650f0160960d98a86987f2a1cc38987306c260942f08c4b0ebe312c2c38c450b9e1584a118c3eb0eb046498f58738f923132c12c1b702f227044e1816302ca4d5c1b09824b0e327044e185e306c261c40b1816526ae6092c38c1b702f161bea1496172c5561b62d08496b0d7074c0e78330afd318ecbf458418cce1aa4c2048998faa4a4c92f860f1131082ec359051042e082ac35c1d5043e082ac34c1a7090549b693681ee9e1f3c3c78584651aad486e018921ab0cf192c36e473db0ae1cf2c32c3e901d21ee42e185c709ee16040d2578386b61694bc140b1a4ea1acc058825ab0c714ec99f853cb0c30b8c8b3585f8d4e02a4060985da5420922c2cc1d303a20e6ac29c54d05b911ae25d871308d55ec61e197b0b0971ebc15857e596f20b2c5b5413b8276019452d82b915415ece1df83c1176d5cce94180c0addf1194abc56b7823a35c2b4bc3e92445594e1028141257d546e25c9578a8db1854b99544d88f6015422b53c7839e074415853378f56594a997c66d08ea4b4e2cb84409ee30e94997489bad2e484a129cf7111365ada0b7c081011a009c0b78252957b5f943269462957701e40498141286d2abe2d2836328a52a9e0a2813f0b052a7632182832ae529d61aa8332949f1b343638c2294735ecc468490f955e2a741e5890e922348f4a8d490fa89a29d45278aaf153a0d54488890f079a28e40f983370af62a0a51ccaaf153a0f341aa8911121e28e4548c5a115071efca364a399472612c0508aa7157a2abc54e87c9157614346b587bf28e614f253acaaf2cc62a72527ca9114ea293c9678a8294eb2a445418161155e2a740d582cb1222243c9a983d50af6048416b87bf0f661edca65879302fa0edc53a966326522af4aa286c922d12abe99b8abd25a62aec2e896ef15224f1c3c883a307ca2abcbcf8a4f024e0af453197a186b25c32bcfc88724ba056c1df92ff02225e82557c5f30bda5e7c2858aa70e1e52dc55756efadde4cde3809858a5a74cdc527985d02b6617c541985325a6489ac2fd85f14c661849338a38b0c361741d19337149e2444487936b067660cac2fd85d07464cdc527944d14720d3c9b5585d9522616e3de939c886f10dc31958558b3a180e2ee81ad0c054cde99b87bd27b26152c2cc7bb0f6e0f943dd97f130ab615454858578dea1e4cae9585587462a0c9e398510bba28e4985834526d606b45275853950660ee19e935aa78f2a0c55d942f278e28e2a17c5d10b1e50bcc1d583387ca1ea2a26d44d278e2a72a26c911121e57dc3df94630c9a60cc541944d0c421d92c19c1b1149e0f2c548946306c22444487983315760f4c3d458338ba20f0c0ad87572f6121163c88844af631e4416583a510895bb660687910746497481153c7b0a22aecbab8a4f278e2a0cc1997b104062abc1e08117067a5b0cb7653c786b6614c1dd83bf25a22a441688d932c625bf49e38abcb0a7614455d985315224d643dd96efadde))))) (q (q (q (ReplayFast.packedGroup 6 0xedc4a341b380ee248c29981b29313368489c82e705e25ff20d9c09f0f7e06ec20b8013004a188c30d801b2cc60f4c0d993a3081610341db835506be26b4952812b316e0814abd95ef0b2e16843bf8a050a6a21547ce8988813f1efc0dd83d32bfe0edc20540778a66027c48689f71202283c4f3850100ee57ec36082df8f221744aa08889260a0e943d240778a66027c4fb89eb0b9e243424e8a0f13ce140449189390bce105c3c882df12be056c9e58889260a01dc4f997cd25310b7e50793af13de027c4da8367004a18b416f89eb121a14cc4fb89e70a0218a430d89fb0dba14d436382cb22b1283e491809f127214cc4fb858f121a283c4fd85050ba217bc444930512da27ac1d294c492db105c20d85e32be5251e1e9840885031efca5e42678502099a379c6f320ba098c7294923a8c6248c04f89009287025c34f95f0927b1efc3db49238a66027c4869603124524ee3e3840c925f0bec7f6492393ee105c49189eb2bea279c28095ed263a27ca491c9f7082e57b44f984fd263914ce04f87c90ffe240204fc92f0b3a44b44a1896d121a251cc5b859d013e24f450888de813f18a430d84ab093a175c04f894b0dba583c36388c90f7a348ca1a409f91be0efc0ad952702220e8c009801b0f8a284cbef85331276248c04f84fb167608847004947b0a224be497896d128e44b44a1815b077e576c4df8117073e0cf459d512d925e25b489696a1023661a406b8916a25b5a844a34943925e25c44b69851124124be4868943225a24ba6d6c349262d2106459884107e615acb7f8887111220fc6d6512dac22044420c854b0b4a57641d18013004a008400d884112ae0ef496e85d12a8617cc4b184f92bd22392420c5d107461e441df815b16764bfc40288411b5b4c141bb82e7264124be4a1896d121a24840ad8791074617446d68887225a4974913892e9b5b550c6d685f2a25b0f94bcf494392da24342e883a30f222864c778943225a222498287a50d824c0c4f7894aa607105c20d960f2bf224f2896d543288a36b649d84f90a0a52144a54bb189fa508444397aa9433046cb084a138a5a5212293c59d0f8a149a508c1bd1761283e2989484940720d416149a386b24de24b6d745134625b44b8859d0f7a4d1c472496d8f22105c2c785d12dfe222498293210eae4a644dc896c93472434c1a89a293df1eec99a49d3873e4c5a4d1c9a330aa268cc778a192c0a50bcb7f89bb110e049cc76938107ce21bc2d085c70f6e280c0d286e90a024fa24d1d8ef0f761ef450e8a19285e26ecc76877d26f20af44c4496985960ef4896493fa6060dda486d73913461ef42ce980513a624fc48689ef0c065d144b449b98b160eac6d649a39422268cb9c893f12d2044c4dc89d30f2e24344f7816728be17849ae8a0e934728444dc89d30f2e4f641f087bb142624344f791410576268a4dcd739127e24344f7858f31e225a43c883a3285e26e4c7685971b5a283ac78d739127e2434ba289eeb00b4d649ec98b6ae735ce4c288a10ae73105caf68a0f121a27bc2a584190b4a5844aec811b13725ce44b4566982da517a6d0d1391b420b941779088aa4f1674b16490db1e226e448695db127d3df611b9804921b186c31698ef0eca283c3af8013021a3df47a192a52cd224327bed8f113720d54c778a0f0ebe186c3168765021a3df401282f52a4e3e2c1d982dcb1e363bc507946328f224faa31d8ef0c5a186c3b29462a90f043408a8341290d63be20b95e0b1db049cb16560386c2580ac75c5bf0b054e5e2c693969cef022407e46f384ea097c73b46f18de2183c37958e9aa2e079a368c6d70da1639e961901cb1cb18e423281ecb1c716743de8780b1c31d44b459814ac5f0a1c1bf962eb1bf08ccb3958dd8d4e55d298ec5d1263951d608a9474ae83393c12f8e7290c3111c20f849d2e82218426d58dba69a5eaaa75d4eb0fa141366c782112099636634d8746b1af125c2498431048d5f7e1ac97deb1ab1a6c1ac8788b1a7178499352e182ce080c97058d18a4a03ea548c3cf06aa2a42c67c3cf06aa1efc20658cd83524b823e0c3e9299914763e0851cb1971784c5658c98ad64bfac63c7bb0bf15f7e2ce87c52fbd4dc62b49370b18b1f2403258c3823661a29bcc12726f14e0e1a59382b1830f9c3db58bfaa2e529abfac1cf039a08ea9e3c019003e03ac9e3474d8e9a5fd2537ca710a0e29bac5ec1b502d50f361e6840cb1771a243c458b98c9a51c2bf4c0312fd162de00d8025025658b2185c75f021a07641a0830ab16b165c3c450c9843a4322099c34b026562ce29284cea8e31edca3887b2b163615cabe539180da4e42c57c3e507a60d92c56c1a729ed20264048c0c834306842e394c8aebf2b9c08b8ac2a713078cbaf4c0f981e14049c44c0f982613f46074bad975a5272c55c64b0e521b7ac54c04908ca01c4a698684b14f0dec16c525f809a497cc52c0cb0ff2207a33ec63b08c21c6433e8426b147166496c4fc985fe3f2233ec85d0cf9560e00b82dc8d97085c332846500621904c0785f50d96560ac50c25d24f919f6452867c83db00ec0f6589f84ba23520f8c04b0cca085c0f854e78bbe539ac4ec6c130f9626e12e9899807e49f2c4bc04703dd49b6332804d24d961fec3f867cb12b19949365893a4b205e2c48c0412875623e31386530772) (q (ReplayFast.packedGroup 6 0x119455c4cfb99f633e289cc5c10b6a05fa67dd13919f633c28f3d88b19d933ee3b88cfa8a9715342a5864b28c945660248070a283558c33f513985f63342896c5770b9143662f184cea1931fb405d50c7835e03ea832c04d09ae4176ac99059903e1fe4066505388c612cc52f869d1545412e1308eaaa0775cb4af2826321f1392e725827504fa098c8324e4b9c96396c12f8e7e9c97099413b8e4aa01f0bf4c3045598b1615627d8c89f11421f543f693e1000203027cec6532fe53e2e2a4966c9e8716249a84ec38b46025c9844c038bc6300a258c4b11d7a47ac25a91f29ca7118cc4245738afa13a42e444b18962480c2598ecc896312c425c8ec284a7094c72985731e6a0bf47c54e77af3214fa729c2530ae60bd417c8f42871b176caa9438b871a0e2a700c2cf1b9b1744bc34da1ae8209d4131905897d70d6416c443b887650ccc394bb583ae2faa5d8c3e124692ae6018980e92a700c4ab0403d807a254a54ec5251ced06861ea81a094c700f4a2145d98b261762514c275300506ce2e781b2930f00844c34a2584ca566a4cec28913392876bf6962e941b1ab4c554a07863e629a4fdc063243507b632281ec93d700fcc0041fd87ca07f2057c5bd015d1af601f98de87270a2c1c940b381661af24f3c5df17692746af38076939b06d4b81409b8016026a4d0c3d72cb5262e0d480fa8df75bec51e417182e21bea4c3c01f28ad25fe2ea944092eb1634bad49678b1e4dda4b1c6150c421a34c5a876492b707fc19b47998f325052221c5e30bc2110a4a9c64929ba07124a7c6432439252e4a594b11539252e01a84b50179040e1c08103246524e65318a2928f2295a49ac27704fa38ca497c2ef05e642f2490c5df2e21243648682090426429a486d0d9043a4142473d08504fa393a46cc8d90412083cbff48d991b2086486448d9a096088c82948b78b9215fc0cf483b8d664aca3add52d1e891bb6a498dc68dd713f455c46838c4e185c3b2462383c249f430b800d04b5179e8ad8fa105ca463a2b8ce231c5e0b9c710456d8c8655da2b3d03b0e2e1c6c81c4547899e14f421884d08a8b206c0f544dd85de24ba224d21d0c125642207c45908ad0a0612d989c830b1c3cc32409fa43247d42a98fb080ef027c03b81850f7a16749a388fa830b616c04fc09f00ee277c1ef809f00ee277c1e589f7257a1eec512879722820aec4d5409f91ce1f0404f89cd030a283403b89d1079627ac15d96311341061604f88e7139a248403b890d0c46159c314861b0dba1b1c46c84fd0b9e127420b840f0be6528c443888910d64c1425d8037030a272c22486e90dd61bb414085b102b220ec3cf80b90eae4a3494c875b13b50a0627e849d0b9e17cc444886b09764c14443925d11b2103c91389b12bb6409c49a878b02262ec43cf81870a8a151c32280c925f5061643785e707a61efc14087b323ca13743c581850ad9159e04f88e7139a188c48684fd1242105c20c83cb07321ba436385670b4a5d5445b844913ce1c9c04993be8acf1b1c27e85cf082e10642f99755116e221c445872710de2eac33c940d0ae2159c224893913ce168424a8063012a04e4111898688931b1c27e88b70e4e12742e785f3111221ac25d863b294600dc443886f281a112426e80c72eaa0aec15e868311421fb405c4623921a248403b89e3079627ec27e85cf0be6222434383df07324e743749755140e188c4a5854b0042059c99b85e103b22872311c5a1082e152c20c8623003657640498943138212544c5820507821dec1a190c704223732490c07712b60e644908975121a259c374897f09fa105c20c9755116e258c39385a10cf262dc0498494924325d4486896709fa173c03b895b1b42257c70096e70dd21ebcaed89212796221c15d886f12a60af426e824d2d0a253a700c07726b2256a6d0c0770796256a4e6c0770e0236844e6895a9b4301dc47387012cc627344e595d3318e16e42e389b12f0224d40da962291cf027c47349cd8f765fc24bfc6c712cd25b62d0849491cf239c48e8077273e23ea473c90d121213f403b88fb0bd6105c314861b0e2214ec36e86c723ce0f2c3cb890111ce243c819896d0bc259a24b6d5ed0385239e20b8419083e24142d0848f0d3e0af4473409f9422027a460c449201d027e04f807711f5027e04f88c085031ba414048c1942201dc4e5897f142201dc46089350b1e57f44b689cd2b9655044458bab1b42044c9d7895a9b4301dc20b834b27b62a1c4ed497f942201dc46089350b1e105c4d895fd12da2734ae5954111162eaca4e8a87021a276a460ca1100ee2434460960313952306afe89e32bea273428084172bda276ca22888710de49740da8447143258444ad811111820af4062941912fd348e33d937c950f177caee4a138f764f62508c7970836152c0b3944e941f16542b1446b8a0a51144459393111221ac2e6858d088e127420f846b2ea926b609398309247098c72348eda21609948e942ed8a560bb22b0c0ef056114ce1f3983e88170f9c9c08127307906ce2c3856080ef01dc49185330366237c48b858f135a0cec1aa835f11e6239c20588e5316e056c1e18597150e243a205c7bf07aa06acb31891d08160edc15c88ec935b01dc0d985331246237c48689ad11da245c2c79663123a281628282cf11124c14ba849ad8f7e) (ReplayFast.packedGroup 6 0x5fe601898a8afe316dc2dd80b4a4c3498416257eb84c609e488157cd88ca53fabd7c22b2f5d4416882910b04f23a0abd7c66f2e795e7e37b82aeacdf5e7cb3795af04320824865579fa11608841078d9b2b5e4152b64d66f211608846cd566f843608646eb51098ff220ca7a1d66f04c25b22776c419083613bc03b4e819d0209e413d8e9c9d033a5413e917699bf174c7a14c158dee1cfa608c67319bd303e6078c1f182a141c6084849912e212237bc70300ee1bda734ce691d5e098c8844e6984f209847404d2f9a5e084c1088d3e9a5f34bc1128e689aab355477682251a95355610982111aa9441613182611d61412ebcf910504c6412a882d79f220a09e473f579f84f609f41328e74af0318bcbc08026af0f0b5419c578185aa1d52bb1c45b1fba5d741099295207d49f693e803f01e95d6e01f967aa1f741ac13b9134a1df62748034f5b81c6068a49ac9351f8a09d47214f4f807e5704a5387829e9b3d347a790fb05e643927a6cf4d1eb60b948774f4d85fe0b9c7a657559eb25d4613e8e1eae833a0413e9122ae730bfc750573784c6099471652d9a78a5fb49524a75b17e4b62198ca752cb60cc41c4973494eb1e0c3c483890af629d2b9ad36d066d5cbe12f82751d055cb672f826320cd524ec1594931e895c4604b869f04815c0eb818e4f043634d2b81c219044234b2b7dd2bf0cda2362b62c2e719c141a6730826320d1581667d9604ad0b100420291a2acdb09f484251a3a34659b417e82ff1e8959b67bf830721154f1630b8619278a096a602c10d180959a687e82631d41596e1159294ac5f0b6416b8627003a096ab02c1030b9154aea95827704ea3b32b01c24f052157fe0b38396abe71c2c1cc4fef8f261ee278ed5ff2be6580c7f782e105ca3c72b01cffd1fda0bac78d4fef9fda3fbc17b8f18abff57fc7fe8fbd05f63c72affd5ff1f760c0478d55ff85ea0bdc78955fd8b8a16ecb9755f594ce142c52f55f3b09e48cc0079672a11b45bc84682fb1f0157c60e095ef810a0522af4c5df0ac9420e110821b2105509e2e8960f0a16509aaf3c43f0ac54f362d193ccabcb6054c0555d98ba25eba03fc35d00fe0522adcc11b034e052aad4c797073525a619e8968ab3f1c8432f494b8506252aacdc4eb03494fe60ad83bf11660fca9dac5a10f764ed2236c59127262eac9fc846caac31c4cad455438c8200dc213481780de205cacf50c9a1921f8aa96c63d043e4872a7fc2171fcf00acb624269b13a390c7f382691f8953762ef9360a22f168424850a9a22e3afc13490a8a89701dca254db99bb236a41b78db8a97b1e4c99487b6a96346bc8a2836f221526f6b0f89bca9470524c158f7d2927422c172907a9223142c48894c4a90b4b3c4e054658d8e324a0fdc1fb066d51062cb94410ec61e02a31d7870bdd515e1a8968ca89f056cb9a523da47a1e7aa0ac355282a5202a21c57b282a4db2237c46f11155106327864d25b15086007809ca81318dc35294090cfd50662ce93f1282b19343c4540d85ca3e329abd35702954fa631981ff2d154f8699693db8ee21eda89fc7871efa094a886d10d227d4efe15490d4a6fb225432d9808a6f307cc1ac968aa6ef195ca7f5351ae6e1b8a968c35b25a1479e09380d7034933ee2a7985299f302441204cf7867a0e8c165912a83d307a41614cf58e2e1a9425c86ce99e716f42a485b501ee4a7423f84ce8f97084cac34611809a071c3ea87cb0c225642677c2132db6561a676c57f053a0a8419b4cdf8476236422d48ab8cc218e411188aa99a3183caba48498cce4a5a377c6a92b2e1c6c330882b10921bba661ccbd2b2d2f76b99880095bf33ec66f8adf1efa33ec66f8adf007e16f42a685490a9e16d467a8bdd19e6330c6788cf923ce08cc66887db0aa633dc26884b917c2084c1798ced19de0c8416d51e799f6337c67885770f0d33c62a685492fb532ee01f82332ff12f762a48cfb19be4a7456f848101ee44e42de85b5099e0a3446a4adfa27233ec66f8cbb15be33c48f3812d26a233d45ee8225051a330c67b937719e60d8c44a53778972254a9a8ccfb19be44e456f935119e1479e67d8cdf22722b7c67891e726a31dd411a92fb19f24a5444a8029198609741468cf319a233dc25c880110bf217c3f980c2a3cf33ec66f9139197633d41128cc317ba09741468cf70c6e1c848f38cf308ca5fac25c885d115a2294ab18680a3cf33ec66f85bd0a9216d407b929d099e148c2928cd1147a04344874bdd99ea33ec66f8cbb0afa15dc46a8cf3092a11948f38f9d19f22f7466851e799e6330c2de85b519ee134413e95b897bb32ec67d8cdf15be33c446a8cf308ca08942a4855331ca2f7442b822723cd2b7e6618adf19ea32ec67d8cdf22720cec66881310aee15fc0a785490afa4d4407b929d11aa125c14685230a4a33dc3908a3ca6a332ec56f8cf519a204c41108cf312a612e467b82ff1f3a33e256fccbb19f6337c19d8cd1026215dc2bf814f04424d441158cc3227233ec66f85bd0b6a4a5444a828d19e6134467b84b915bd4d4619d913926a20b9467753518a9a153c2bf82dd2fa20b6a981c7d52e99267eba68211133d4bee11a81e6a5bb06d448752358cb61e1a90dc0412ec5486631e820d0cca1a028fac71d058547ae32587370d41152e335854a99f733ec1838cd09573))) (q (ReplayFast.packedGroup 6 0x6ec68b8ab10bae1b1ca6291d3119250d49d195450caa607c8dd84ad2389278e80d94831502278c0de8b7715a664643c891d330ba26e45cf5483a0362a044f181bd29065ac45888b39077e583c8d788c924ba0f94b4356b1ad625d1463a56b18d8e474ca3293a30ca61954aa291bb25321684b588c70a907319c59683bf26d646bc1a283e518855196b07948326752a064f18a81268e2e0a540c9e3268e345c6428c9318ae51942eb94c523a62324a1a93a30caa3ac425791ba93c76454c8f89e314a6292cc8e991493c72a042ee992107760efc4f18b1313c2044c3d494bd067651049768c72b2432a548d792cf32412a06c8e8a80b2430f944e04a8195020efc5464a81a35e2a3451a936b068a0f94540591fb22a2a64550991d8d8e474c2ce9600a68f16749a3591b8eba28c2c8ccba30d8e2e52c8bcab10d8e2afac8ac1c32035568606d88132b423c1a661c6e304ba410432b910b2aa602a466191d6b2274a84acb585d8bc23ac4371825d1f1a5a0401986dd0d461acc88580a930ba02e2a32d4651909643e390863731293096c878c250d8e3062939c61924e56446c4e8f269f7b09d47de590f8d921b34658590dae762182c85c27d1c7141561089054b21309f4718566d84ea59b2c4cd8990291620e30c9882b17f166446a98bf31452cbe36486cd165d396e72d82f11d1d641e36486cd190d5036127940d05651d7652d806d152d1b0e3ae86c2b20b1b1c58b5903919a4a8ac80c7570f3163fe1318e3aa2d745ac38b9168b1fb12e48e952eb8a06111c6bf92eb09b11cf63dd873caa0f3bb4a8355618c6e55824a5c0a712950e6e3cb839aa9f306a4a7c552d805e54b2aa1c4b92a85479e1f191e6a8331ef4a0c483b851620ea514c63d1451261e00a898682df0e440b75319836a4c62997c615265d62c63dd98b08e7b3bb439e53738f764dca2adc65b0ab5497e055925eb1f7069ca7458f987760acac7bd2bf2f3d63d61f28424b1e70fa4a5e416d825e05b2105c20b1ad54d5e9e780cf823606bc0679356b1e34d2c3dc54bda97a1ecaaf3d7ad2bcd0e363de859d2a8a0e32c54c5970ec61a443c057ff82265ffa572d8a915c963be2ef96652b1262fac6fc22b0559636e1f2902730d64ca2ba4c7610ec6266a95dc5f312ea142cba48b0893374ca41cc43dd8f76572a0b6c16d07ba266a922d2bb2489633e4349328a99f1bfcae9499bb0b2266a925c54913ce177c21bd24b086d504627e9411299d62e62a4973b25895046a0885f2b16f010c24958ab84224352278c4f100ed62a61a2834f177d629e0e781d10559286e2928a1a90c34b0c36f45898b1213ec43054fb80ee53eac45c29f235514662d18518a95b1a6404994aca55b1b44956588586fa0dfc19958738d0a534c03a4151823a01e40a8586996de107c5b853a7ab1210be26684cf085e4e9ac32c0e92f194a1e3c292870f11562636d9588b0c346bc1f7917cb0ab20fc1b958538caa124ac27c08f0479575e1f395d6b07f0fa47adc18529b201dc7ad49798af625e2c1ec3e905690e6e1f0816d073550de00b8119286d19f6330867cb00b0cf45814ae595ca2c0a983d3072dfd2b961a18ae4a6531c3c03b9328b007499c4e05775857a2992b37c09301f1572e9c2961f2bb60f94c5c8c96a7034e042e3940098db572c63a95cb18c2572c2818c6cacb31404594549d8b421e029c7c1f72695348e2818d2291970d149c7949c90cf1d042fe873e8d7f1afc42647df9a4601b43ef88668d7f1b0446544a5894a1afab00d545274551ceb2c853aa8c73a542038eb0a8af142cbd549478f7e251aa0ac66b0f1148d68be8f8d228a0bfc846d23323b132d62e88791074a518a657c1bb319d32b61d192de992f0d6cc054c8380821342632c47b0a7931061f2908c982f305c933963a982f308c15b926717d12f8615180f89727024cb004b2bacde236255ec65124692a4627b80769417636c4684a098da6094414947c38db21cfa1eac43129c106860dd890e80bf06845c98caf1906017c1e58c6480bf06845c98caf1906282c50487bf00be2cacafb8abd28e20f3c9678c4080bf06845c98caf19061efc1b39803195a282c50492cf18820f3c54883552eea1ecc64b87932d1619cc9a594152d2a364c00b800f0f86515ca398be12af632d429a806d00bd0686c028c8307aa1efc3d987930b8e16e449e8a0b14124d4c0d5857b034205f4c3882a3076e4d2c60b954530f9603e5d894e2b00b32bc5c998018f82243a9e6c093279932bec008caf300632b4c028c41301e5bb4632580fb002603c6575805b00232bcc028c65301f0aecb188c16b00b600c6569801195e0efc0ad8bb3057a60145955801b01e2cacbf18be10692600c65685d107564fe4c00580fb00632b42c7980f3057497444396feb01f4cecc005805a4ce2f82c01c7ff121d60069cf8c64afff0d2c59d52df8b1e5bfc449885325bd0cbe197874c9a4716440368d229bd718ac30e8deaa01f403c1a5833d15b1403e5dc834115b92aee2cc9322828f051c55d4ce199c2506c13b900e99c30b8c173952e999f333c67082f319d1506e726827d20ed5036adb82ac86bb07041ae941aa28b4514170940ca28b451417b8f6eaa4b3f2c7fd98151e5b41241838f2ca0af549482b57fd9d960bcc7475755ae6e5d52a6ac04b0cca5352ac3c8972b0d) (q (ReplayFast.packedGroup 6 0x1fc453791d3181e4414820871128762f6c2494c0f9d621c0c22c8de7006e303c8e682250c76354c3f792af01723c1c00280a900e2442c3f482a3110a56548eb4d53844a228c3f2959500e245648eb8cc380964efc7834c0f9d621c0c22c8de70fe2303c53791d3006e1cdc6614c0f88b229bc8e98037083a471424984b301861fbc3f592812526109c305955f221641045edc69d2a7129be01b827d0972217caa147f19d6200dc84c905b04360714add8813000a1fc24fec4b32af11c0e75889fd0e0646ec94f8d53008254ec84c905b2c56473401a8a2910264a349578bdb1e0e471407793dc8e0727f4758870314de303c01f8dfd211b0974b3d5059814e1f2c02690589bfb00fc388908d238a1cdc39691cd23ae4b543f5928d252620cc6fe8f07009e4e84077809ca743081c1614dfd8cae37f488582c30512081c0f252d58cc200fc01b92af1e0e013c077809d040e08a486a80b92aca0b0a846c0372c7e2f6c3f787eb25024a4c84691cd0c761184213508d8e5209bc8eb8cf5a21602a4acb4c0f94de1c443818eb1006e27f484c905b0c922ebc4098815251a22145ed91c50e6e1cb48e691d7043a198433f4bafa13207145148219041247348be90d52b5e0c843ba8bae94df1c0c75889fd037e17ac53790412216441460791c5274214fa607c0a9006e2f6cbba87eb239a4a4c4ff959723ad29be7588037037e17ac84c905b14de204c94692af1e0e2f6caa891c497b758fc0614a6f838a28a41038209239a435432592d48e073ac44fe8a6f238a303c8468bdb23a6190413e8037037e17ac29b95191e0e4abc3f987dd19ea1c0c8eb5519807e013ca8c82370139423653791c51d6227f414b908d274303cc80d508da3a612e413e8a70981f29bc8e289fd037e17ac29f8bdb81e605da4ffc66b13fd29be75891d30972190413e803713fa06fc2f587230e2a030c8eb87ef2502550c23091cd0cd629bc7be8eb123a609f414b8703181d29be60d829713ff08dc9d049fd93fe46ec94f8bdb1bce27fc8dd929f2132086c82d89fd238a29bc758802b23a615b4409928d255e3c1c078817693ff27f48e28de71d6227fc8e9908d0e2250ee39b872d239a394c8eb508d9d62379c4fe89ff23a64714537802b037e17ac29a84d5211a41048859105015202e43f592930fea565c8eb84e71e0e4d9e02480cca11b3ac46f3802b2132416c10d86492b4248727c6ceb10056426482d821b0c92548406149ffa38a00ac0df85eb04fa190425c80c30fde1fac3f992810fea1f74bf48cf5239a475c398853509aa139c7838049014e03324feca6f1d62379c0df84f901f24d9c4fe91bb253e426410d89ff17b75b94a1d85e1001e05fc0b38f8d211a42624ffd0990e2213e475891d30e8612d493c82a30d4e442a4fec71109f2118c2598bdb13fa47341129777311927f64ff89fd0e52615a5edc74331b20aa4c558bdaa6cf036c6554a6f9d62379c0df85eb26ce29bc8e2853f0e6e1cb438891cd23ae089472991bb253e426482d880f901e28a2729c2252ade442c01584650c765654a6a88a521aa1f9cc09829b1e0d29be7588e5323764a7cb72943b2132416c2f0800f14de5ba47c6908d860e4234c13564dad0e142cb2653679d62379c0df91d304fa5ac43889367238a5f8c8dd929f2132086c407856cafc706fc6f396b104fa00ac20e84b90c822a8c06198230fe647343ee873119ea475a9b3ceb123a609f425a8a6f15460a5c2319366afab050c0bb577588c25dd238ac0c3251e1c52bbac4b30c7655e2b77c63709725bbab68c25d0dc55ac62f5853f238a12d4b43cab30a1a2a8ab1fc4b50966474cc4891ba95032a043f555cb8dba619cc29543fa2b25714a4d53c7896a12e48e293a3890246ea3dac2a31e0d06fe3da81bf0bba4c9a9c1c66f27414d9e94f91baa6830d2cc024ca98b164e0a540d29303911ed60df87b5037e0d9c540825d1d62093488580a9039220a494680b900663e3264ccabf2eea2a7a35fd24f21a906fe0df89ef0d7d312ec1191cc95cb46ecc7e8eb08d7f06fc35f81ad2035274664c8c9f0a1232a235fcae50d7e27440df4ae5830a06fa4e8c1a92035219e2848ab08d7f2afc29d91c52c362ac20dfc1bf27461afa3aeca8b00da296235fc6bf0bba4c4c9a0859f2036147438080770b3a1edc1dd875d278e615c62592c710ce1d5c19d86c12c7e0fca3aec9d10e021edc1dd91d70e2228c43ae82070d364734c71866128121d5c54495c32da220124e8c7010f6e0eec2ce851d148e291403b870111c2292cc2b8c4b258e1d5c19d83f3109a4c14b6f49718eae0cec9b3475d81421d746f346bfa036572c0da89710bf2274435f932b0e024ccc3c583bb15ca0fccb43884d13ba319c98298570bae1e9436094c695cb1c044e8833b15ca1a6ca1f97f5298e1d1432980f32faa4d2ab43c15b16764dac08b8b0292e317e4ae5901b036a520c35fcad3172a17e45bb896f12e22e0c5b4932b0e020ef41a2878b30ae0fcc2eb86bf298d572e52899152b965a1cc8a8a932fc65ac49678bbead632a141a18802ad0f6454ae5948398ae4b3c61c53a3acc606fa4f1d86916e91226086858b091112b6b559328837f06fc2cf9879322e474c2d29600837f406c25689e3037e06ec52844ad93c612b480d4a818dc630948e944ad837e06ec55f81bb1526) (ReplayFast.packedGroup 6 0x195c01f80591d6213148dd803705120a8c0f28f0704524abc67790d484df1a9439486570c2200fc02c8eb1098a46ec01b84c7098212ac68c87b522161acc1378289239a079438d8207046610241c5825b014a55aa3dac0a932260302394c6a500b23ac426291bb0c22416c39487ef24ee2eba394c72923ae1a9402c905b1d6213148dd803709564abc0608f0701521ed2394c6a500b2416c84c8eb1098a46ec01b861109562ebc40688130faa4a3495780c11e0e0014054910b05364354104958c8d4b016425591d313fe473439086370d4a4714758827d115a475c3948cc2915b18dcab08715115a000c454d28d017d1ed6151910a8e53474c1548f07053a442c47687b48d4b474c4ff91cd0c6e1c84394861100b212ac758827d18361a948eb88a9198743541098665102a442c151924f1e0d22a602982292b6e4e144f546a5a3a601644ff8eb104fa473439084ab0d4a1984ab094071151306e30892d527452896109926c93ff1ca44a7cf7d0c211cc6246873088bb3ac401a845d14512056353948b30851ed6353926514491ca68e9909900b212ac75882970e5243543da91cd0e42087493c86a50d4e475c14e910a8e5300d413b864300b212ac104894f101a204c40a9293251a1f74c6e87288f6b184484c82772b5e08c422d821922fa0c84c134729a55e611c3da461180b212ac6f389ff1836184439491c51d62441466191cd044a119c7c68f0705363f9c86a4f8d8056029c86498129987379c4ff8c1b0c22097439491c5220a596c86a8cc3141a475a661c21100960164758802b09561c74ba68819103e1f543f687e7105a02ecc0882c5014e118c78391bb053e49ec11a986094e75ddcbf4472984ba195c0e68059095613148dd8eb1220a00c439491d705463c1c02480a701761fbc3f592810fea5fa48e6866b019a1354407c2a128951ca635980591d6213148dd880f239a1cdc80e4611983627fc6f38059095618448e28eb10056030c3f787eb10361f949498a730e524734112846730221fc4661472980b227fc60d8de70c223ac401584ab01861fbc40d87eb252629cc394910b2abe183c7c690d5009608440f74f8d8cd6195c0e682a9045649c4729d23b19eb0a9ca254729983601644ff8de70c223ac401584ab01861fbc40d87eb252629cc394899c94e73ac46f391d72e9a435467a91d7238a0a2414d8f0701f25e3426b8a728c23016425584c523763ac401880c30fde1fac946881b25021f9494988332fd2473472990d500960844ba691d70c22442caaf860f03dd394e75884c5237612ac337822b23d61164213860b2abe54e48854c1b93fe379c8e98eb104fa00ac02c84ab01861fcc3ee87eb0fde206c3f2928d10664a4cc6e910b095609f460d91d70c231fd401582a31e0e0124053829d21aa08440f5861100de0afc065811502ae0d141e08b3a9837611cba695610c8218fc86a91cd2376476411580432ce51026c30840900c927fe6f3805909564264017821b13fe3ac482d8f8d2376030c26287ef0fd64a348e2927710364a4c41995770c12182c8fa91d727420a8c14e8f072b2243524ffcde72132086c01780590956474c13b894f10264a340618eb090bf00bcad1952c901f1c6c72947318e6227fa381c7252b0d1bae018863b22b2534caca46ab8dd62aca0dfc6650d022214c2140599d621c0c22c81bf237601643558481008254ec8e291cd101e5f9c88580a90e4a306c88282c3106220b445192930492182c3078680901f426482d81bf23761aaca9d91cd1d621c0c24091c5043a1c9440746ab837e46ec02c86ab00865f9c8828eb10e0601640df91bb0caa1aac02197e7221602a46f38c1b08860734015841708b202e43f787e510be01c260dc2070fb51aae7588de7005606fc8dd80590caa1c0c22c909920b6086c3559099243a191c8ec98270ea249640bf85e10ec91fc6015856da55e52648ac4059837e46ec3818eb123a60164240953b278e47148e6871f0ada1d1c5598095112915b68e691d3238a1c7c758909905060a5c3a38c1a80b3474c0df91bb082e1c0c22c8eb11bce00ac2b681cd00861974221827d0fe23c1c82091c508fe473411287210c6e535486a8059252141066f38eb10e0606fc8dd91d30ada09f432e804308860734015841708b212d406187ef0fca1f44103981110bf011c94847f1837e46ec32e80431d6200ac3818459255e1fbc3f29813040e1f422b6cde70056116484c8283043615b4355c813251a1f9c05c8371800a01c20dfc7031d621fc442f803f25aa474c84687030fe2116442f8eb125aa474c820848d239a18ec27c81bf0bd64efc88580a906e23c1c0778d5323ae1c6c330987f2b2d0dc631d80a917b612bc2e780371a2e346c95787ef0fd6206c94092930f9610a4124959729364354a2286ab23ae221c15385b306e246ba9dfc03f2fcd410675891c5277e097488295c1208247343a297750546029c78353bf896600dc60780c30c1618ec3f591cd252609bc9d0d55f22154b5622c8a6e9bfb029cbba47b5a3ae1ed4885485f8fe23ac401b870308b206fc2f590990c92217c8e9905b181e471424691cd145208744098815251a221495795951e0e475c0778d538e5a5342607c037096651540614bdb806e5ccc213485fa13200dc22c93c72a860a0c42f47f1883a1c0c22c8eb11bce)))) (q (q (ReplayFast.packedGroup 6 0x580430193470b3e52c448785410bb628f45138a37146a616c3af849d0d8e4f0c51745db92ee1f34525810d27a51766a2095df175211fc23987890a4f4cb4a5e87b128d262bc9c78676826717743de859d0c064d1c2cf84bf0a3a4c4c03b81330a4e291c4878a310226176a099c51d00ee1ef42ee93130b3a180c2cf84bf0266149e2a495df17522e9c2ec87610016004400786f526661e2429398ae82671ef42ce8603268e167c25f94b10266289ca8f890f2aee14743de93470b3e1d7c66f8877146e1274b0996d2aaef1ef42ee9313268e167c519551f897e1ef42cf9347146904ce3de93470b3a180c2ee93130266044c9ae890e8267292448781332a3e01b4bef8a3ea5ef2b545bc9835174145ae0d6938095fb60545d448e1853e0a42302c15b25e9176e096873125ee5f7cc8d4527a53e635434d823d02561d32288cdf71a8e12e470344bf8f7a167c3de86050f9214443de859d0c06291c2ed890111fa12fc54492cf14fa164cc1994410676555a25fc7bd0a224d643cb8731097e243a288c7bd301a149c28888e10f7a16743018a27147a236c03b985b145e4b3c516983306b258f2470c7bd301a144403b839d2aee2384089834b2e8a4d7447b890f13ce12fc5d4878b0eae164cb0c97ff07e616ac57e48e18f7a1674c06851100ee180c29388e1148a294c3c889b9121e279c25f95df17521e4c26285932652290cc0a82cb22d555de3de859d0c064d643cb84bf121e1f34a8fd479148525de3e68a528b270f94a5e44bf8f7a25dca8f859302e63e2c25f95dea9631754a584c03a7aa55dc2e2800b1805561e429983aaaf31b243668b96aaef4f542e288630022300a253c24f094d0d5e08f8357029955ce9338a7ca81b629ca068026aacb571c7254c07837a301aab0c3e525d5557ec248ff9060e3ee2aabca47121e5be451855518a926432950c00301524a84122554391a60ef4b7a553987c62702436c49d10d95486a62805e90db21b425d551d90d64c14b79543983b2243a43ac7572fb121c61788ff706fe09a2405d4392c9115be24e974f01ea21c443a80c50fae202c2b7551987be56a2a69c25d077152c62eb805e8e2b12d438a421f805e087c23395bd2a593cd62858a989bbb3cd46ee54998c2a5262193c3270b051aae3558abea933187c372527980a61694b294cf5a4f2141c27e8c78996f19cc0e7870f19e932c62bc954499570bec8b94a918e1e01dc0e88a90994f32ac6538cb109f632daa45c10105ad37768de8ddd08ca46c24e8d55713a1515605096930b420104247543b9cce3aa469b8ab91d49501e01f87d0a7ef098c75353dd8bc65afa278c121306d106620c841b09e14f1ec10853ca77f003c16b4ce58bc65472664cce504ea3322936d26d02ed4e8e7128ea50aa63aba9d0ce2505ca3a1a96ac4ef08a251a293ccc7d09f6322a936c17f02c2070a932c22b091a00fcb2e523b87a652f244bc8972e9929ce2328a729ae301446b851f5807e59ca354c773274a1aa286ac04b302120962dc8824a19316e49fb506d8bc65c62826c5a10141410632886e69fcf178c9b042a78c5a106c99482a69e6b3cd48d984671bb53d860548bda9e6b11842318dde9e0f394c83682e51e69394e17182fb1ec1330e2d28364988b199431e867f29ca55ca382c5490e09306e6228888975f11342288536929f19444a74a91854252f2506ca4f00bd27fe332867e929f1c3c03b81d1054251c2476c761259522b63af890e91531884c384883987251e464747cd82264d72398ca7d28f228c2394c75305b107a609781a4818700fcae440bf814e07a2001c0bf0006030a02bc0eb00ae1f32378cc9128f22c7a302c1bd0c091bae2df87b08d7f19dca3446a9813a02842d296b680af015c07546a5832e070a308d2933081117622e8ddf044245d222ec2250446372a224c66f0efe0ba21c5c38b1b1e0894849438b843a086c6ef42c5a09a086c1048d9c854f1064548426f88b210fa118c4650dd507a6015838a80b31844352826f238a07a4118803f0cae11248e6872500b209740f28207045208cc86a910505463c1c3e587d5105a0b14150986080b309bc8e28449239a1c9411881e90d4a184402c84ab1d62117488580a9017e1fac94692931066072416182070426088c86a917d00a656dc15383212961117632b803f05120a8c0f28f0704521afa224c94f0463416c84c8231239a0164255845c8463426435281e90462102612e8a0c8463016430886a503d208c486a8209095610248858eb1006a030c3f787eb24ee4a4c90e860b2ae908c6335864b039e08c493882a91ca510260f4805909563ac401a80c30fde49dc40d82a31e0e0a7486a8209089107a6352861103d20974bad905a83d3475c02c84ab081207a435293bf0c21102688586a91d62557c05488a9105107a684c81e923ae3c1c13791c509ae1c7402c84ab1d62029c05f87eb11061bc20f4c26f238a475c38e80590956102486a82091d6200d40f480c28813475c02c84ab0536442c75880350f690e2eac996db017509be30887290d4a00fc84686a50e52195c30881cd00b23ac426291bb006e12ac13791d70e62473431d838b221602a40608bdb0fde116440d840921aa1f2c78384e700ee0aaca5e4409807e073402982290ce60274153851528950e2e308872904de475c39891cd0d4a) (q (ReplayFast.packedGroup 6 0x2fd2611d8bd14ed2fd65fa83b8984349246cd4c1db0f229da60bc3bf022e0cf49b44bfd82b65ec25fac36117fe05ac98f8bf729160b2cafb87bf29463dba579caf515e62fd4ba28bfe95e70fac0c18af317ed2fd60b38af5022626a44d596e70e164d741ba85e10b2e2d66461902095e72bd45ad811300ca0d141e092ed07560dd41f98b3b0b2e21342d58a4f8b624c1496b49a78ba20e8c9fc45a98b5616a41bb49a58ffa635a1bac375184263141ba8c21026617744d28b59035a535a4d2c3751842269c5fe985115e62694b1c833b068a50643de859317e9269e1ba985b1841145e1f0980e86eb0dd4c008b5886eb0dd4032851717ea32bc487451786ea01941e58bfd0f7e0c34165851727fa3fec19495248a2f0dd403283cb17fa0b2c18687bf06c206dcaf28ffa86eb0dd45fa85d10782045c4d389a507560cf4a4783f316765b042c285691096213442885b10d8220f4982934d063a1e8cbd582c90eae4dcc6118a4f0a0a017c487906d18390dd61ba8bfd077e61dc57998c7182d0dd62e8971d18465b9c1ed89a7134a1c1c15e845b06b20dd4b21842503e62bcc169851706965684a09953d0cb65b52403c4470a02163408988072a8127fe8ff91f688ef11dc2428582842b08544ff5653b02e48443929204ac9b606c9068717242148260a1975ca3ef47dc38e8723241147fe38d872523fd5356a6a8f1aac8b098470f85531cf1248e4918feaaaef38ec1398e32a9f71a5c15953d78e7203f228bd3290a2d13deaa8973b0b8e13dc36f4a7591aa29d291ad7d71381286e2c785d12aee568417b82ff11c1177e2ef8a1aa28b076402f48678ec21e6234bc0db29f511be33d85ed0a1a11ba17ad64d1552219c55f42e19ebe0bd417b82e11e611a3e91a914527ad026e347824101361a5ab1fc599112a545cb3998a2ac7b337c61e563783b22e82b19c3c72bfd4a8e9518123086a58cc07384a6ac6710d4c81562d8ec25eb29f4ccb9295e31d22acd86b27d10ede3af810d0ab10ec61db83b0a47b1b1c91e80e4ac3360543c254cb8d1a1e229ebd6a71efd4ab647687632559251e2d093d687630ec44a349df8b9e173402f43fba95e31221d8d66307620edc0d581610f7e532c0be43b1acce0fec20381bb0f920d541db83b12c5a277cb0c8a7a93bf586454a87b30b7258cc4ef89dd29d65104a5e56338b8e1e2c2c796ff148a23ac3639461151958b61b08355145a0d841aa95111ee228bab0cc3a500b1584ea5d8f70a9d751e463854bba9760b5a9dfd3bf29d557a61038fdd2eba08448fa8d86a0ab35ac86e821723f9366e6cd821b20a914e622684510a715726be08056ab7b5f0415982ad0ce60ba26cdcd9b0412368a1e4c4c5052d0ec61e483b1049a5a92ad7cecd0f3a3b4a818d64512cd3f5681882131fa956862c78113276e53baabbc58f02265f4ca77552980ee036c153551fa46650840a74fb99f720b947dd53a792b65ef250dc42d267e286c2928761274d54262c788e0a843005ca1042a78c360a9aa6ed1f50291535617e8f1282d314d407e40cf835e05a406752498ef62152051d62d01c649240d285c101450676a948ffa82d3046c0b493cf033a0b6406c8621281152c62a494dca9531a7c1b24b3396661414b2c4b33966614345914a0b8a16282aa32c1f7053a63c2a28c29d053614ca28bd6e70a2d31161068c44889308bc22447b584c61ed2389c6610e2550de09996369ca704ccb19441988325422653c3632e2127464e88ca685eb0bd4729541180564aba118c225046107e609481f89437168450d40c38452030a30fc61f31dd10be8fc842e8fbf16443ef433186aa0cc29f0c3e527c14c66a119318a813153ca1b5403842e5352389c71328114f4e7ce988ea34f04cc8d3524599f649129e8c5cf28214f0e3169780a68f52a4b9640e381d201dc071479b8f365142989c507152d4c1e2808c80a5cb05849e850698a3e59da5d4d72f20d12e9e2c3890e96a32b2c9148ace947309d470f49cfa62e31ca4d6c3770ad60b9c439497783a607441cd89c69233153499448e18ba24c1a439c5d110e521de2cb87808b27164c2ec807690e728e4a79474b8b2e1d2caf4486dafe205e22edd64918e1149e1f389ac8a2f0f940f9887325c913de35687b8897f098c892443b9d4209f48cf41338f921ef42cf84bf073a4d1c099851709ee149c54c843b163e2c5458d990530b652c43af8b0719be1e443d3443b897e1ef49a384f70a2e16742938a99087604ccb008a971542243c20f86c7021a3e5a27bc7bd268e12fcc0681330a2e14e42ce96010bba1524a2095df17522e9c5a88417253e1d8400883b9287a1ec43db94690b86114447084f68a4f145c3de84bf0b3a04ccb0093470b3e10ec2938a33121e28f4a018a348bb31c3cb6545278f7a12fc2ce81332c02180c9a385db121d145e2ee87bd301a167430193470b3e145c03b852711fa17645189557121e0d34398945314b5149e2ee87bd0a2e01dcc06859d268e167c43b94412bbe2ea423f84730f1221b446d852690db1ef425f859f268e167430185dd0266145c43b944117526034aef847f08e60e7427c841d0eae21b44bb80770b3a1e24c2d85271232519447b497780ee25dc51a486d94a6292c52686c72c6a175c43649778b3a1e24c2d85272e8a273a43bc5dd0f7a145c25f859d0266) (ReplayFast.packedGroup 6 0xe442b5858706ea062cb24875707d605ec1ce80d9077217440b3844906a6069c9d44449878251fa1a9c18b2c9257b432c895106a50e4619e818b02f60e7406c88b507220dd498b83bb27722d3c9cf8b5d2c76609452043cf836a05221c8c0d902f60e7419e83eb031657b4b2486590eae0ee4b7f88e102ce224c3c5885307e60eecc2c83538ec2266a0d5c3bd05960fcc4258851107e4d342d4939a8317062c1a9806507222ba43df83cf15ce4b3c1658ac303564d4ca458ffa879f32bc515439181b2163cb7f88890d0e07641ba817b01b25bfc443925d073a1efc1c8875710e623844c789930b621e2ca3787b329922fb41dd93df169d0e463df85970a9205ec3c28781290210041af84492ec50d4e0c5817b07d60ee20c5c353031629040c580d90bd605ec1d98353038601940b38a2b02264d749d4837486a7062c51583e1285a4af43cb80d90b1e5bfc444868702ce61640ec83750bc2165ca2f8a7506a5062e0c5817b01b2163cb7f88890d0e07641ba85970bc229d41ce83b300ca224c429834b07e60eec0b38797257a517cc2c942d06a7165c9a18b590ee21db4608418b8fee05ec1d98065073a03640c585e106ea161c1c8875f116a0d4cb8e8ae6872305ec1d987cd00c9062e0c5839126b205ec1d98065073a03641e78ae7116a16142c687850f0252a4576439183160f3c1c8451786b22bd21e7c17b02260ecc032935d15f90e463dd83530ebe2bf21a9caf702f603642e8839d2e860e6457886e90a0a5eac443888910de4c143d196350b5a503c5779615018a080cc688aec8317059c0c5945f273a0d4c3dd8af707321ba40bd8929124e24943ab83b300ca0e7406c932d2e860dd45789225116222fc28288871112043c08485ad0f1a1e3ca07886f0d0e4c1406480c709b25cc4a7e87a086a7059ca2f875702f603641ce858f11c257441dd98590eae05ec1ce80d9076601942c788e12ba20eec089942d265a26a20c5c17b07664cc20bdc39106ea17840c5817b31a60d4c22d8a4086a70d4c032839106ea062cb24875701b20f3c3fd8a6a879f0e441ba845b03150d4e1c88375031617841a981b729760f3a0c5c18b07220dd45158b5b1586036428b8ae72ebe4b3c574970107960b2403283ab067a0f0445a937107e5145e1c883750bc2165c53a818b14562d6c56189271256152406c946f00ca0eac28b8ae9134e0efc19d8c408ff7174461f451781b2059c97083db2ca90e460c580d90b0e48944449305072228ac3af8ab515d2145c56192e115de0f2c03283ab116a58d4573971d15ed1fde3e08ac2872361e41c881a7036e2904032874b81b2489444493050b0e1d7c55a83ab14d622d41018a6914e25c74b1a8a78872361e406c85870ebe2ad45359311148203640b583cb14d20e44032445b836a06021e7d8bf29710e461d588b4831703642c7818b0b9617849cd88e906e9062e99380d90b1e5bfc444868717ee0e440c580650bc20f3c3df859706aa24f4be39441282a61aca25418b8316116c65680d88b13223cb7f418b8722062cb1d98c71801062e06c89ab08b60e442c7982b040e0364089858f0ff626444c69399031616ac2d7815902ae4e6c443886f069604dc09c802d00921f4c3e787f710621f8c8ac80cd2ac20b0a22dc589077e044c1c880d90b1e5bfc44486870e9615ec5fb80d90b1e5bfc4458bab318e30042f08a7506960af409c845b00c62d361ac97688e97631c60082bd2f42116a2c4c3bb07222d3466e8391318e0e444d58b5d01b2163c09696ff0746509c439888b16aa1d5c9c997bf057a2d5c22d850506b249fc5a984470e9616241ba4b4d94820e44c63839114f2268c15e845a93570e445a793af14d50e465a680d90bd626ac0968391038605da1c8c0d90b1e5bfc444868717ea0fa41c895f302c2061403b8bb1264a60c42bd8bf716b317845ac4bf5935601945fa8b4d01b250bc5354bf594d22d364d58c1917ea2fb460e87c116993076ba280648a2f06a428b4c1981b2163ca4383750bc226ac03280d902fe05540b3816118320f045d94c199356019406c942f169d304e4458bab17ff0454a3b49ab93560dd42f08bff17ea1efc2cb901b297629d4a4f8ffa97ff2fd40dd944914d206ec06c944f14d52fde0ec837497eb03642c796ff11121a1c0ec98d306e92d6e0d481611a792bf65d2837495eb1e64b2197c895e7161c2e6939b11162eac6544a778b0e173491e49ab91d25dcc06c458993562b0a06cc0d90f7a16224d4d35d06e9162606c98510bba04cc4d48a7715d21624561916b035a584c573458981b261444d48a7715d2162403283ab02660efc8d792cf07ca2b9a53bc58900ca0364c2889a9075604cc9ac8c3115ce2b0c1e083df235d26a62c4806501b24c340d689a906ea616c1a596f9135752bc5a749a981b2162498681bd035a01942ee944113520d2c4d589510b262d3c0998b4d15fa3dc24d5c58900ca58e453549a9b0b603622c4c7c901b316245ad80d915e601941e58bff0f7e2bd44d489ab295e0dd42f09441247516263e08a7681b329dc0da8bf502c263ec9c698c3023655a460c8c13018a03641ba8c1f0b12018c2d2814a97eb2fd46cd8c2317ee30745ad8a7702ce0eccab4806506ea0f0419e875f273e4e741ef8c250dc6478c3b891829b3729dc5fa81b52e092fd653b8c1d036a))) (q (ReplayFast.packedGroup 6 0x1a842c6850d0cf617b442a890d1116018c04e93932bce4e5c23889f113da107c28a89e884db15ac34c87750b4a007c13389e50aae0734008861d03a609b4af389f108821d7c47e82ed036627a2176c1d103a616a4176895d07360ee22d4c2ed0772162610197048ad7099c00f81cf039a0d8c4c188550f76482220dc1cd03a65af2148c29100c9008e2c7834b2629007e00f85570ba2106c1ce80230c5e18743fb85a90f2222fc3a586290ad6069cc6586308ad715ac19d834b067a18b22b5c3f30b12212c2b585690b1e20f4915892c8e9707340e9896b0b2e1eec9a18971292516a600f874b0b5225623a5c5570046007c3fb841b073a07440e9839b0e964c5c1f989d710a2632c9a697a712651fde1dd88b30fee27bc4ac47f7877a27bcc638954803f106c1ce80230aae18bc0e6861d03a6223c00f876513120cec3fb83bb078222ccc6389ae916707440e981672b511fde98b83f310a21eecbda87f725ba250200fc01f0776008c458c7bb2665007e0e981cd0aae223c2e8841b073a007c3a583f30b2e213452788b2803f1e5c2f081671f16059c3cb80230aae18ac00f81790406533c25446318eca1eec3fb4483ac92243a011c3ab0aae174401185a90e9623dc31889af116224cc24189590782045c98b84492c96275a458d7710f822562318c0230b52155c4f085d12c3e24cc2c7939b1126214c31882bd077625f41ac986a8b53059c0e881d32a31008e01185570b521f04bab88da8b53163c1a585890c5216a2011c557039a074c011888f934e0cec3fd87571311008e2ab89730046247c1a5858f285e16244aa83bb30d60d64447402392e60d9c133862b03a207340118011003e18740e9801911be587c4ab833d059622c44b48cf721ca41ac3d783b9226e0a4474286dd006a12ac3da48df8046004400f81d30032587c4ab833d059644ec458c363111f0af44a647f7839a074c3adcfcb1ff60bc482446318c621d2e1a589332c3e0cf44d7463187e60e7420d462d839e074c4968127066916a61dd83bd299a23ba2abc5a90aae18b44b787c1122518b60e881d30c5a27740b395188c5b5d144a292cf137918a60e781d307cf0f9c09383388b531ef42d4461b8f2e5d822d4c133039a074cc1344ad839a074c256455784ce23f413387ff13e912b62568f5e8a3b1d5c5d24513925e1d6a256c1cd03a60b861708f06883707440e696ab29560192133c26708360fe41d881d1039e12b46f582ae895b0ec403281d1039a392a20dc3b100ca07440e68ba884cf0ec4032862b03a2073430e82670dbe1f1c1d8806503a207347a1441780260744a3e43d9aa460e420c4c01300f206220dcc0130b4a05440a48189a5ce05e203bd545265100961da80648027004c318952880370ec403281b91269004e009801b00ee147448b40138036009400980770c5a18c430d87bb299e1bdc3cb87b70776240447d942f30ee23ccc6088e48037006c012c18911bd006e0c48077004a006c1ec85dd26161ef4a9381ad0bb204aa1ecc3d9123a245c2c784ad082e242420d80e5121e222498286c70a25106e2c78013120248944458bab19522ffc47298ed11e5105e03b84170836178ca4b44ad922e2474482897511121a1c98284ad2bf61b04a1c85138026240420b92990eae5b5a256c917123a004c480890512ea22249828687082e2424256890f25321d5c1d59634895b04342ab43d98b42241448e891712ea222434385972871062e1518390804351740e140138762004c01280210c36006c0c584ad2b8e0ecc95283d8895b0ec403280130c364a94725418b876218a430d86e503161b7a0c4c61b095a0ec40098189254a105caf683610c5a1d94289936d2911144e1d88065002618a401280210c36006c3e386df07b20eccab244adb0a2186c31684172bda06243b295db004a0b6c00984ad137e26d44dd88bf07561d7c944879120323fe4c2489b1076a4a92256ca1911ca18b4318861b095a4b3c4cd89ca895b186c31684172bda18c496784ad1336276a256c3ab067a584408885d50ebe11221bac3ab262d06260d381b7031106e6202952a8313576c0dc84172bda062430d862d0eca009416d85a5002618c4010801b2c2204fc3c289890f765c7c4a1853f26523bb2153d63100c9062630d862d082e57b43b280772bb6009416d841b0c52178c8fc84cb0a261b7c0c4828d2c2204fc4c44189942218a430d81b90bc647e403b841b082e132c28986df09f212ac31695ed0eca576c01282db0c6216a41dd84ad06ea58441538111027e0a7c1d5817f1e9a05540c4833d1d2a45c48bc80370f69062600980250042006c4df8957031226ea2d4c0770e1e5ae43dc43d99ca201921c8d04b05270a4c032437593ee257c4da89f32bc6272a1a9c75f03650a564ef85f2831701dc28992fc82f763fc7f040d9852a099c032c35300ca062c0db836101b20dd42f098bf0f7e553a06cc39106a601940c5836102f60ecc0db80d925124c7ca4595f70f7e528a1c8c35300ca062c0db816a86a705ec1f593f501b20e441ba922511121a1c3af9731083a4c140bd839d0f420fac1dc816706a6062c1ec81b527aa05ac5f98cdf2e2a52b45f843d986a629a40bd83eb0772062c1ec816b07220dd43a58a4087230fac0bd83b903160f7c3cb81672bda105cb24942d30b24cb21a9c0d9067a) (q (ReplayFast.packedGroup 6 0x4c5ac45178026145a4d4c0132545026e009809a82db004c0b645df8026177a2acc0130ab1266e00992ac81cf004c073499380264d5a06fc01301bd264600993a6931f004cbde40cf8026033a4c6c01328c9260e0098c0292fb004ca0646bf80261afa4bbc01325a925c60098ce492df004c9c7496b802648c20f4c01303d125a60099468886f004c21b495f802663ca4aec0132b11255e009924a92ab004ca5e495180264f82368c0130da125360099470928b004cc58494380264cb24a0c013178104be009812e927b004cc37493b80264dca49bc013150505be009816e9267004cc2b492f802654fa496c0132f6d24ae009970e9253004cbe5492780262fba492c0132631248e0099428923f004ca7a48638026218a48ec0132929233600988cc9227004ca0947a980261ea20d1c01303452416009943c9187004c46146f580261bd247dc013269523be009925491ab004c94846338026490a1aec01324990a060098632804f004c01341c186c2004c0e0814900f257c41ae83b100ca0064c4c8bef02ee006c3e3893b30160a0441d952a88e311c4a9746b18b0215ec9d5424d849a019219fd00f067e0d241a68afa876b1164350412980261784b9d854907f20064af084c311aa1ac41da8129302a48ccb0281230f5a4d2c95f98e082530fe42f0973b0d6204a447d98b88d634f4c36f412980265784262955512424dbc46a83f90266130c3b087570bc2152400c83b50516562409488ef0b022414339805d27d6490c6368f8b02f21eb4358891703ee244a48bcdf918fa322c2818c92922725a44e082bd177e1fec59e49058b021db433b87ab1f1623ee0b984dc91df004c2a480190e0a4afc338845524863e2c3d682ae825324842a493fb02524afc19a4129802604cc2f08019023e04a409192431f1605e43d587ad29f6070a46ad4930ec249642f080192aa20ed4c0a923302461e24c5c80130a9219b4ac448098032266a358c0130b0648c40c9923e8c5f18bc35882fb1f911ac680583071f75137635884dd1f711ac678c8f1b05c63c4a317d4d51e5518ae32989b68c3f5e5454f461d8c3a338c68582f119f9187630e96c519d1187617182fd1a090f4685782fd240d0f367a683d10799186ea6c922105b60e6a1fcc7bf00260ec4939801b00ca00641fc86072f9e165c35686af0d66187c5d443f9a3460ec400d899d0cae1b7c35786b1076201941fc85e30b9205cc49143f995be098c66643f7a0ae368417182e504b10f4617f82f32a610f36131857086a318dca01433188060d92194c01331761b42140c3b100ca52ac1fb8e3684b33cbc1318e1a80ff004ca3686df0c561ab4a34401b866201fc12c801b06a20f3200dc3b3050223bc1d8801b11aa5aa403286232ce22414506425991de0ec40328331313a09641d883b300360d7c31142598762019447783b30c3618bc165801b065201fc198839d081a0eec12c824306e60f4442188092af109661d8806504ca23ea03fc8ef07620194198989d0026100c1d9828111de0cc400d80190762188c96c967107f2185c12c92a5001e01fc30e43f98502006cb3883b10766100c96c88ef0c3a006c1d883b304b60034952865100ca23bc311840325b20fe4212862f11aa04cc1ae97a305ea14fc13e8eb31d320c3c745490985e6402a482c2652e82099c2a997509203099447d82e52ea123ee13e8e7085030cc400d88ef07660ec4a5388d50cb6003414048f3b21204c4479428187620194472828091e709f46a348ef86625aa482283b30762006c46a96a900ca100c477865b294e0e2400688e504b6223e81d88df05ca223a472c6272bc21d923fbc7f711ca44d4179919c91df100c19896a9200e0cc4b5488ef05fe3c9a477c3312d3d23963fb82ff05ca459a46fce8f04c643b2355c6ab1f5d0cc600d96a906621014200919f07620ecc7d782ff05ca485c1c4916891670ec413e80648663101420083f700360ec403283b3036e2cbc4598341066218ba459c27d1d41223eb9b8f588fef3eb47b582e71ef118761d880650c3a09f42b8474b8ca24a947d797ed0d570b948b44631a83609d4747462f8d922702316c2752c4111c613a84708c4b0bf41838f7880375aa400d461d87620194597810d1419186e36686c918d116a667385c88ad73cfc13e96208aaf100449a44ad84ea11c413b8e5a88e309dc765446f99c243ecb368e9f05e2393a20dc6ab2c36106c2828ab08837586c55642eda7a64aca136c27d1cc5099eb138e78813b00649e780e2803f004c61d801984ce007c04e895d0aae006449b858f04da04344f8859726861d5c55a897684db163cb7f888b175618a4a3a89b2813b007c1338019126e155c136811325da27c42cb93430eae163c55a89c71166186c1dd839d013909b62c781cd03a60cec1a084ad131226cc1ce875730d60eec04ed5d111c1006600c8267003e1694bf0855704da02744e3426d84da17445fe92e912b909b63ab82ec813b23f40b38019036a18bc0e6861d03a626249d487648033007c13383631306155c2e8862f039a073c30e826d13f23084031814100321dd43b28705088a02744f2858d08dd0276049936f08f63cd448640198ba2006404e82ed8ebe59244f8409d86c6260c0e681cf08361dec42a809311f900664fc8363130616940e68011039e189430e801913ca) (ReplayFast.packedGroup 6 0x23ec995493b8eae24ea597d64b121d2ca631b8665042e1a0258fc6b904b52bf632b81c085a30b4401349418cb61dc43b6823f007e1b62441c8831639184e0d789410c252b0e32b8ac293ff27fc39091f695ef0a840f44af581ae262a578c6510e812bb631d84610cc25de2574c63b08ca500a56acd83200e390c11a8227207240aca7f8fd8947b3a4c71882f31da502d612780b4929341841318e5690e34bbcb9844f78b2e62e21d3c3a70f822b521fec3a715aa1f0451e43a7874e2c7c1fe83ad074613da1fec94915d22c4c1fe8b371073165cba4934289ef0a9c58943fd95d22c4c15383fd026e13dc5748b13040621c227bc3fd026e13dc2f08b3710720a9ca0f8b12907320e427b85e1166e178c1fe813710e32cbc5774839874e0eac58f44f7874e2c7c27b83ad074620e458944f787fa04dc43884f7166e507cb828b1289ef0e9c4388b1f07fa04dc9b78b290b1a5bfc443883f09ee20e4589815b077e1e444d396dd0ff513de1d38b1f10e20ff409b936f1652163445a89c10b2e29d41f284f7126921c61d383fd026e2bb4b688b2f202a534c5778b370b2e29d47e2887107fa04dc1d3901515de2cdca6989492e92410a577d2250ebe5c5a576c83916262ba61fe8137074e2c7c3c887fb117e1d5c5d28b3687fb1ffc51e43a78f9204dc2e883cb16260e9c57489c117fa1d5c3af87bf25962cda1d3cae913820ec41d383c315da006cb688b2f07f92bb651e85e315d227041e1836703761efc165961307ea4532574ccaf14792b9e62c8c7315e62c4a12ec25d25b1283612e8a0c8e9709743a54ac384ba37ea194c25d310501fe12e807e80cb0ca403243d984ba0f62176c25d05d926a64d48064894f129c0324abf84ba4e222efc5df00c913de12e84f694eb097453a499b933601921e4c3c900c90ec61d8806495730974a4c4aada82e0192541c25d28d925f64be806494f30974adf4a7184ba49ca3e1c7c300c929aeb78806492bb2574032486184ba2182504ca0900c929a612e927c949f09749e24a41ac060192515c25d1e9d288e12e962e816309740584a2184ba407250fc25d26a104ee12e813a94330974b56462384ba188a508c25d31cd1b46368806493ef097494a455b84ba156a4fac25d2565078e12e81e282df05bc03249f384ba4cc24f8d66b00c927b612e94a68c0f0974303493f9662019248ed6e900c920e6b2080648fb32474032479b84ba5702372c25d2a451b8e12e927a8dbf097493a438984ba0e2236dc25d25711b4e3698064851b0a3403241db83b6019236cc25d25490a2e145806485130a240324287850e0192128c25100c9093e127806483c309740f041e584ba079236bc6d900c919a612e86e484b7097412d4297852e01922c5c6db00c907760ee806487af1b5c032428f851e01920e0c25d0dbd04de55f8137038232bc4e04395876201941d7805883832afc09b8a2103822ce41ca83b3003631d41858cb913ce1efc1dcc3d312a90e5609b83b100ca0ebc09b87bf00b1075e2c5810d119504de09b806519260eac0eb89c1067a0e54b188c750f220b2c1dc8ba32eae2ce49f483f30b2e212c4269343107e4c143ab893e8773075c4e0813700ca58c49678c7486ef1df49a141d7826e01940eb8a2106ce0ddc5d19757024e2ce49f483a98bc20f942cb95dd268619644a8876113210dde1f2879119260eac51083bf02b65d1459c811f24ce4b441648377107e23244bf8c99125e32e21cac13700ca324c1de81d7ac6231d209bc1371926075c1d4834b0692597c59c41d784ba075c09b83b902ce0e545d143a984ba075c09b83b902ce4cc4813870b14422afc1d48b3902264bb465c859700250ea612e926706b606d45da98991f75075e1d48ba3026e09746498a2103ae2ce4ba2834b18ea059c1eb879b0cd20d6428b86071d0119a6ba58c92875304dc0b08395a3ce2afa09bc13717461f0455f41379382097451081d7167204dc1dc816728f232e4af9859700260e6209bcc9316720d1409b920118e904de59c8c93056e059c1a283c1143e288c3cb83df072a0b241d48345022e0f04425884f24ba20f45d5975327320c6418e815902ae19a402685692b2204dc3ec813883af2afc64981b5283a5d2a0a5c8390032169455081b50296178449e92371015052e41c834330a2324c55081b50ba232443af814b02d64f544e0816717fa31620a5c83919221d7c1a198511926174455081b5190e06cc63f809302a627045fe8c590b4a5074a11814b2dc62f643b8877b00ca1b8ca70990703ae03dc85b4839836e522408e8361036e05240bb801900360fe42f181790b8a320c3194343aeae0c261048b850382294a104c209034e06d45294209aeae0824a0e8a5284135d5c5a5816b12e608245d085e12c9258fc4a187710ec20e6416c84dc84130eac4e083430ebe27b45bc97e5077a25fc46488cf107a20e418c8209061127b6b1882b700c9279613d8ec485d70bac70f49db84f6390a4ebc27904c239c24dfc9bf139709e41308d30937f09e41308e730262387a4decd471d7a39bc55c8ec89377389c70e8d29157238aa4d8c9b104f209ec75c8ecb0aa638b24dace69136a4e8c1318f510aa643fa4dac2792c8926ce317923309b918463ea861093634e8c13e8f89236a154c8e84269880a09a24d7c6b9050126ae46683368027)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6241ee813702b60efc28f843901fa03d428a80c509ca2cb4382960f022259f221cc1330ade147c2cb83dd003203f49d495df0c6610d421c85348adf540428fc5970a92051c6cf85e10b2e48dc00c863302f1111e3dd8b5287bb631c0a3c189021e051c0999745160506260a3813307ba2a140a383dd0266062409b81b5283a5b1a0c4c1b503125924223852b2e4a536c4c14447828e0f7409981892c9231243af814707ba04cc0c496491892310c2e981b5088e21eca6d963c888f233c087839d29e506261ee810f028e0064099839d0eae1a2438381b5088e05040498079010a24bc0c48927187a31242e58c4326aa337a223c3dd021e056c1df81470bd204cc0da86f501fa5c943c894db188630f428f85d7188e111c2b746f5826604dc344814707ba04cc1b196c68d130f740a381330dea1db43448a85036a6094a6e96c9177d1a2637a864d0b4a00643448707036a05445c980850c425b843b2470782660f740a38a848d131bd43b6864d00321a2459846f587ba051c0998a850e0e04cc37a813707ba051c04896c68e0f0f740a38133079e2a1237ac5a5258d0f761f283dc8de70944489456186b6047c5ab43dd87ba047c1ad833703e60fac099816b036a326228bc39d2d31043e2b08517021e009408f85a506b662140a786f507ee36841bd83ef0de50cd6be883348deb00fc55e86d88ac3145c0a387970e0e145c15d80248a2f043c2b098bd0032051c08785170ac21bd40da8c2d117e1e2ca0e8bb7057a1c1e44089c08deb06d45d14561821e051c2b0926714f5158652c810f028e29ec1ee82bd1529145e099810f028e30bc0b58133021e06d4549410f828e043c2b0878f004a21d437a83bb0a2e1e5c5ac82bb1381145e3c7887506961f3401280190ba2568403182b705765b9c9ac87bb0e0e2fa428b81f306b22504bb448758f9a00940a38b0126b21eec15d83fc8f9b00943c78147244a222498287cd273e48d23e6c78f004a4894444930515e65f5cb8e83fc8f1f04cc01287cd0f1d202615d81368f9b0aecb8e81368f1f051c0998b030f9a31223c6c2e505f64524bee909c8ac3043c5d287630ec22022087c39d0ac222d4087878d0f1e0ff458586c70a165eac44493052a3a21d4b1a478f8dea163c0a38019073a1e3c46089c10b2e57849a187570cb21d84470878b125523061dd814700320af43638c2b178e0ea41ac859702465a0c212478faf4e2224982839d0a3a1e823c6c10f116a0fac2b08147073a2b9c4ef86c515e61bd4a778c2d00be0eec44388890d8e21bc98288eb0f420af42d6878b0eae2f2c635927f25d6317a362c39d16162c3c2aac6c715dd043e45a8561028e0e742558bb115f20ff449885d112762c3c2c39225117e2bbc944875f110e22242d6878b0f1e1e34362810f10de1a1c81385550dd21c3c20e8b0d29be585446084d892772ec40a38af90b2e178c00c83e50f8624ec8134bb1916a0fac2b0814700321bd41dd8bb113822b9c3e189e72f5a1d844954bb18696163c37a8af307d6534c0a385d12b42018c15e83bb00322ec4616890f17960d64b8697690246076c34b87d8976300641ce97ad0eae23843c583bb1627250c3dc48b58ac204cc1ce8b11026e044c1a5935d18e222d4bff83f30b5616c442696c1260a1b1c5e087a2916b04cc089935d18e2178409b8147185e00641dd8597116a1ee449dc943204122d60998793057a4de45e647c38f2a1e4c00c89e70ab22544bd6456187d6534cc6385608deb0e742c78113069652322b0c7bb028e0fac0998c2f15f215845798c2c8bb71eec2b0c01926561e4c37a85b90266165ca2092c711f61bdc1b281f70d7e1f0c60a844d08a21d14145828d0ac214da0a3c147073a176c19e81170782006445a8b3b07e616142b485ab109620f418e82c91275051e60b85db028e009419e811707820e74bb89317167616ac224875717622c4cb248c729763051c60b85db004a045c19e839d07822cec2d59771262e055445a83f3109611243ab8851269a17cc27c925d2ea603142c68bb117da4aec5da4bedaad259bc62f4bb1890628ba2edd2cf0bb6051c012833d022e0c341f5801902662c449768c710b2e2ec45f681370f765eec99598a90ec223ec37a86f7317630543a2836505160a340fb85618ac208f25f6c133028e00942ed8b11067a045c9768c7107820e74bff85ab2d8211243638bc18eae5eb46334bb18266051c0128a928bb70cf408b83c126d2051c012833d022e0f04099839d167616ac22487570ebe176a5d1d6490bc206e4b11877112861ec20a3cba317da2f040b39569036a16945d8833d022e0f04186839d273e4e741ef95f3304a5d0c7ff8cd9028e0ba459d83f3262e1dec6bd8fd10b56214480f934d042e17cc5f4850517c92fb65f68ba317620cf408b830d07d60e7445a85d1057611242c283a70eae5eea5f6cbb1073a5dc25e0c3eb29a52ed6bb88b0e927724ec2244ba397620aec5d1839d067a045c1e0977126d228bc9cf83fc97470aec15b8bb1067a045c1e083eb1746299c1b194d307be5b0c7ff820315652ec61f594d302660aec9cf813697470fac5ad4b5d8b2e230c9a14b5b93e622025acc7bb0f652d5e2d2814e96ab0064145977f0da12d4e37f89332a29231e2c788c6969f093cbce4b3991ca096a59bc6df09a1251638089449663) (q (ReplayFast.packedGroup 6 0x28fc1a4935b2dfa290a2f4c5df09fa063408783a709f21b041ce8a4d004a1a5c3c8979b11a24d34bd39757146d177e27d84ab074e082427c8133076215bc9bf841b074e0ec44f7856e89f70e9c0c681330bbe0ec42b78aa909f6061455b45df821e13e427e8507154a5414524418d874e04cc1d885df031a4c4c54f418d8bbe0ec40998209074e1b0454f83b10266111c27c84fd0b9e2a6c91c942b018a126c1d8938b148e00641ce802515121e44bcd88c924ba50d40c6854114fa26a448745df876204cc10483a7088e1b5c54c444789ea111c30f44f5953e142c5504447888e13cca5b8f35190d13ce2ef8aa0888f04dc64294b70bbd0e9e104813307620e9c22384f3190a1b5cbc78917076204cc012936f139a315c64794af163913ce1d38447041213e409983b1021e009457a8b9516ee1b5cbc787910dea4dbc4e68b9f13722b4a223c3a7041213e409983b10956111c08784f3026e142457a84f902661f34b3c8b8c89e7111c08783a7041213e414586c1003204cc1ce802515ea2ddc2eb879109e61e94469885309ea03e407e80d102e606d4569834b295e0fcc9ad8b9f07762da421a928b29f62d544668751020913d600c8af5021e04cc1ce95b1012a02240498b490c662b4c1a494af173e4ea407698f907e513ce27c83b104120e9c223810f15ea12ac0998b8d09f617a406d84f309ea03ec07c85b70af204cc0128af5036a2ddc5699323295e2e7a223c3a702660ec434c8cf518fa142409b8019088d1a661d3820909f204cc1d88699026e13fcb3c8c8a8d33082427c8698874f082427c83b115ea0e9c38385070a1613f427c8841021e2e3cb3c8b9c9083141c28584f92cc259e463f4707874e141c27e84f915ea009410486c102660ec43838841110633d434cc6990f761d12441c0db245203ec07c8c4f036a018c3c88a1b162921065bf922916f51c1e57a839d021e1c1c2c7978b15ea1a5c9148b6e8e0f1c1c0da8b508e0f03ec07e80db1712024c56743a789f22bd401286c1073a0e9c36b870716e21e44bcd88d1269a5e9c56681b529b603ec5c380db0a022e42383c3a70dae0094360839d0762043c62887910ba25e6c468934d29de2c5c0da94db20d24c1c63b43a789f22bd401286c1073a0ec4420870701f606d41d3858f1106043cbc58c5891070e74bc58b788e0f00941d880db0dea1c1c5c28b9726de273497b47078762036c37a8133073a043c383936f15de3242420c4f915ea0094104828b0d820ec428685051106036c37a8841021e1e3c629936f139a3224a578b189083141427c8af5004a0ec4420869726de27345cc94af159d220e57a839d01f60acc0da83bb110623bc08792df159d23be6298b190b1e5e2a441d78d24722c845c3987718b5218e524850d14a51ac655381c28d2f2dcc57a8a8e8d1315242cb892112d5108609985df021e15bc2828a4c84131ab427c828b003204cc1d8870f0e021c2c34b87af0f561a2499495530a9a0824b1689310f821bd42f189cd10c6249c0b984c9227a23bc07c84930d621084154877b066e24ec15e8882927704cc5a4810f17ad23be2d08095011201f407688ef055a1dc43b6875126c656b2493c01901f603f454e804f124d218e1d8870f0e021a5c3d787ab0d5a1a24aa9801926520824b1689310f821bd427c85050a9a0a2c360839d0762218c07e8173099210845778be5057a3222431c5e30b42153400c8095011201f443184c9227a009c477876d0ea2123c2c0810491df1d549e188ef01da56f2498c133076200942ef810f125e14144878a8f149a52bc9dc8a36925f009409983b10ade4ee448788c1947622d6a578a928bbf2a7c2828a9a84131b0410485e30bbe165c3b090208bbf177c48748758ec24cfa2efc133026e0e7457742098d8200641d880250f821bd42ef820918b2052c6488791076e0e9a104c10f04124bda344c3b109f204cc2c586550ca61a244e8841b012600943e08a0f0f1e043c97b8841b0321f323c7c1330e0e1e3c3e6c5d309fe17a23c7d6610a0a3202383c1372cc2321a34bc7010e1e04cc34b858b0ca6192ca4e89d08d2f1c04387801902660ec42c9939d12be1a5c383878f290a31623c7c1332906141462992cf18691c1e5c18b7f0a0a2e1234bc3b10e1e1c0400c895f0dea2554155939d0b2613e4099810f0e0e1e3c5b4833d0ade1a5c07c8093012a0d923c7c4f90a0a29345b28b7301f2024ca178ace8e0f13e409b89c116f250bc529966f07f91bd60998917021e1bd409b8b8f0a022e7237ac1330dea17a42818b8c8deb14342828b888d2f1c04387828b051a00640998ea121fa02a434b86350b1619544e8918908b227f234bd08b006a164c4aa8cb716560aac8658efb11321fac95746898b16572c4e845e982662e6c0878c8a8ba704cc5ca810f190915be0998a51021e2a7a28fc37f144510e66ae8d8a87d7641c087957887bb0aec529418985fe64420a3d90b200d043e0a3810f02b60efc1ce87910ba221020a3c10f2e8a04cc0c48a3b02660624087815b077e0e741ee8b350ebe17544bf88451192234c164885324ba051c08783bf073a4bfc1f9811106764d221eec3eb021e0d9ca69813307ba04dc0c481470032165c21c81730a3e2cb449083a90246233434b8b4e8a3f043c0a380192c1e232492e92ff02220ea221cc10f0266) (ReplayFast.packedGroup 6 0x5cf415785130ee20f7cb24851910aa187c23d8141011a14ec2c1854f01cd146649d8519021e2f5498e8bc28a332d1c98e8b3e8a2704cc30985a32c0113c6099967f09be13c41b2848889e3588c81344df81e2070a244d49313121dbc09497ce86732db4a578b80864f04cc5cf94af16ed07f65a38b3f295e2b02052c057051604cc356955330ce195432980a505520aac3098d5301e203bc27894e106725274aa4896d26ea0cc2052d5530ca6195435698672d36015c145828d026607f438785350a761164a4e87af055a0c9c07a896d0afa49bc103817302ea4cdc01c80a509be14646de8d611b8e362c2a98a62864f0254ad641fd8c56554c329969b00ae0a2c146801902660c9c4c486ed03fa144a193d5530ca65a6c00c813313121bb424481fd8f5e07f438782ad0a6a1df429d80f5289a0224193854f004d1bb60b2886c8c57554c32986550d5a619c02b809d05160a3400c8133076218ac0e1817301e600e4022870f0a6a0f9422c94e112da041412380a509be14643768d608a3300e428c8f311c42217c7b445198a320c1c748885f22c51466726907920ea41c405c928331c9137e6ae84df0a320bbc179906721661e9c77444df89be1c1c7978f3d1daa1e9e1b78225287d1c1e1788fa910be38ba315c70f0c551a6628984888c5704cc0da853a8c27582429f45df8cd619bc15745198a32427c179906e8a330c1c8a544df9ec63cdc1788f9280af009428c85df004a02740c6828b051a0ec4b1192f32cfe49649d4862b07ca0b74091801d2c465a6c67d8019131e1ee40b5864b0dd21c3c3178beb06421df4156858300ae0314222861f1276184c26f82948c3f243407788548c272b845e494af17c9177e0128cfb013a0634145828d0d82006409983b10bbe59fcb4d82dd02e605d400b801d001e0f94309898f2cae4cdc32582af05661ee419081f30f161e1c92d957b0b0a070c0788d6b0c3e1a5e11290828c3f0e74700893a8c270f94099861306420d6c15682af0386554c078865309f5184e8d18653136e165c09445df804a1466b3f82d889e30abc9bb955289533cb47e5409d813a12a4278967f004a48b416c44f18952027414681330762177c39b8739004a33ec916981505ae522c00e94d909e22dac15280e90a6e14642d187808a3314641b291a28bbf02740c690370e6a1c44254809d004a0634146922d302a0b5ca6c84f1054a3f042ef83071e8e38a46228f9a8b5316a4856907305e63cea2f4c7712aa9177e76091fb188a436a2d4c69722b60bbc7d044a9813a0a340c684a901d2035c09983e913de14ecb2b8fc11fe60bc481a4519847a00640998537309e168423d896a89530274050c3e92ff50276050828b013a06a41f486c1073a1464577890e831f42bc06ecfa305de457204ec0e901ba540c146818d095227bc06b81330a7655540c7819701420a2c1d881a702ea02742d48f9d0b91027604e80d7026603a429d80dd0d8216fc3c592c50caa194c02285df055e4cdca5945df855208b41b296cb073a1df49a18dcd052912a61458019095217a41f1812706420abc30983d70dee15343a981750bbd184e09985e907c60a2c2548321055e0ab406b8d53031e03740c6828d2aa6194c0128cfb02ea4cdc27d45e9804a17a416c44a98952009416b82d902ea189c3a98185298512a601283e3024e256c050818d0d820064099839d19f605849dc94cd02ea60c4961945d01ba12a42e4875305ba0a04368800f2e1a195432596810a7661142498d6b15de61322efc2af055a063cacd44fba15e481c1838fa2891345b483d83071edd0fee30980d7218d0286bab83e909f6177c012816101ae04cc07480dd0d82028467d8489280205d496184a90b921e2c5588a3b07f6243a244c2d90f265444b3f872b0f71028630f848909f6177c06b813301d214dc0c680a1115a40d2050c61f091213ec2ef816101ae04cc07485372dca0634145828d02ea555404e8045014208b415780af0b521eaca59469785e20c1c7b345a98b9216a468082f11a3d187e27d97cf0bd327bcb3f45df82c217c43e08161004a12240c6813307620fa40c281a50a6e522c54f8a93228e2a1227dc28b09f60fa428cc16100320acc0d282ad0af619cc00944fb8a920ec40b085e125860064c56828b0266035c07480dd095205e4b408f8b0d4a064c36e85970a924d0c3a783d731ee1b42244c18d051a0ec401289ef2eae16840b081330912479c4d18c98891359fc09982d90f820fa40c2853b2aaa0d94a5a86172d9e572c2c0808f013a60c21fdc5d7073a1d7c3d38488874f30bc1fd8b02841304cc62b8b1d18720c2c647418d89f606341d3820909f204cc1d88ab10ade1b5c09b986502660ec42b78ab70a062aa49b783e9125d063627d818d021e0e9c1d885190bbe108452586d714a5177e27d83a70d820e742ef8025151a1e44bcd88d1269a5e9cbab8a348bbf14640c6810f074e13e4360839d0bd2141401285e302c21a5c3c8979b11a24d34bd385df146d17a61d386d70d820e7401285e302c22a543c8979b11a24d34bd383fd0bbf069c0bc451989f2541427d818d021e0e9c104851910c652dc525451989f6063408783a70dae292a27dc18d021e0e9c10484f90d820e7427d85df0a1617a4a15937f0b86294c0128a450f225e6c46888d3269a214cbd38a270a32))) (q (ReplayFast.packedGroup 6 0x1dec3b689890402009467d81190f261eb42ac82d8807b015c2c586d700ca0634146803d004a03747ce876f02525f3c4db874f2aaa046608c824082830bec10e82ef226503762f1898904021e1c67d84c10af603743d683e505a103764c48cfb01ba1d4c2e4811982c605cc4d940dd8032264416c403d8032015c2c583b100ca0634145828d0ee21df4bd6811907ca00f426384c102820abc48c80dc82830c840ff886912b903761f28019055e1eac994870b0e1e633c2e482d30646160c0b0944d045d00f61d8805700ca04641ac83e50ee25eb43be80190b1612ac0c6828b051a16a4190832301ba0ab448693290a9a0b4c16a85830a3213b40718459086200f208cc05700ca1df43b880190b1612ac0c6828b051a04643d593290e161c3cc67854d01ae1324120822d02820d9c0e4422d85520ba4bce822d03ea0114249802702021d32120c4c70845072601c890d04820b2431e921d101a4a4c15283071d82072488c42a59eaa38a405492b48483395c83090a10152072494992688283015c03280190b160464994854d0f561dc4c6780d709921c3c385877d09560634145828d05ae522c2f180170b06172422b84c108b2243401ec03d1cae418485390ad214202a431c8bda807b00f41208f948233015c1d886d700ca1dc4bd6877d00320634145828d02660e6408c82af05621eb41f4822f02820a941c085a909ca03bc63243818bc6035cc16936102f2007407695c8854b00640a086770b062574a458754828315f42a6867712b9046602b83b10dae01941cc85e30efa1dc400c818d051a04cc08c857d0a9a16fc2e08cfb12ba1ee40bc85a903ee0fa41528513028206d426293b3278d046602b80650732178c3be87710032162c08c85810cea49bc4ae88fb045a1d543dc80d7054a5c242e484c90e9a1304249411980ae178c032877d0ee200640c6828d0b06522c43485a912ba13140fb8331154e49e408c8179008a0594ad942c9a3f60c1c7cd40a5aaaa6054100406580ae162c146801900ca131c26082c9014a15343a9859305a3172406bc381297d029602b8065098e13142c583b1051a0a2c0c686d7014a0b241e78565234600644ae8a070ce60ab4386866b0ce6006409988a90b4a168429e80d701a2034c077823d008a08bc1688364879f1d44c0442c98982131c26286991f3a60243a785c902e660a2117c23d045d029602b8065098e13142c5828d014a1a64c04874f0f61029605287530f61029602b80650982131c262858b05160a3400c895d3012468c06e8a0705b2177c1c08383225a1e02032c0570b160634145828d003255348578fa3060e0bbc903915d136e4ef43a8870512ba281c3388675055d015e0c6828d0032015c1eb80a500ca1cac37b872d0ea213ea120c30723d10376190831f055d02761838f2280cb029403287531102015a032c065014a015c1eb828b00320ec43688a072f3e2d540fb97c106ca0b6c2d28101257d0196052805707ae006404e80dd136e1d4403285970da21bdc39a8241302a17840ff940b2645090602b80a501ba00641eb87510dee1b444db837b13e22d5433a82db02021c1206ec057031a0a3406e87390403080479d90ad05fe4202100c2011f420bf47bb420185f60c1c8c740dd851a468a04ec0a500ae0634146809d0e6e1cd403283d1232101961eb8019136e1d442cb8064813b0294164805707ae02740c6828d0032090406e87390e5636fc1e78f9d136e1d443b786d10402605491995e103fe003ca0593ee8403015c00c86d1014a0dec4f88b5504020b6c08096b2879f0a341d887870b2e1a5c012851881bb029406e8056852b1c041cc85f90e521ec206ec3d70f121e0c2cb89b6814b015c14680a50e72524c14a828d00ae029439c982900ae1ce439683d7013a0a2c00c81330762137c15982b101ba144a14ac29500ae029439c872d07ae0274146801902660ec434c8f9d036a1ec43588baf11f50a5602b80a50e720a34c144141828603cc0e140dd92de1ec2052c28d031a555402b80a501ba1dc4380874481bb06341468735215e1cd40c680dc814b0a340c685a880af05040528057031a0a342d487710eee5802117c8550a3105060528057031a0a34aaa40a5acfe015c1468489052a0504052828b07620f3c15982b1045e144a1e7c1410eea0ec43bd829500ae0274146813309be1d6a14ac14130ce192cb3f8057051a04cc14a853f08fe12243bd88e50d310a560a0864b2d362e4c1e781412d360a541b191ea852b050402b828d0032585c3bd84f082830a340998141052a0d8c6538cf90a7d0a560528057013a0634145828d07620a5430f86c52c461ec2362c5e10a9205ccb4092c48c3f0ec4146828b031a027402b80a5052a13c6b3f97cf0d310a560998399052a0acc3dc84df2c450c9e1938ad288f7173481842958d820eec1f284f10ee21df49a1847b021e082414a861f0c575744475461f821e08241fe8afb259e1b1223dc133067211ec5638ad10b474c74569447b873a4c3c193433986722b220a0c0a52cfe015c145828d0762050415982b108f61224289c32506c913c6b3f848888f70294145814105620acc2d2969b02660f9417495ad0b7a51cc0da80f482830294b3f8057013a0a341d884f109120d6c1d8828d00ae59fc0998613013a029427885a309125a6c0c6828b0032) (q (ReplayFast.packedGroup 6 0x13bc65889768f3b1ef43d8478d803224a23a5c213321d122634b84888e331c645764749b0d626aa386c5972bcd1c0e30b88e48c370f8430d4129803204a2376c2130e051b160188ae88933034c24c467f83a2164a33ec0932e4d0bb6176803c8c73187c51544a783a21b1212ec25d050d038607084a68c1b392c14846078c0e00f20e9c9f500790216a55828e80f306d404280790c6605f20d7c1d30ea20a02067d38d25d2046c0d7922313260c7c0bb837b019d156e1328814837f084c0df45038a061f7a14bce51052d00460068011001e2692289c6e30dca133225fcde71c1a1e74703443ba4725084a83440d83b60a5a1f5d57704f23ef21c2c6b30683192c33440ad815a074420b88cd2f0d0c5e50c8288861f09ec75f426d8cae2bc20a3c04b25825d3205bc65b13da00fc0a397f30682621cbed874f04da02dc6b683eb097d02de0f1989f028e621cbee97db04da0e1431380b7067627b401f840d0c0e223c18b837d1f22109418789c10a2608fc14e8516881b09b4c4397db2fba051c05b833b03c6081c4f6803f313e1c4434d823f081a12ac194888f1f2e3e9414d97f91dad10360f1869b0e2209b40a38207313e10347cb8a731f4910360f1869b0e2209b4c4397db0e9e0d0432d97f3040e627c2068a731c4e098c1f58f52881b09b4c4397db0e9e0d0432d97f307d610ea1c2c2071ed63d9437683290e221a6c2558a731ed109b6c4397db0e9e189cbee83410cb65fcc0a380b70676078c10389ed007e627c172855b026209b430388df22a60c5c1c2837d0b921e3421283ef081a12ac4a9915f0a271db43a5440d8676006c0ba814914622bec07a83110536430a136c1e3313e051cc4397dd2fb602dc172855b0262081c388869b04da0ca48af851322a509b60f189ed007e02dc19d869b047e1c44c4f8147310e5f74bed82e50ab61d3c1a08207095618e4131860d062e0e1414e829b04da19fc2068739225a1e222add8870682196cbf9814713da00fcbee97db1b8634cc3a782631b4a0fae1c9840d0b910d0605b833b03c6081c4f6803f0052627c32d85b7079e156c1a086ed06521a6c25584c1047e0fac172867f253637046de8d330cfa098c6e2829d1b4919fe17281310e2212ac31c82630c1a0a6c33f915122ae3bcc2318f8c8cff29ccc398467229d18e67468a731d1118368758a7321d10fae0f189ed007e02dc19d989f06821bb434d823f0b6e156c19484c109561c4410383eb0e8a0a7421d84bf14e63d4c1318e26897f357c1318d2888773d5c1318e2a87d7627c1a087bb0dd90d062db865b313e0f3c0a380b7067627b401f81e3111e1aac4a0876d053a0a6c13682e51f2e3e946b68fab04623b5a136d15f1b86454c8b282311de9072e4e0834107f9051e13680b7067627b401f800d03c628741f5823f0396051a1f5c29d07320c5e38694d284db02dc48087510c71072e3b688b3038f3a4c1728e30828f27b40f1803f016e0cec11f86c1313e04cc0a38149036a069c0ba869b0d3e5e641f541478eda1a6c47986c907f902de0f1820713da00fcc4f8147046a10eca6980ff0ea2071c1be80b70ee2072c13e8ec90e4218dc332990f0cfe012c44f8d391a661f5418b92968397051c0f18227038e1dc405b827d1cdd071e0a38771097d02de0f18147044e09b43b890e3028e1dc44f6826d007e02dc70340ffabc25f6a05bc1c713da0034c4f843b29a60df450e836703c6051c11a826d040e00a402587491f4a3b148af91ed23be0c5c07f841103d6206440f883710b21f3c3f381cb016e01bc306810d08551d264f6800d0cb6627c21d94d306fa28741b3826d03c6081c01f80290bea206441b875b1f2e454c8ee831701fe072c3a48ad502ea60223adc5f5103e1f9c025846500e11ca63658e6e897f09b4383827d097d1c1e74182651d9910ee0a38401080609b4723827d2089051e383843b080a051a386c9ed001a627c32d83b31671051e13681468e0f09b481d843b0cb6534c1be81e3039a26344a0443b84da10ea37bccc704fa3422206d89f0cb61032136d89f0dda09b40ba855b0e9e2202136d89f0cb6103413646edada21b465388a872f9d10362f188e50cd109b60bc989f03c616ec2e286d10726156c1948a7109961ce439681730dda09b4b51840c84db0fd4b34426784ca09b41338e7d0d9634c2368c1e30da20d7c376c16729a51b460b981468d8b19ac4d746398ab61784bed461f8466626a0d5c39f0355138e2718bf88c0b0a8c07d45f9896a000c3f787f311461f748a045df809a41722dfd1f5029d1596c3a889c833b067480645598ab21c7439192148ab3480c38b92048a2f145c38b87211f4e458417291948a2f466c28b82e51f4a1c6c7d54517a2be1c6c8b2451388ca61ca27dc36324b513c6093948a89931e0c6618780874f04cc1d344899b2a088c6c6447fa14611946cb4423921e2a5c20f8a9887af4554744956f21d10f46230863b181d0e0609988c08637043428b42d5873a1812152c2a5147d0b4e22886f485a3568c90e42c9aabe575479542a5821e296a146ccfb1a0e33ac1788d2485171694974422d9b1a358c1838dd4839304cc0dccb1b160e4c7458e418d86361a5c9d68d8c825306d40dc411982660d2c599934081bb243428c406598264f2a02bc03717b900f602b86d30b1606341468065007a) (ReplayFast.packedGroup 6 0x2a441c8419189b6196c3de8077003204cc0c8868d12d2253c1c8419189b6196c3de801900ee04cc9be81e3052618844a7896880ff1d74517407780ee1ef42ce83d32862580203bc7bd0b3a04cc03f8077051e551454896b90f3901de09996b90032064403b87a90b3a1ef4aa287c90ffe136c3ce894307d2164c2cf890f0a660f2c1a5873083230f4c2dc838d0f3901de3de859d07a617fc03b9601098a2a1a03bd30b0f7a16742ff84db067601dcaa287ff00320f4cb0097cf0a42130431087930b92512c0c885930aee115c00587db06c614ce29983cb02260454521457786761ffc2ce8583154e0444299454395922bec9678b068a67243c97683ca80ef1ef4375859d0032153403b407f8f7a1674aa283d300fd136e9f898e300320f4c3de859d0266136c29982350d1a1a541ac894d12d215dc489985b0a9a21a416b8841002e115c15094310a8515de35c86ad01b1150eb0080d88a67614409987bd07a6638c26d8533315e4fc2299c7b724e2410414b44db87a6638c349868b00321ef44a6896905421674290960102660e421e9c1332d7222021e5c3cb14620f4c26d939f13de1eec5178a2703860e8c087901a89b7136c51683fd079628c41e98a3b0a6628bc3c883a32046497499e8a27030a28dc28297ab2b0e224a299c3fd0796140c51844db87fa0f2c51884db145e140e15d82a689b70f2c51883d314760ff4a138a350bc61e441b383e511b622fc48787c313ce1ee4b7b892b0dd2250c51b887530c6141451997ab0b1a221c65a886f0d825ca4b0a43d3879628c43de985b0b3a6034517860309f20e8c51383bf259e28b41f291a68797136c1e58a2f07a60ec446d87bf2f8e598c3d98955146e0ff42dc8a0528822e9a26dc7c9147513662e08d710c65120e3ab875f0905112628e890e882b0d3428141b189b623fc20a88f90f2e06c408784d9089223c408f835b07b65b9c19b829d2bfd10560d884db11fe15dc2a1841502b617942e894350f22221c3eb96ff100a632226dc4d911ae24da26cc4d911fe23740d884db2e8a23e226dc1b109b223fc08781830aee17ac0e188dd02ce2bcc69e890e89b315dc0d888dd0b1e150c20a85d12dfe221ca1a83cb11f1104e990897f165d06c647181b12eae23720d8c1b111fe16d448588e30aee104c20a97a7110e21bc36d891b0a0a136426d86e9018a4c9429988f9285e23c236dc5772f4e2224343888710de16d448584110826105436d80c527ce55744838903276a1d5cb98936f121d1b6e0d888ff0aee238c50988f9285e149c47841b1879623e44718577076216d448581b10f7e237499a858f140a246a2dac18511c515de48a85772d42238a2bbc57711fe245446b98510f7a23749ce88f92c720cec1a294190b2623c22bbc7c9122911262bb833d08922454c2d92cf11f111261e081170ba24c5c2249771121e1d5cb2488dc8aef0ebc1d583b111fd0fde025874a84a7094c2a480f707ee627c2de85b5007a33ccc59828707622254099865d039a17042a685770eca1e1c93f8363044e5f040bc81c3055f633c1f482ae87ef094c2a480f70b8251821fac29907210e263538721037d0bae1f882231785094e1c4803f04a627b4846861f0dee0fd413e8cbf05fe332a129c4590a9a153c2da913919e200f41438adf123a0b74129832905d6190425c8f60871315dc2be849507121a7c4fb43f58dee335c17f8d20871316d42e0817f0aee15f424a865108b215342a4854f123a00f414382dd0eca2b7c12982eb0c820ca4054951a865332fc66582f319890bae66b8d2105e6340a129cd1d19a60bcc67f41a183421acc1d88253076620ec3348657149e0bac20082c885d7068412983b307621acc3348a4f0cae20ec4c4425385d6068435983b10cd2195c329825285d70bac1d8905b07620bac20383ea85d70684359888307610686194808503420ec4b5c838907ee275c1fa82eb076209e41fbc3f5065202140d083b12d720e240bb8e752216439c494840705ca43ca1fac329010a06841d896b9071205dc1fa891904c23894172946287130ec41c496330db50fd613183b086ab00dc39c87350e56098c13c88b722061c6488341a186520ec4042967101ee26d40d0817685f30ec441b835f10da0be417f8e2486530ec41d9832906aa195c05b86e50db2003c1af82dd079b3d3413183cd12023a7a1aac3b106aa4d1c1fa83f7060e28e21fbc3b107ee3cba1fac3b104c60fd41d883551c364d1c1fbc2ff1b42100471b43f584be0ec21aac3b106525f3c2f081d30d5a194c55c83b3003660241aa840107ee4b8c16e800f087d0d562f083b131260fdc1af83f506aa5cfa494c2631ea1249e131827921fd24664eb8e8692030f342b882e51d2123ce1308e7891df39f41308ea891cb338c2e4471989661c6246fc2731ca922de9fb91008cef5e9433b48418efe160c191948a84d309a4042417b908205ea134c26908061f1e3e383f884d30ec413480d88347488c2c081610bc6127c9f587ab116d037ea6c80df0345234e1388e94918357d453248b38d660702454c5790af60182447c6b31107195c334486d9ce6098474a484184f26222408d8a103c2003c408483787b2021240ac4fd27811f7e2c78bad2f4d07ee0fd946703ba0a023e7c3ad054d1f360b098cc8f4f1784461473da99e170c3dd86ff0e7a)))) (q (q (ReplayFast.packedGroup 6 0x4efc08f81c2884f109c44a419f99f605842788583033e60c40ba84ed09d611e423a84cc85fb534c1bf837b285a102401d860c807300e406d86310c4a0bf417d8ed91f5a38bc10c894a8c4b18948ce8e9f2342190c38a46258c8e0c1c3128f7b0e2a388a318c0390cfe18c47279087210a18fc38a467f9cbe42ec85b90a50c821c52318c03905fe386c79c8f3f1e82191438a462d860e18b221cc4391aba371c1838d608bcf4944148457185ea080212fc0a904bd02f617f8e191e2e3c9c79080a9097202f428fc7ef2502216a25bc8ad201512b6266911708965302195c32b2915129e01680311c4d1296015806e885303c415644278d3e4a721ead1871eea0bcc89743d3803204cc34f89132cca129429a4387805602e2194c7f704fa096612c85708517100c39a83f885071cbc32886e70eda0cec194828305150ca6328872f0cd61db40e688690502241435b803d02662e9494e95f90a6a2744171c33b0bce0bfc1738f668517194436c83cd001a2c7a141c7790eda19443c680250eaa129c1e6427784ee2d9c1458b0084ef1584aeb8ad084bf12e402b424787b65b9c3cc84a72d4901ce31b87210cca012c01884651652227c45088a50faa21643f39599084e10a40398115096e4f220e0d52b04be1c1c766827b1d6202dcc4f8ed3048e070475e86d90c321944c038ec91d260b9c750861f044e1ca46a3425f84fa09e413191d3224a02dc90b825f2fda14e212fc27d04f2474cc4f91f3016e485c13191250db2628430c8651300e48348b482e7233e187c1138e072f9a438a123d8a103835fb451e416d8bc2248cb0b8abb1015006e0e0801b02da097c123826584ca5564473941b04fa0b94b10426584ea09dc74e82e30c61097e00d81c104be534c1bf8e4a84bf101472583b30a3e0956527867e848f1dc4a95416d803607040b68e4b00360dfcb4294d282db11c4256941b05e615aa00dc1c102da006c12f989f016e0954123425f838205b412f84050e0d097e0b6801b313e070412a425984b23a441728e9e84b30bfc1798e8484ab0ecc0ba8b3682db02dc0e094d302ce05d401d837d06fe0e1c12c8329285a17241c3837f313e02dc00c825504be633c14e870f17f212ac2668651313e05b44dd826505e63a320b6d89f003204cc079861f313600fc29e816d2f46070a132c9bb2ffa0bcc7448e650d9634ca12fd89f1d963a447178ebb05ca3a7c30f8d4504ce3b1c3658e6d053a0a6c76782311c2d096613e825882db4f3c0b64259a9a6070405b989f00760dfc1be87f70c3e09944fb83d30506097c12c82f30572454c8af90c30d8a370a1e9ce05241647c4be690e105070a74a1642658fee081c11a822704be00cc12c8e05241643843ad91f084bf3e947cb8d6d2f9a3d2212cc03305e6454c8af90c30eb6370a01dd89f016e091c12c973704ca5ff475c8ecb00760bfc81d861f1a82097c73582110eb63b14133c23513ed097e19082271021096605b8247313e39fcba08e1f05e60bfc738903b0c3e09644fb88110642099a12cc235044e099a123c26304fa0f520e0c24729a607040b38175133a2bf456180b704b24b0c194826315bd0966a69837b2859091e20083f883835b4425594d302ce05d414181c1268e1bdc50888610c6a1954b4082470706090412c827504be0c1c70f42598072252412c8e1b1caa39642a98461084e1c9442e8c91114a0adc342425984c63cbc831905f0aa61c946fe8461121e3b7c65280ed0925091e9a3905705e20bcc12c41c1a9a6059c0ba828306fe0704667827506510706a69816702ea0a0c1e9837f13121df41be8133285a0a8c35981c12d02195451083872da209049b085a9227a041457a81a726ca04ec2c0945b122e1bec15d890f269e04da082c01902661bd4249848f028616040e181050112091a1e9c37f0d310a0eb6887190ca62182135d0a904d60a0c1e943d5a2463d64c4f911305fe0bcc87c90ed0c3e36c41ea89f710224474186832131ca42fc42b8665042e1f54acc43d5806e081c11a8227223a1d6c85f40e9803204cc0b080e9033e3d6c29e83d50a7509ae72b8ebf04d639ea3c4c10d07951d7607886a48e632a443d8472b8ee21ecc15087b08e3316f4bf98f9d2f250fde822903f1fba0fdc6c346f795be097c1318cc08db716941b194ca882b322420a8c7a8d7f00643b087630e0a115622a828086170014add40d9839a074406c420380ee080c1858731121d0c2e1858a8911fa20e2185ca7d04060f2c54f830b121e1a2e1d2858f0a3a21ca301d8bb0501080e53e82031512120c54f85d117fa5d5c52342038c0605dc2418a9f034e291c1018a99273e2a7c550945711124c14b3a82a68c07120c54f80250c06069c523939f04062a8454c8a0b2e25180e0128483273e2a84b8988d1269a059c54f93a9121e161c167974309e517ee2fd92ae88a7489447483ca81cf039c22980268bff52c448745e594ba141c53245b5924e23ca2cfc03f316d16761ef96a48aef42e418192168a7345a41798fae8a6743c47ae82f3225114861ad84c889b7178455f43d3a0c209c472b438d910a0852170cc5528f2309a147c2e11ebd06467be86bd0f1101de2ee807702660a5c3de859d0bfe1ffc26d801907a604cc32d81910f120a3c3ce89690b8e1e4c9be82270d7e518429c428f89b61ef432d80770266) (q (ReplayFast.packedGroup 6 0x2e2c9e68b9880cf1eec487810f068615bcb248757021e0e7415d8025148a509c4398a4b0b1a5c2c52440118f760ae400c820b036a05b42d280cf029600443af80670ee20544195863302120b54a118c4f03664f5462842d5a63a13e449294232ecd04262ea875f02662e0c62b8bfd08ad019e0a580110baa1d7c15c94d30032169410580cf004204cc17884fb00ce2e0c62b8bfd1871019e2ea875f0032033c0da839d00ce024c9e680c70d0e21ec44488cf288a53ccbc840c7ae621074b5a40678baa1d7c01e839d018e222498294f300ce2db2063c5870bda51140728c7720da1bd2033c5d50ebe1e8c3d094f30b5a1b1c62789c9138a2f0c628850d0bda19ec83688871112222c7638c5310de1a1c9c98003272e35fca5287ef00d6019c06381090fa5004615c8019041606d40b685a5019e0084099839d191e2e0462a85d10f22004463d85ed110e222441f93050f461d5c1788c372eda0b52008c2b90032082c0da816d18aa1e440998c8f0ba216940678b8129a600f4010839d01264f342b08c89186e5db42828bfd05aa1d5c41f84fb11922f5400895208573006410581b502da16940678021004a059c1eb87bb029611bc0da941d05722f52237c1b52fae23449a6944527aa5d9c9e6878e88af05ac61c43d7804a00642d2820b019e008409987bb026e0f5c27d82b912750f5e09981370d92006410581b502da1dc4341832b0c0e27b40b585652ab1082e1058133153d082e24185d104161eecbca85f311121eec0a585d1073a4c14b8994f308ad082e105830d0405082e10583d711a24d34912846f18665c2c61b446f8ba223449a685f3244a006409985610102023431987bb0296111c2798f350f5617fa1ebc20b0ba200841ce83d705e21d5ca7987a10f76052c3648457804a2a221ebcc332e1630dc4bf8c270f760094beb814a8417080c010839d05e21d5c3dd814b0d8e282c3d04011812619f445d852524de00443e8820a87ab37143d78dba87a7374410e8d8c8357163c0d542f186b6496a171d03d05e63fd214acfed12123c6a145c6cb205909761bf825c85070a0c145916705de3eb2145c30705e23daa141d0b71e7e0bcc83b41898312410a08dc5a5023616fa116c39f25e9079e0108294815f02a41eb40218ef602bc01e80210eda26243fb8259050e3d34054822d03ce00a41eb422d8ef600843b680af13120a1c7a68ba5084e096401e87f7045a0064103869f03b61a3434d886911f60f54141828b07a61c8c17143d581520f5421bc03707af02e43f5929331b90a2e01e80190fee09644348f4d05021a9cab79665051610fc1ea83d705ca3e62195c1b52bdd0bf60da85e1127a166491b81488517190425c86cf251e000a116c64d0ca200843bd8988815f00840578267016e09641e6827d0fee053639a899c815f02bc0108019029a192c39a8a7115061deca6996d10eda18740b385e3086d05363bd814c815f00841d88403051602bc14584030762008405b8328829b0084057c76d08dd00863b680210762100c1d9828b015e0974094c4710c5a239c17f856a815f0084145840530fa0ec2034cb1d021e2b4a01cc64f2509008617e802519f61dec3bc876d015e067c3368021007218bc00c865111f6409a01cc02105fa009467d8779015e067c2c1866d007a1eec3bd876d026619e406b82d7174a005c317825d084e4efc0bc822b0d3e178c15884570c26036c034402185fa0094057819f19f600f43dd877b0ef21db4094814d00420b643a987b907d205cc0ba802519f60b643a985c90c32160c336803d0266070c01c822d0c1a08e414f86a108f203e2116c2d7002e09749df82b10d3e13a422b403985323db4115829080431db43dd82fd004a33ec057819f029a00f40948ba50ef219b43bd801902660cac3c987ad0f2a24b447d968b12261944327874d0c1a5144010803901b614640dc822d04365c0c8428f3320fe422477084b9065b029c02b432b815e409a13bc13318ae52bc647419f82020cac6c987b8829b1de46b88ba52a963df40ba803d0ef604cc3368583274a115c0a680f300720802094ccfb0ef61de43b6819f1efa04a20cfc5612916053a094c77b02ea04a45d287790266552c09e93a5029b5e6429f8570815f0bf40128cfb007a1eec3bd8779026619ac3d787ab015e05340ba81730c1a067c2f382a3053a1c3c99b827703865abc16b948b28124e940a742778ef609dcb4587490c320cb407987fc865b08e4a2c86a084ef33ec3bc82d72916005c2c18457274a51620a6c77b015e1db431740bd829a047ca4540af85fa1eac3d7803d004a1eec3bc876d174a109c05780bd02d3178cbb784d0817b1dec7be87790f760bf4012803d0f5e1eac3b68ba5084e02bc12e81330cf209dc0b4853f00d30bd40348e3f206a400c01b80bc82d35aec0b442778ef63df43bc87bb05fa009401e87af0f561db45d28427015e05240cf825d19f6116434f93bf03ce0c34014847509f211e428c832d037209dcb48900114de38e213bc1330392043c56385a304ed06e6099834d069206e223acba5007a04cc07e9117096e112c20d80bd206902be0cf8f7d19f605d40b992450b9211d405784ed03ce410400684e3095913b612e98de88eb05cc0ba825d0ca219ac67d813326c2133423a86a10a7a08ac214447599f604cc34f84790a4a) (ReplayFast.packedGroup 6 0x50b40c68089004203a400d829d1fa906360448895000e0044099818d004a1e5c1ef80b70dca03a41bf832906622d6c3dc96f70036065415181690d9229a429d841b206506363dd94d3007a001c008893b011222540ca95e103fa146408784f90a1613345e8416d81e20ac2044c7bb0111054626e862f01bf040c9d440898112054401e8291049e29ac003802101be3f0c26e862f13660654c0a800f0ace0f9414e874881bf04cc0448151007a0a441278a6b000e004400c8021073a070c0b9817501be05b407c818d014204dc1fe8195174a163c46c875712860a643dc878b11c106360088021231a27fc19f87af19da0a7499b87fd0e9105b6151829b13fe23640ca40df802204cc00381c30112054401e829104a229ac00c802109f203cc0b6876f031a15243b1876112860a0406f81950a2e60540cf83a8832b2d2c0878bd881bf2364b7d81ff033e0cfc06f418d8266070c07984f90142064c28c829d0372466c34b87211ba105b65d2851903720632044c151007a0a44128824f14d6001c008802102661dc4198877d315e2e943dd80a102da070c0ba80890f5627fc27c80f303261464190828308721c8438b821b2161022600c87b92dee1c2c14e82a3032603e406e86f52c3a022401393c3085e530a0c9c4f901e608ba0b6cba50142588c16485672dee33ec19183210e160a8c2c1815f084214644869395045d057e07a944d01f50546a69816716b6006c0bc89350bc65b420a5c7bb0035050626e812f86fe38da092c75f168d04663998be082130a6c07c40e98dca00ea06fc697091205046b140cfa00a401c71c8fdf2b3e4002063cb1b283e2c1a052c10d021e11ec13b40a3821e0af45604069826601a2050c3fd018e043c97b409da06a02747e0409b807a0a42003c7bb000d023e6db8dd505e6358a003c7c1000d004e8fa80f4800f001c0998011003200840b0801329a600f404781750a4e026c27c80a10af604442bf8581032a02942e480a326c2133425184f303d21a2421886fb02324bb448740a389f2106c17a8419091e010498440a1800e05845fd409b8142001c293801329a60584008802107d260c427880a30136080c1a583ca81470fa40c2803d003204cc3b880a3052216a4127853b0a7a07a42189650814700640ee8227050e0aba04dc57b07d248bc0c28207007a006409987870136076c143812f05660ab4bce8943045214ec90f94331b9e3be48c5918d2ff2461204dc2912aaa08ec1278251053a14f47f7809a8143001c293808f02ea004ca69801100420cc41f498310af60494278878707d248bc0c2803d026625f405087b91fde170c9be85470a765552050c0192b6e250c156828711b224e2047c007014101fe1fe813713824c3c378868b18b1004e01283e10036538a003c7c10026001c0c99622800f028c009819b0242049c0c9857b0266004400c80210f72023c01284f1000e53a4a6840079eb61ee401282a3000e17a42d44007802200840ea859f03b600fc003833f066201fc898917f06de43d2047c7b929a60a8c1cd889d0f0e0d9404784e7019d023e00c8133307e033c074808f0a79033ea69861b14e200ec13540a38026066c0c985810af600443e080a50f72033c27c8019004204cc0d180df05ea028ca8640cf8332064c09993d50835029627c81330b861eac4f984ef007a209420d40a3811e5152033c0c707f9004e1f4818502c204cc033801302124ce49118175014a534c01e8011004213cc0e480a30f7263ac2d0853d13fe031e62c94af1921028e099816100ce534c01e80132672488c0ba8109014a13cc06380190f561724896854f19f6033c29d853d0a8e028a067c7ab0b92153468084cf19aa033c17782e50ee25f6c47240c7826616f42e185830f7213ac3b7877d0b425e6429e929d040102960628133002211142be80a50f7217242b986e9093613cc0e482770b1e0b3c443886f09c25f0c62940a5a9a600f40998011073a1e2c2e187ab088e072413b858f29da380464886c700be209427280c70a79004e099806729a600f40b08019004215242f085970e0a53e41f493432bc2004c3b887630f72170c47d84510cea251ca858677099e106c94f80a48027165c3388012821300440848133026e019c0a58151074e4ebc0aec381121d05461a58133073a0454a3c8c71142e28543c883bd05964d6c425884d109e20f441f930517560c6418e822d0ad21d9c3b485ab02ba057c92988cb0f461e94016804b0d85052eb4b81a907950426b4b8011035203961e5858f2dfe4904a1c40cf8266566c20d8cd51a020bcc68f40c78a7611ccafc4067804a006c2ae40118022043c01080672eae1eec1a185a5021e1d7c06780c701ca052c468810882974d3443e94452e621084431841d0a1d042608797d712fe009452240e58ebe043c1ce922511124c14beb897f2c6a00945b840c78ebe16940da810901ca024c9ba80c730da1a1c27c95cc81cb161c2ea875f0aa203944448687260a5cc4beb897f004a278a072c5ed01ca2e1a084c5e327aa17140b394d3007a133c0b484f9083a306ca2240cf821e04cc52881b5283a0af449d4067aeae043c3dd8343026600640108067036a05b45cf85d1019e04243ab877128462e2caa08889260a5c4c990802516e90426010810f003206d40b684fb057a2d1a067c50d0a0a))) (q (ReplayFast.packedGroup 6 0x25a447d955b11861c3c11c853d0dea109cbcc820309624644087833d16c5022e003808b0c720d8c2d28c0900360d5c2b2949281171694003819101160d8c00387512925022e01e94250032022c31980bd2c4a290401340bd804a00f4a128019011618cc04b80070db60d8c2d280bd05b20b740ba93852f060a4455d940912261aeca584189925a52720bec7b30b7251044a68876803f1ecc3c987b70d6a4ee44bc9381003d05ee1d28c5882d308cc53c415f84fa3aba0a8c2791a81053607a9472825f1cec29e41238e461c848de410ba38e1c6c8e740e9af2e09ec1309122819f5fac47740b18762001c0bd80070762023c1f581a10bc605f4a898165062d023e4e1808f050a276a047c27d1c7502261d8803b0342023c003989f0dca081c0588a71019e0224a3040cf8762001c73482f906aa249a058c03b07624234007800705ba0b6c1e396a50762423401f86e5029a491a047c7512fb6627c543403b84d20ec401d80890342178c003817e8113171c2e085bb071e02c2034c305060e425201dc007052d008605b832904ba00ea008c6050e81001e00384030f8e001c2018405076224d405b812304ba6274097400782660044003808f00d200845648b830b1e5bfc444868703b22e045d28757156a033c5b64021811e033c0348011000e023c09981c30112006401094d301d2315c967810b187105063b08ba481d3534c03480110266001c04781c30112006401080e90216150c17094af2eda61da085c35903e60f94a33970d047e076c07687d881d31eeca69803d00d2004400c8021073a2e943ab89430ba203a4468934d2f5653bc27c89ff07f903a62e887a329e616c43c58b072ed62eca034c00702be043c09980e916ee00840088089011e05443ab8771038601a41a58141173e1d840b4884d260a5b7c2e9839d0f221e8c2d587a1109620fc3b194d302160eec11683e516d1042e087813316ee0d2c1ce81891ee63a5c1bc810b30bd0626087813316ee00641de8b690f8624aa0b4c10f02662ddc1ce935b07e62da41dd968c82bf001c047810f01d200440448133038600840a8875700d2050400c839d0ba2163c0118ab511c20eec5ba878b162501a6087839d00d22b1c2e8879110e653cc45f858d11a22b44565934d11224dbcbd58acf09fa2b320a8c10f174a052c0348ac730722b420a5c10f026605045cf8b75285e2d9c1ac972b0f0d050609994af0ebe4c045bb40e9811e033e0a58024813b31ec0868b14811f023c06780e929a602dc0b3812304ba0272097c18921dd0276c3e809d007e4232074c0cf011e02241038021007a0a1c074812f02a2057c17f9005200e1c8471c81411fbd057e81e90430e42057a0a8cf251e4e3c7c70c8f171e361c840a8415fa0863fa48058e45204a054605483ef292256aa097c0cf011e0a1c010812f02a20bfc71c90051fbe02a43d786ef20110546047828700423c9470c8f1701521ebc3778f28825f03a40478287004240f47f48e4501521ebc377904682470a540918f2b05ca3fe2091c2e705fe3c6206fc0df136d03a604780070112588c01281dd007a033c103801100421eec07498f50ea2636a074d81501d23c9480282e51fe903a6c0a80e903961c847fb82e51e4d03a600c90070e261c8480489430141033e3b8808f019e0a1c04481db03ba00f4119822706760084091812f08b203a40a8872102d2057c7e941698e42057c7f18e3d1afa637495485f482bf1194695865f1aed05467f28e41205202a421b412f811e033c14380890466089c1038021025e3f947208fd71b026374ae290d4825f023c0678287011208cc1138637025e35dc1c48d74825f18dc04780cf050e02241138207025e3f3471a8721028302a4ab6412f8112081c2fa86652b01048e0ed81dd1c8640e47ec8d8315aa53fc22c80e98e1a1102067c08f011208cc113802129a6627c05b8167013a097412b80e9019e195c9ea866881d303a47928f151ab61b2c79040e985c603a41798fdb05163612074cd791f9e1b2c7f840cf9fee3c9c1799042813b61f40bc85e32da24f5c7db408f819e03a4b1180210112023c012812319f600f409987710efa0d645f58ba52916035c310812f0b0605e42f187bb0f720a8c387815f083614ec04e412f800e004401087af0f76159c0504123803208ec0a8862f13660a643418751302a048c0fd40e9819e026a047c08f09b9033e067808f025e534a067c14129a5023e3b882c88113001c00880210266022444a818d01d2534c01e82870f76578405081690f5e1c3c047833b019e13e426682bd0f1d033ea69803d073a0af419c81c92aae09dc2c780a50226315420a89112f0a017a047c8952bc20284a69803d011e033cbee87870b421bd40dc9197057a0ce40e4875f02261052067c0a129a60a1c01e889502665a541998abd0f0e1f448fa802929c21bd40dc918d0a6a12ac0679193044a374a067c0cf30be1c8487b40cf8e423a6a047c287007a2254099833f277e463406781c301e203cc15695b724de002c4b696730a6a1fdc12c8f4d011e12ac015985e82d3159c4ff81c301e20acc1f298af277e145a074c7bb07be0224a1680e9158600f2074c3df285a1c3c0448895000e008407481950dea124cc4d802481d3009409983df285a1c3c044889501d2006c151816914d214ea0cac02507be) (q (ReplayFast.packedGroup 6 0x28400e87570147001c3d980130ba2043c003839d0f161e8c468934d2f4e0ff42f68acb28a6028a063c067021e028400c800702662ddc075801315a652bc0638b9e81d7019c08780a10032001c099801302fa0c9a052c0a70251019e07581730142007401083b10032001c1ce801302ba046c03387b30f6e1e2c151840b0672063c08995090bb21d5c0c4829d2e6a1bd419d83590a32029420a418f800e02843d9878b00420ec400e801302ba019c075803d163607243af8a7709f2209458b40eb814200841d88019000e04cc0098b1d01d609da0b9c30d027b028400387b32a2216e42e3813c82bb028400c800701d705f4063c9430f6d028601083b102ba004c05080eb0412031c01083b102ba004c05080eb04120eec0b98c5530ee0fa419c417382ba004c01083b1014203aca3c811b841230dc6138afb0b0e0c6a075c021076200741dd815d00260284075810f02e60e9c08d8ac515f22c0498e84f90a0a0f2c5828afe82e7043c0ae813302e6063c1f48b9e831f090c1dd815d002605cc0c7839d03ad063e099839d16222cd44bf82cb30aa23220b9c33d07760e7498b83bb02ba046c08780210762007400980a101d6090c1ce8b0f15a20b2c2e88373108620fc1e5934d119206a42f682bd298a2c9457194f100bd046e1ce92de81d704cc1ce813713820ff40e580eb0356273a050c01302ba00740108287007a0ec4003811b02e6066432682a107c65934050417380420a1c003831f00fe60a208dc0070236468a0aec2a1000e5b2c3d885c70f260b642f0813d80420a1c03f8178825300d41684105800e60b43d940dd800e12a49199828803b631c009801d004200f41d880072f72531a00ec02104a20074348810500420a1c0cc401d803a03740108287007a0064003873f0e8e0a8c14e86fd09f2236411d899b00420a1c1d8851902c206942f8857b03390076010828700390376010803d000e0a8439f80191265008601080dc80cb17342c3806481bb0374a694021804204a41c981a10bc610040bc41298042068400c800707f21b541dc41058032001c47685970c050086082813d004204a209ec3b308020d7c3118934820b02dc2ab80b704ca0ecc0038255302903761be8007257901fe00983b1000e524c06e83650d321dd401e8019298e04143b1894300fe1eda082c3b1002604cc00394930d3200f43ba94c7027a070c148872b0e9e093c0b98777004a02843b2964d0cb21c3c14e8193020a063a09ec1750026009400c800725ca257ca2080e502b903760039493007a0a4406e8325053a1eda06ec3b1002604cc012800729261a643bb8173027a070c1ac803d05221dd400c98c712a217642c9824f0326196408280dc827b00f409e83e6833b001cb0c94928337001c3c04199800e524c4db91a2832b178400394410026066c1138195033200f41d88019000e04cc4af81c307ed066e003803d0c1a08f414e82990f6d06660ee81db046a006449e807f0762176a03fc0070b2e1e041dd8025007a0ec400c8133073a257c4a1964d12d201fca87844d05a506560ee8019000e255209ec127064a069414d860c82370c7c34c40eb8de22702046c9b1121d022e32988b2807314bc294843e803b001c8d140138026001c01c9783023e0d6c9c2801d0116169400c856105fa57b424380412a3e597419a4039803a022c0099815004a227400796730071006e2dc874f26f9004e00e808b0236004c00d877506b60d842d296730016196c0f0803d23ea225419d80072bda56e407f97f30c421d3c102813d02e605d4152932b1a5e00a4006800b007a22540038133073a06544cb8e7709564d8422c80eb19323554487808d014e2bbc3208bda832b001c099859f099a0bd482a413d8eae001c822903f205e57a46c380731fb9046e00d836106b6046c09e81a7028604fc01e8013003a1dd404585a505221cac0ca98ea827b006c1b094d302ce007409e82ed0bc605e400d83610116004c00e813d1f3a1dd41ad8133034e050c3588195a4de2154152411b800e60a2009c01d0026046c01281b502ce4f54ab4868303a604f6003952a82370074045865b03c20092046d1ef21ae035c8f983511bed004e00d8361011600740da94d3007a588c00387b30f620a8415580130c19006e00e801b036a022c1959673000e553a00dc01b0032251200dc08d02360ec400d81488237023400e80070b4a55f43268561011600641ce894d077604f444a811b0b7e27dcaf68581004a1d943109287092213e428c82030ade36b4487413d800e524a046c01d011616940038195027a55f432697f326f61aa40469286832b007404591f5000e067200ec01d0762022c00383610f0627dc8d141919d9a1c84764418da24a1c8489040d7a3e61c848f740bd800e14e200ec007192e022c00e8025017a063413384c8817b064400e80250073001c1bf8ba8803b001c64b808b29a602f416c95e50ea633eca4582d70c321884313801d0a42035c01e808b0b4a079c2c186a1007211f4a9a847902ea12b205ec0bd0323001c34c40bd817a0636003980a817b001c64b808b277e169400c87810ca221a499487b112d21bacb11813f0cd9022e2d2800706c6022c3c1936d029e08dc8d1408b800e1b6c1b185a5003204cc974808b14da05242b0957d288606dc0da817302ea3024557801b007a) (ReplayFast.packedGroup 6 0x37cc0a923302061d4400995e10ee61784c74800f0202258c489822b27da128419b84cf0eba178400e801916ba0ac2090c03d014200740038120820b00f4050801d000e0414090d1291c1a3b4c0129216820b001c08298b52fb9041600381c7020a031e0508007018e35ca082c03d020a046e00386aa820b0074003810505ca00947ae4105803a001c075c02521e102be07280071d4200f48cf8f7f0142375c016801d015e43f205ec01f29a602f206ec0dd04c601fa06ec01d000e03aa05ec0bd003a001c06e80eba1fa0bfc7ae40dd817a028400380dd1bae0bfc6b940dd817a01fc003803d01820bfc012919e818300947d740bd8142007400380e5007a02f46c38feb208a009472340bd81ca00f43ab801d000e030406e832101790376072809b007a1d5c050801d000e03746da8d731a8e381c019985f09561444b3880f681bb039404d80dd040e225410880ea81bb03040ba80e501361d5c00f801d000e037497d800f008603ac08d81050a65046e02580c1061a03943ab801f000e07ac40c87ed021e28f4082d881020903ae01e801d000e43048718f4b1cde097c86b40dd807a1d5c00e800701d6593c25580dd2182438c73790df0c7e1a9c08787212e41037618680dd00960c3401e801d000e046a075c30d007a007400380eb0096037408dc18d25610376025803d000e037440c87ed021e3b343a58ec8821f02a41c340dd809607aa060c0e50136028406b820703b6077411a8227032a030205ec533017a28f405498dd10524a341c380a1000e35cc1798dc8818300f4050801d000e03046da8d731a8e381c019810f30be03dc28840c181d600f400e8007018244947ae818d224218fc01694030d8a11642209114818303ac025803d000e03047668ec9032218fcc4a40c181d6012c01e8007005602a406e84ab021e030490687ef0cca563a06ec0f701b9043e255985e81d700f4050801d000e43046d190e31e9639bc86f863f0d4e1c8401680a9017203743f980f70fba4ada072c01f29a5028e0ca84ab061a028c00140dd807a1d5c050800701ba19140728d471cde3b240c886c481cb00f40508007015200dc05c87ef0fca03ac703920d21c6119486a40dd9bee3af48f98025805602ba00fc025003e02dc04d40c78142001c6eb82e51b91007e0038025003e0e0c1bd87b281475b6c0f8401f803a001c00f40a18146028400e80071d063a8406e803f1efa031c764803d1d9a06440728e6f045259cc3c140e58c6e1a9c1118665071a610a06ec0a10146001c7508e6105f638c2051c0a1000e028c04d803f1efa187c03386bd0c3228f40cd80252b0655ea04dc01d000e026a051c01d000e08cc04dcba901350286050801d000e2ea405140d780260d92051c0a1003a026a050c007007e3df4063803d01421f44b3988950c6a028c06e810f01ae0394258410f815248348f997752406039607980e481d712e406b40dd814200fcb398f7d002641340cd40d78d4e00f400380030fde1fcc94087dd0d9e037406b40e5a08a40fc81786a70e420b3206ec0070e42216c90940a3807e028444a9673018e00f400e8007224a037489491150a3e000a050c03f018e00f47be801d000e081c11982290142028c890912521821c8431b924f1de2013c7f580ed1eba0bfc172912921e203ac07285f9223503ae3a880fe81cb120400993f281bb0074003803f018e00f489284ab096a12e488d95712229031e8468020814708cc05082071efa001c13183b1007a0394051964d018e037439086650e4a480c15f8831105a206c44c92971e220c34077820281bb098c01e80a9000e483435392a6818f098c01e80a9000e043c1f7833d018e4834c6e88271052206c94681eb000202e2063c7210cca479492f82ab1e21028e0728263007a02a411980a1040e3df40038133018e483492786651e22046c12495970c16485405184ab01ba12c407784e70a6e1164340889f110a1f5441a80ea8237209c949881b105a03ae94b833d0581028e07582c1014620c2075c33d1f62085206ec03d07623df4003813309564a7cab88095012e1d1c90183fd069613d2063c0e504c608cc0508229040e3df400380c731ba209c415929310361f7441682c1067a4a5c30480dd2ac50396131803d015208cc05082291efa001c86f90e30e4218dc35380c724c603763538271095612d494f957108b247f40df90dc818f3df400382290cbe47bc86b863731ba209c051c8a30429028600e800721fa098c01e8291233e3df48cc87210142225432f91888143467c31b87210d4e081c11490cb0cca06fc2ad845909564a7cb14407f800e5ce471840678466501a010c0070381007e299826314790076010824d0142007400f981500ce028c090807f00420a1c06e407f80420a1c03f40a380420a1c03f9222803f001c0508067024e60c415187b6803b00740508067003e04cc09b8019000e05f4063401f8142019c01082870762001c051801f2a2201fa063d3b9299a0392051c00700420a1c14680a100ce007401e8133024e4ce4c1882a32c9a1564a2e84790a79019e07580c7027a019c08780a1003a046c0518019000e1d7c0be8ba0823704f405080070f661e4c3db86b901d6031c033801d01460af4087875f02360064003817d024a244c0a5411b8032001c009817d15a103ae063813d00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x445f384d7237e1494297815d17c602cc0a681371bc2173c0dd98130be62f643f1813d11160fbc0d481b510b21b8c5d58b4b07fa46d44b381e303da47420afc0071d56037478180df239e004438e810b237e08ac9c18459091a37844fb87f081f7001c06f91cf0022081c07d871d021646fc8e993830ef612348bb82211bc103ee0038207002203ec9c191c7044a088c6f091772faa27aa07dc00707220a648d580df01ba231407d91d302ba37841128221238e1dec8bb415d800e049207dc0070722037c8e780dd1e0600448df80fb09ae06ec64682b7049a262c63783bf173904864e0846702090426003845901be042c8e38011012a089c0f98de122ee2704082d8730d0a0d1493040df800e041406f90d2820b001c80a8007020a0374781804d024203cc14b83911bc20844084815d0fc21f540f582a123560c44133917682bb001c0828121052e3aac0798de10056084406e8f03009a00448ac806f08b2410411a9177029704c47c44109800e048475580f31bc200ac10880dd1e060e4414b8105002204f48ac8459208208d48bb8999000e042209ec7e30fda5042090c007020a037409080f8820b001c0828390823b04cc1614105800e405400391c7020a378406e8f030f961f54416821301e646fc75582970dda1c941618dfd236a19740b4917702130fbc15091aa820b001c06e8f030f96207c3f388190fda084c75582970056029cc0997cd08b246d494f80bb895602ea06ec00702960372075c2110096205a06ec007023203b46f08eab00560e448df80dd236a118c08240dd800e04640768de11d5600ac1c880dd08b2041206ec007072203ac003811907220a5c94f84ab1d5603b46f091bf01ba1c740158211313e04f2082c29b0546434c8e78211028d03ae15191ce802304140758109002104160038105236a03ac6f0811d23a6471c39991cf04623c0c0a5c0f1202904160758011020a042600381090721041600381050a620572075c00701d60496079901481d7001c075874102433df414b40eb800e037c008c007020a434c0928de1002246d4a9d91c7042619940758711052e1b8cab381208023001c869814b000e471c0928de102be3c0c07680ef00220e420afc63b0e2228920a5c007052e001c86981251efa378209ed56b05860014b838830824b084400380eb020a04f40928459029646d40aed29f052d052e00387110d8a118c8e3811d237d04f60038031005e04f2092c007009603ac38880710fd2221409291c70d8a486409ed1b5112a4252092c007028e049208cc007202903ae0038297000e1c44075813d1bc2052c8e38119044e04cc869414b800e04f46f083911d56081c082869d04564a7c86991b5023a46fc07c8463054643548e793030fc10476003873b23a50466003813d1bc20e440828679047e0a6c78180f90a62474c94f8119023904f60038eab020a025411b929f238e46d4003901501da03cc7818dfd237d03ae003871101d63784114823721a6471c92781219e0603b480a40eb800e07742068207020a1c4409e82c71062228c09091c701d6474a090c1210d0904f60038eab03ba1034082813d22ee08d411391c721a60484a7f413d800e077410387110696474c07591c7024261ca099c007238e1b14c4f91b4824b473c39791d28243001c22c8465087e46d208ed1b50462473a082c007020a0a5a08dc0070f9904160038105155a5182082d89f2e45040e003821101b904063f187ed000503ae00382070e221cbc11a822b239e45dc869899f00960cf495840e5841e0c4442440df853a0e4206ec29b21a5035e14e90d2818f001c0af91d08183001c1d5875f238502f600382970e6a416a057c007015e54ca05bc00720b502be13982791cad028e00c82808143179452f409b800e404a03fc1f5115101ce08e8d71029d00f620380b0804b001c14b402184b6003436c401d800e261a00dc789121d004e34b83d2800f026c00983b10042004c1d880b70036004c1d8801d000e00941319128804b004c06e83b08037026c00983b100360086010835f0dc9006e00d800700fe3b4a00dc09b002602dc1d840138142007400380e5007a006c05780131c0e4494871810f0422012c3f787eb10364a4c66881ee802702bc00d80bd0026039404d8121003a001c03988950182009486090d70eea02a4b7790de804b039404d801b015e02f40098073112a0304090833b04221dd401240738676081c11a80a30182007400380252182437c86b80a92ddd009600e8007004a44540399120818300f4050801d000e36d46b985110066617a051c23503b6048432d80a1003a001c0518db51ae6368c70186a7006618dc390985f037e12ac13740a3846a007400380a3004a4482051c121003a001c31b87210146009486040a3805608d40ed80a12806116494f80a3181502be00d80e5013600f4009833b017a028400e80071a8e3a0c7668e6f0d4e0844057823503223b2431b866500e606fc2ad8df31d7902be072809b000e02846a3801b1cde084401e8ecd017a004c090833b112a1dd475e80731d91006e009809b044e035c05e80e50242001c00d9746803f644c0874013803e534c04d803d015e00740038013038e046c06380c105ca03aa060c0c7007a007400380c11eb9004e05e80af020a0484328803d003e00640038133136e) (q (ReplayFast.packedGroup 6 0x29c02698a50f95013eb49809915ed00e60038297000e378400883cb0052474c7c4926d026217848bb890f01ee46d42a9877123a100a60038001239e0044255802908b2013c2f18eab00061fbc93b881b0fca014c01c909500ea070c0408de11f1a435478182a921a5020600380110186434c3329897000e004465d91772b2256747818197235501d600381cd08b204b403a8de1007e020446a4053809e004402981c30173001c1128223019a3782029c0070022069c14b82250426378406190d2809f001c0278001239e474c8e380290022178c34f872f14ce29943b6933f121e489444688b90e4e13e428293bb14c1013e00391d3238e00443b691d10ef645dc02781c30022120a027c1a7069a0f2a01cc03527c900a600391d30002473c0088029238e1cbc2f182972f3222543b68695253a010c3864029800e00a478180070002062c8e74029800e12ac00091cf1d560e4400187ef10361f2c06b40018072001c0148001009e46fc02980250dd200443a087430f3608ac6f086e31d56511c82991b48073001c02791bf0e3a00a402980250022299c1148227045607cc6f091770242471a014c0070002013c8df8053004a434c38e80290072378444b80b923560fbc8bb8235026502e605c80dc81bf001c1c840dd800e434c02791bf00a63c0c83280a71d5500e600390d30052013c8df871d0002009401f879b0466471c8bb8039235602e406f8f028173001c14f839080730fbc0724029800e009400086e3236a013c8df871d00a61ba40088a670e8209b43cd81e51bc200a423181468003001c000803921a500060038eab009e46fc029871d058620c4417881b0fda56340008005017100e600380fb000e3aac02791bf00a6009437480111e06029c26b85df21a600e46f0871d058644249b34039839a00fc1148038809f001c081917700a60374008810514b60fbc8d58391009e0a64869404f800e040c8bb805301ba00440828a5b23a60424533873b238e013c6f08eab0056009402586c501d646d41a286e325610426003804f1bc23aac0158391020645dc02980dd0022041452d83ef23560aec14c829f21a63c0cba696db255d0416003811901ba013c6f084f900a600943748011020a042411590d31d56225c015871101d6051c8e99437025a11640e1812f0a7e60f4272947a8213001c008810b15421eec39f4105800e040c8bb811901ba013c6f084f900a6009437483ef286e46ac082810b057608ac869974d0096206440f87ed0fce3aac003801128221294781812d0d490416003810322ee0fbc8d584f9023250dc8e980dd009e378402980250022041439d822b21a65d34025881f0fce3aac252812d068a54e40e14105800e040c8bb83ef2356013c11f800707e9040e003804f1bc2014c01286e9020608d4113810b21a65d343ea882d0239040e08c84f91ca6001c029801101ba296c19d8119009e378427c86e914ca040c0e183cb030605842c782cf1126214c1f983bb020a0c342f8810921a65d3440e88472f160f12084c00706420a6c4d0910f14b1041652d8a57077a4c9452c4103800e04640278de11a2204b409f81451f1200b407590d306b64e1a07dc29b0721037600391d3007a45dc05d804f1bc200440a583ca8177001c0db80b123a5013e0038391000e014c01280dd1d560414869866701f6013c7819591014e20643f680ba809f001c008804f020504160038025007e014c37480110452597493284590902471c08591b50c7656544428a0281f7001c06e8eab01f620643f681051e06029c05d4105800e009406e80fb0faa20b48bb803f00a61ba4008804f053e46ac1f782c1021608dcada40fb800e199c8bb80532b3a564c8d5829f1e0503760038025007e1e6c8e3866101ba08cc114917721a6037c78180fb23a222ac44f87d52b3a622a07dc025007e27b206fc007004a1f2c4108885115627b48e840ddb136009205dc007004a02e40018037095655c48da4053800e009406f8de100a645dc11180ba80a7001c01280df1bc2019c003802501ba3c0c06f8de101f61ba40088651238e042c92790d300a6040e65d901481f7081cc4d40df800e0e441038025044a08448e390d30ca219bc14c81e1004a073437482511fde0a0206ec00701ba3784081839081bb009400383910536434c10980ba819b050c8bb403988762982008c007052e001c01c90d3002208441098de101773df48e34011800e0374781804d01be473cac98819103e1fb43f387f901f61c748df8125000e37848df80dd1e06004475580f5014e00acc098e53019a116426a80bb0a6903ee00380dd1e06037c8e79593103e1fe402686672ace3aac05380cd09ae46fc07d8105024a3782082c00701ba3c0c06f91cf0cce04ccab340fb800e037478180df239e0134ac9881f0ff23aac05380cd09ae46fc26a87e700221e6c6f080f5302602fc72995a68073001c06e8f0300223aac05380fb02be042401c8bdf2706471c0828de113d606d480a4105800e00ac23291b5253e1b8c255956a8073001c07d815f07220a648d580dd1e06037c8e780111a1e344c113822b045207cc8bb91c71bc203e44e0823109f20c541898105236a11a422f80430cba00e42ba9759026d042600380fb02be0e4414c814d045604220a6c00701ba037c462845923560e447558f03239e) (ReplayFast.packedGroup 6 0xc44b508b8886230c3c64f98511646177418a8c5d02ce05fa187c31118ba0c3c5c493b115490c461878b8914022a94a7c8c9d295e0fec591430f86263174188830f15490c5601d974518f10c4e01d939f1942140c63c43118076325463c942705c63282187c03b0b1231740ad8c79077e2ecc16c8b2281631cd439b80b085fb119411742fb82ce51aa176d4e5115d06ce17681b2840b0c846ff820485f3437c23290d685eb093c03440b183e202c423180dc85e7225402642f19efa0092177c29d047d0bb618183011f6506ce85e81b3060a3d12173c03b052d0b8e38082692ba50b7639680de8477059c11d42d9836a014a16ac03b067d0b4e1698077177d0b4e169803b17722b641a583ab06ca04ec16a8b3d0352295a16ac03b17725e9c444868703b22ef42e883ab004625ec41c97b285a700ec5dc82d313821eec1d58a57036a025a169c03b17720b4c5db879114ae0a5445f8bbc85a700ec5dc816714ae06d414a93d5177a2eec1d58554818f0eac96f40c380760d9205cc0c701860002045c3ab00b10036045865b001a0782045c06901160092006d89f150e627c05c89ed001a267434181c104b6250414e839881731b4406f4015803200540068242807b17140bf403b807a00ec05c42d18c2e5fba003c0071bb90b3e00393dc859b001c5724123800e048a123c007048d023e003808e819f001c06742cb800e22da164c00722190b1e00385b4858b001c2ce42c3800e50ea160c00708190ae600384be80f3001c03c42b7800e26d2157c00718950aae00389b08553001c6dc42a5800e0f6214bc00724d90a56003845a8527001c3474291800e3dc2147c00707910a360038cc88517001c22e4287800e0e2a142c00712e10a0e00396d884ff001cc304277800e2822138c0071e3909b6003913e84d7001cb05416f800e05ba134c0072d71099e003946084cb001cbbe425f800e336a12ec0072dd50966003829282e3001c0b84257800e583212ac00704fd060600381808487001c46a423b800e0d7211bc007114d08ce0038e66845f001c754422d800e4342114c0072125089e0038eae842f001c8e14215800e46a2109c0072359083e0038ea28417001c8dc4209800e3a92100c0071df907f6003917083f7001c8d241f1800e46ea0f6c0071bb507ae00390fe83d3001c8d941e7800e43320f2c0072361075e0038efe83ab001c8db41d3800e34520e5c007238107260038de2838f001c8ea41bf800e47220ddc0071d5906e600391d6836f001c80b41b3800e42620d2c007211d068e0038d8e8343001c83e419f800e3e0a0cec0071a19066e0038f808333001c6b24197800e44aa0cac0071f09064e0038d168323001c68c417f800e05fa0c7c007072d06360038dd88317001c8de4189800e377a0c1c007239505f6003917482ef001c6f24175800e45ea0b9c007212d05a6003901882bf001c867415d800e3a9a0a6c0071a6d052e0039090828f001c7c34145800e43120a1c0071b3904fe00391728277001c7fe4133800e3c12097c0071e0104960038d1a8243001c709411d800e440208cc0072205042e00390f28213001c6d44105800e353a081c0071ded03ee0038e9481d7001c6e540e9800e45ba072c0071d61037600391c481b3001c8e640d7800e45f2058c0071bcd028600391d8812f001c80d408d84f209f4000403d876200f40b380a1038202c404b81bb000e059cc4f817f25921784bee808c8143001ca3081a08113001c882403d8172001c1d8803b313e00f41d780a103420224846800d27ba286439c83cd14e203fa050c0070142000201dc03d0076026205cc0070729028605080b90db227b452780e901ae0bfcbaa40d7800e234c87940cd80021c8405d40c7800e031c13e8ea6818f0a1418740c384f23afa05dc00704fa3aa205cc0a113da001c74080c705ce09f474340a1800e003400783911d02096c31382dd04fa4e8204cc007051d025e1ff80b0810b001caff408197862d0456e8bd7122e231a03ac007202101a6003808480b3001c02c4053800e05da027c007009e420417b9090809f001c1808caa809b001cbbd94608073001c7a186b30682001c82d86d68053381c906821721c5004600382c4800301dc003829700020ec4c4f8007000202ec0088f892bc2006a000c007202a001c00091cf002200a401c804d148e1c0409d89a30405013600380390052474c00091cf00220aec3d78701235604ec09b834307ba0fbc1e591770ee2268c3be91d113821f7c034801b313e158a01cc0070002473c01c91ab05420e4201cc0070022060c0e1802923a601343dd8038809b004418683c1040500e609d95730576600a014c039000e01348e98001239e00440e180290e5e02e48e34029800e00a400091cf0022013c8df870f0835013e0038001239e00a40089688809b001c01491d30002473c008804d237e1cccb44404d802200e40e1802909f2013417a88c108361a7c761404d800e004401c81c30052474c00091cf0e5e471c02680a1081a10f4b1591b5121e11841e88aa3155257ac37f8aa4809b001c00091cf23a61cbc8e387110022070c09684590dfe013c0268a64809f001c22c812d002255fc026c09730e6378201cc1a7000e004401c8161052e030c869803f0722036475581830002473c0278237238e01341518f02809b))) (q (ReplayFast.packedGroup 6 0x4c141f296af058a104c54a82bd14b1049e2c3858d121e01d42a495ed08ee313204bc16b079601cc1d5834b012e04ec3b88169174a243a039c12700360e3403b839100e616241c94073827e01dc0b783cd0722049c00d838d0766014c0e197ab0b4a221c133925d0b8230341ca811f06b6053c03986332f8a0a120b7c30f040504fec638202824f0ecc1c7812709f201dc1c883d109fa1cf41c1412780ee006c09381c300a5049e1c782e307161b1c03b8127072a0e442eb811f090616941ad814f2f562224435930527fe4c6cb89879f083a0e4c3c595ed02ce5d941ed816f07ad049e18682028037006c1868203003604fc09396a115260e8c18694a1067a5d5c1e588b5121e2e94c0a82910ee2065a093c01b10f2049c1e5413f827e0f840b0942d034e243c2a485e102e24f640c29336834f5d5c229418582c2099a09fd7570796006c1a281150b1e5e9c4458bab02721f7ca1785eb02c206c447b88f513de2a540c283e9151e141409f890f04d21ee43748267151a5fdc23593d1014e0af4966413f974a542c4a183ab27b604fa093d479121e1784b5082e680370b8c00d96a1024e5d5c1e5412793820e541d58a850b1e5e9c15d8889054e1a1c53d81d9089221ca00dd22d035a05842f882370c52069c09383cb0752243c45a801b25110b16b73829d05890fe6225807487ef0c8c36b43118d920c420bcc1c302f10fd659d92f107e50fae2cd807487cf2b5c03a43d187a20e3a1f1c2a300d10f7e324812887bb0d0c02c43d98b5e169c575922685ef2a04087408185ee02048ca42f7837e3e9c182920f0ee24842040c1bf05ee3e9a01dc03b010105ee01d817a85d700ec17542e180760b82101c03b04050f5e01d842287a700ec26f43d1807613d21e6c03b09e50f2601d8984878f00ec4c043c5807627e21dcc03b17ad0ece01d88fc838700ec0e143b180762f421d3c03b19010e7601d8b7c873700ec6194399807632121cbc03b13d10e5601d8a7c872700ec544439180762a7a1c7c03b15310e3601d8a46871700ec550438980762f4a1c3c03b18a50e0e01d8a9a870300ec645437f807631521bec03b16350dee01d8c8e86f300ec5ec437380762d021b7c03b17a90d9601d8b1686c300ec58e435f80762b721aec03b17850d5e01d8c2686ab00ec628435180762c1a1a0c03b18ad0cfe01d89c6867300ec5c1433580762e12199c03b17010cc601d8b6c865700ec648432980763162193c9cb08ca0b1a132c265240d0c96c4f806886471eecc4f80b6863b627c012431b8b424b4a01cc73500710c4e2a48253253905a61d5875f02d1024e049807486230eb40004297892601d20d5d42b00e9054e1578739000d027606f806900f3195c36e407585c601d404e8297171e01e46318153077a27049d78aaa82a7027403b815300ea01e4631831113820cf418981ab07f90c4e04e8075052e2e3c03b81530622270419e807918c6632c4e98ca48623027403b8153052e01d45c7807918c660bc65683fc852f01e403a809d05c6318c1df807702a6269cc3b833b07fa0a5c4e083e504be06d4555429785c601d404e807702a601e4631833d134d01e61718079054e01d464d809d04e35b441d6831080eb0a5c153807504e22dbc3e0807515150a5e15d809c80eb0c4c03a96a102a501d604e8313052e01d4a17975714650c4e14b827114910a5e14b82710f8201d404e942f05b22b2a03ac07504e22d843e0807514fd09c614b80750626027418c827118510c4e04e8503052e027418d8313304a5bb404e82bd17890c4e1898297013a5bb4584431b813a0a5c15d96ed054e2a2a189c2970352027214bc07702a506a61d5977080eb02740d48077052e01d418e8313035201dc14b809d00ea054ca138b8727aa171cb7b4313835201dc14b831b06262b2a18dc03b0352027403b829700ea054c096858f03860c6c18ed74316dd0c6e04e80750746509cbc58b870d8241b20d4c077013a054c18c81a904e3140c04e41a983522c241ad9267151606d413841a983520eec0a9809d2f4e222434381d9057a317c5e2814126f106a604e83ab013a0af45e2835907ca499c0d480e886330efc0ad83a30f22269c811925d107e26b497f4315877e231a14bd22d305e4ebc186809d057a0a5a189c1b514910a5e01d81c314ba268c53f41a986962c2204ec03b00ee054c0d485e118f648944448687013a0764bab8b14835300ec03b809d0626069c0d48296862753dc04ec03b013a2a5a187c2692ded027601d8b7b00ee054c1718c7f0ba202742a485e1052a2c542c794ef11124c141878bb307760c4c627851d15690c4e0b385892e860a0a187c03b00ee054c2d8815b2bb20a9c627409d807601dc0a98c7b25120b6404e4153807631f40a98c610f2e0a9c440880882a72aa401d8c7d0746054c5c6815b077e5d145938295194617543af8bfd108a49ac61e41538f822aa203cc16704cd01d603a8077171901d61718b8f06262d8403a8359057a2d0a03ac03b06262d8417183ab14920c3c5c785050bd6258403a85350956178c03c8acb069604ec07d84df01e60af40818f8d01d501e60da807902a501d609f834b00ea06d456543139492014c0da81bd15962e34bd38345285e224c5b788530f2e0c4c1f983bb16b2140c5c74313a85e1f3c5b743118d9a0002187c30f193e) (q (ReplayFast.packedGroup 6 0x577400e84650062051c11787b5015204cc02b82f70f5e060cbee82c8803b067c0f48201041200b411280490156000c17b813d0fd64a3403787f5106604c4065936b057d002603a817b0df21b042f184ab003a5774004805d07720e8c5e6405d80da0af41b0400980ba01d4aa08887111a22e4004806b044a05a488887b51d6d002692e800907da02049cc83a315b502061d18b3e8013497403a858d0076050c1ae836f07920dcc1c4835f078e00b41b5854110e20f0c08981870eb2032443f81071cf2444405386630ed6002202ec22107e20ee41b7835f0262035200ec07502f61be400e86c10bc612ac23280cf2bba02043b797dd0ee21d3402e812b065e1ee43748727117a4d344ba81a7035a08841f883b8835b3a6c8c0836b05ed069e7ab90eb05ca43da040c4650102447c73e8f57065a3bba040c03108ca020471583051d8d020600187b501521fbc3f592812526020412282490f5e0dac30591e11f1e154c215419d827e2de20c2c26702ce059418b8053024203c40b6984b030905ee1fe806d02f50616133816702ca0c5c0298429024105ee09b83fd16960de418a8bce82d301b4112872707f900762f185c102fd0036090852b003a003401f808f00a606d429280750bc6627c026908d29ce05fc0b3899d13960b1c15b8465019e08d44df837d07422c3a00ec12100a603c40b68525007e07342f181dd03b605fc00e893f0486058c0fa827702e20b5c0bd828900c205a20bdd84b093105d60ba800082f30a644c6406183ea01842c081790d1a50120bcc28111f61d843aa40618d7e0184434845482e32334bd0416f88ca37ba0b6c1210a4a14ac0b8817902de0a2437c817b00a641040b6417b8bc60484292852b02e205e40b786d3039a194414486f9007e076c34682351226014c078817b0f0a22a4121417b8a9a1d443a7823b0482058c1494179824214940b8816f039a178c06f81690b2e545cc7492fb11da1bca0b8c12102f20484295816f02e2131406f805902f6593413482a10f6505ee49f83ab02f505c602684ab02de00fc09080f50a4a06d40ce8075137a000c3f592930fde206c14486570bc605fc49f816302e2076c0c2803f01ea06d432b81cd0b26030a0b8c171039a090c3ed8047040e07bcac2860f2aea44820cec19d001607d43ed419d8cae07342f1817f04d2090c49f816303b60614ba380c2830b1e0c1e7829282e30be46d1416f824214ac0e0899d01110486167803f01f2010c0e685e301a6090a01fc1cd007e099c48f87db039a099c48f95fc819b01a401286df0d66287a05ec0750a5e006a05dc49500e902c60ce854b0e3a074a047c0b1000205bc05e808f00ea04840e080bb04fa1cec17e8208817702c401280bb0bc2165c53a40bb811e02c405e81c1009a01d4000816f030a1db400080bb08ca0332090c08f00ea02f4058800102de02e423180cd84fa0822047c0b1004a02f404780070ca2033434e81e0819b02c404780bd000e00042668170811f02f4058800102de006c2928531019a023c09081718d3e069a090c0010176037c078827d02e20824090823304620a740dd41a7804a078c26d818585562832066c0b1004a06144fb80cc830b02c40128185046a03320c2c0b10002037c34f82ef02e902f618e80b1816201a405e81b12b9e06c403a80b1035a033c0c28465034d06c605e801b0a4a14c4b6841ad835a02c4034869f054906b605e8737016201a400d840914420b4411582b102f303c402940bd816201a4c4f82cf017a02c40bc96d0834f05341318108830b082413181ea82f31cd404440bd800e0c94058c0bd016205e40038655116505e6058899d02f1008632b86b3004105e60bc828d030a1e5c0b38240830b05e435984c7002a096a0bcd6d1016302f400d8185034e14c40bc8075016e4a7c05841a781f20a8c3a24185817a1ce41918006817b1acc510818500ea006c35981a7070a02f434e8512834f192c39b85250dc106160c286b3064628820cbc0dd0e3a06e20c2c6b3016228820bcc4c50e6e1ce429182af00e905d638b8721037d046608c846503d505c610486c5045d05be13e814c82d7010c32e80190886090a0b4c04d253a00920a9c0250ca6053a0a1c37306be591c1dc40db81b6006a07ac0f5003504ee332820d104502c60588152826707240ea8465037d049e0a181e708ca08b208fc1330416060c0e3823102ed001e249800700e9025e298807480e7075425981ba8037025c09d801b05c6270200dc11f012e006c09d8a43024e01cc53d933b24ba221cbd38077150904ee0b4813b024e01cc1a280772c7206a4549413b827605a60b38169121e178403b8127025a006c0bc4169a8f2049a09dc12700e6006c522942f00ee2942093c3cb012e01cc00d81270ba204ec1d5816914862914241833d2a864c6a0b4c073024e04ec1d584830ba2025c03987fb25b629ea09dc12702d20b8c2c4813b054d05a600d807305c6140c529414f804a5a74034413f87465e2a09dc073075a5b4413880010d922aca093c01b30a2294404b8a85022e01cc1e083ab067a120c1fa4083810601d208fc50300e5035e0aa817e812f01dc00d80970386499c00d809703860d6c08f85a500e6049c53283ab09060d240ba80d70b7e1db40d0821d02f9049e03985d10036025c0e1835b023e0b8c09396ff1112) (ReplayFast.packedGroup 6 0x95c13f80e1057a0024064817d043a5dd40d0889503f9032639a82f0815b0eec1f6827f07de03ac05680fb033e042c07082bd04220a2c00481450e760322070cbcb15b62bcc59f40ad8776495c1f783ed01d6024400c80fb01c207cc0cf968b066e042c05687d881c3076cbb440bb83fa03ac0be8465017502461d7808e805b0eac0d280910256022c0708ac705c600b2070c08b01225dc41e08117067a2cec1f985ab10a20b8c9a6800902624aea06dc2e30011024619e80f9034a022c0488587262e523c1dd8ac7116200b2048c08b161e5dc45ba408b81162f341a08091057a035ec63800881230d0407c8c2f16220b8c024408b8682022c61782e300922c4406a836301220522045c9dd24ce2c44045808700f618cc0d28b7702260d049ae825d18e1022e9338b11068204f41ac89dd07560d2c07d80eb033e07ccbb483e50216076c12789aa809301dc0244065817a1802024c02d009253ac2f083c10756035cbff4049805a069403b8b76805b0024a1781a5011600b403185e304d204844ac813716e6141403280c716ea0eec5898ba4805b0694a17802d03522dc2016c00901fa0064363850b0116018c0d2942f0092055c06d80e10e1e02dc0b6806d005a1784090817f167e17140b18ba501ce076c0a9402daf4e2224016841f07565472016d7a7111221ac2e8858f13b22dd401683d90979055ebd381a516e60f04315404980121b1c28580fd2f4e222443581a5285e5fdc0cc8411083a5784032802daf4e221c92e808b0fbe00b44ea8b7507822eccbd4815702b201242fd4137835a036c05b411182460fe403a40fd827a018c0454009834a03e403b8137022217441fe94ef11121a1c00481d90655002603b8009026e04441fe83c50b2e178407e89c1289e0ca4ba4902081fb165c03b813702220ff42c783c501fa0ca4c3d8ab481fb0f942f085492e8657cc0b3886712ae0a0a00dc0fd003505e60bc801a82db05b400d4097812e006a04ac095003501f603e801a8127024c00d41b58a56006a0d8c529003506b628a801a81e303c400d40ef81de006a079c0f30035021e043801a834f06f400d407b80f6006a069c0d300350346068801a81db03b400d41a58f82006a0d1c27507bd00362de800c80430084144419f84c60bda0ced5af01c9043e131810e8333173c40a402b8056129a0c7c459088101d624b8074830b124403a417b885a01d20bcc52500e905b628d807482d311cc03a4095812a01d20b2c69300e905462458074829b121403a407d80fa01d20a3c59500e9050e22780748247168403a4115839e05e2088c077026e002407c83fd15e604dc2e880090222048c031813d054d044600497a7110e497499d811113822784639859704d24d0c4a19026822301dc09b8111068a03e41fe41118036002408883ad027a523cbb8858d01260ff2088c0091006006c08881150bc2048414a83fc82430f0406b8bb2822b0a9c639411187820dd2004c00900ee04da004c33500120eb40884009828e00244e083352f4e50bc444808b16f21a1c031813d123a1784b1b411187460a9c5bc408baf4e163c08a8345276d002600d80091b3204dc19a814307ba0ff4bd388890d0e25cc06381d907762e842f0843508664dbc0a787d106b2495c121400980ea01dc09b80090ba2163404581210a920d0c2f78ba111d20ff2004c075066a00245cb8271054e0cd45cb80750242163404596ff11162eac1a183fd0bd6050c4b9819d0d8205345a5817b069e4e442368111083e0ea45d0414d86b200941a5929f04d500262c683352dfe221c437801b001205340ce86c1004905362f1879702ce5b9c7f385c90dd25c6c5ce41218b1a0cd4b7f8889260a006c0a189730a0e14045cb8b9d20da4d143608655033a1e84c808120828f0ff4184805882870eac19a413d875a023a098c75707e904ae14a801a82470d2cad0408b81160cd2084c189011e0534084828903460a1c514863d05d904260a68189011e042405486ee8167170c2e280b3031d048648296e682371a7c03a41078a5a01d2048c091003503e616c801a81ab06d400d40cb82460002064c29b016f03e400d40ab859609e41308e7a811b0234232808f04e609e4696408d811a09e446f408d841209d40d2405d80ba023a040ce0708ca47ca037c50509fe0e62035c08d13ca08ba02ec27b02a1015e0468eb904f6082201fc25100d100ee16e82b08067396470787cb1c9100c605b888f0381004e0098223210608646ca400d8afa094cb034009801a0024179401d877a0f0c1b940098242131432b800d00a603c40da816d0a56145429284f9007e073460385e3023612ac13381550b8e05940b38163062e061437c8009003a272caee80311b56354469d8d69000600cc3da87eb1bea4a4c3d7949b06d637a2018c9cb006200ec9508d291a7e349c175949b1a6a209c3b892811002351201dcdaf1a9a34c46af82eb014e369c02b87711b6500c60188daf1a9a34c46af80a700ae36ccbee87711b4a369c1b483f1044600ea018c36b06da00c469c8d3f1a4e1ebc05586ef1a8500c601b87b501520f54bee803100ae35bc3d78d66806338243d78df0803b01d4255808f029a04240f6810503321b4c00180370f6a02a43f58133252619cc3d7805729360a040bb87510551002637c80750bc612ac004808f0232)))) (q (q (ReplayFast.packedGroup 6 0xeec03a81a50bc6006407880f3002206b40bc81b101be0acc26082a712aa1c2c99480130f5615342e48a870d821f6c005840f0072018401687870b0a0e9414580552f160ee202ac3bf027e2d2201cc3bb319e1d5c3b8876f074a02ec16482a9051611941f783b910e20dba010c03b003203c40ee81db004207dc0fa88fb016a18cc08a824101bd008601d83bb00ea03c40264011807600e403a801100b608ac02980f100420eec0264021802200e402d8651007606d415380550116008434680fd041d015601d80f1002200e402d822b00ea004c1cf8021009b01541564021807603c4008805b045600e403a80590f5e0ac4010804c80b700443288039007601d40da817900a60ed403680f10cde0ac402ac289009901461b9805b077100460d28039003200ec0da81b1035a05e427c802500d21b04325824d002601540288053015a035407980f1056a0b7c008405bb0ee0d7a008c3bb076a1884009800900220ee419c838106c2570c4328d228023004c1d1805900221eb449582d316920b544014051804a00ec034868d0c96006402a8969022a014202ac0250c9600ec03481b502f22a4414e806d00a31dec11c804181e6014a01cc0390f36024201cc039004900f606c872501b900e63258039116601a201dc2cf00f600ec01e805b0b16006400d8069054602dc142804100aa01f40288705031d00f601e805b80b6133201ec5e30d5a00f450f407b8bc601ec0bf82cf02ce0c8cc4f80cc80f7005c167405b804a627c00d403b836a0b3c1fb832300b5009e3a2803a802f005c011c2690f71005e00b807f003601a40e8807500460104221818f029a03ea00bc07f0082178400d82f500ea008c00c8069002e0934013801300f609bc03e407b8036009436b800900a2010403a807b01060e94021408382f6152403a8023265e0ed203fc075003601a414f80b680471954327802280eb006c14780250caa0b8c0a74061835e1d440ff82fa80b7006c012404381ce1c9438e81be8077594c004401b808601fc44a93ed00b6018403f9547039a010c32e844301ee09bc00d8895062600ec00b80830302038c1e980750145020eaa982b103ea18cc962403b80b6018403f9547039a010c32e844301ee005c137801b112a060401d802701a2025c04a80b6807707d403a803b01c60f4a02dc06100861974221807f01ee09bc0a388950626016c03f865d0086110c13787c501d101d60a1808303ea01d202dd547039a554c962863303ea016c158406181be0734021865d0886005c085889501be034c0e680430cba110c03f80f7002e09bc05b816904a2093c126802703f20b5c0304017802e090a069c07f0cba010c1378443112a0734041824280ff22540b5807b04ce17140b5865d00862254069811721b205e40c7811b00fe295208dc11b0eda1dc4b47411b81be09a43984117898a02da069c0d302d5006e021865d0256035407b818f0035042e0698416820f0f6c00941038476004a07ec4ab02f2000c1da928d040e2652075c18d08ca07ea073c18b0e36072a06bc2a3016d031e15380128187093400940b58a9e16f42e080b5004d02b639b866f0769006e049801a81470344013401b82f2006a045c3a50025021eb26873f001101d603a8297047a051c07b406d8cd60ed2024d6e7002500b619091430c321854102402393fe1d04004401380a6069c0458013244a222434381d901ad00561fc816d0309004e009801501920dfa009c015040e165c07385e101ae04b40118091007e0094b9d8013018630840ff81410145004e00a82070b2e039c01185e12d92004c3b690208047165c2f09237003203ea00ac049002a01ec04380190046090a00ac02d002a008e03b808b01ae172c2f085e300da0eac056802280db012403b808b018e035c1aa8c0506fd00b6024809101d6076c00c817100ee022c016806d01ad03ae0248077011600b406b8b4d00d9031e063808b00cb17740d38064818f00b406b80e100db031c1ab4049809201dc045404981ae031c1ae403d8b6e00f2016c2e301ae012401681a5066100b603b808b005a0024075806d06aa1b1c28580d70b1e0c34b7f888910d6174417088eb0bc2165c2af85ad2d9901b606b858f061a5bfc4458bab067e178c24f81ad0996436432a810305c2494c2cb892102f601b41ae824301a603f2081c041063603ee26c817e81d7035c03b808b005a174419f8009070e141407583550bc603ec1a3880706ba031407e808700f6090a07ec5e3067e0c3406b809104ee0b842cb89e7124205fc0a0824305f6018207dc5e301ae0c3409182e102f6157a075c0770116002401683870a0a035c2c7830d2dfe222443585d10d8e127425d841d01d6048caef82e081d7035c03b808b0b1e00b4b7f888910d6174400483870a0a127436384bb083a11acaf0837e81d3041c1f340e7912a577a063c0ad018d038608d835903e6025411f406587d6019206bc0f906a201dc0168af901ae01dc1a8808b015a0eac07c85eb005a2be407082bd15b60f940f9835931ea03a4c7082ff042503862f5802d15f20eac1f2819a815b069407c8077011602b41dd8019174a09a458940ad8bd600b40568b5f185a2bcc57c40ad815a0d6407080c9857a036a056c3bb015a03240f9842509a6638413640c987da0fbc1dd825f01f603b408180a701e6) (q (ReplayFast.packedGroup 6 0x560138ba4801f013407d808a80170054005804d0115002e0058015004e003c2bb8000801f002c007802700d2001490980d9060642d2005c00f004e00a40058657008a045c0338ec92242484470180a9003d00a6013800f002a00a432b804500b6045c03386a302163b440dc91271c1602a408787eb252601f41254029803602ac132802900820202014c19d003647cc01b819d01be021c14e80350052438c15c804b00e200c4080403582a21e0200ac00f004e1b04084800a801f009c00786c101f603ac05a80fd04ca009403a80190ca208d47be811b04b21dfc02f809f006a01b400a400f804e014490b80a1005a008401d864b0d661abc0074051804e035c01680210076192c35986af00b2003e00c83a50206014418f82db0366003c11a87d081af00041828fae8187195408b801680d71ab402e402780d601343b887750ca6045c01380750ca601ee38180e880d700943b881c1003603fc3a7872b01bd00d6335880e806300c4012801b059a037c1d280c280670434017c05301aa023a002c04d006618f410e8005014a042c0558035005e06ec0ae80750412071440687d50f960a741194035808a01aa017c02f060600ca017c04d006618f410e8005014a0c047174005800a010406b4005809a035c03a8033043a042c09e80db000a00bc232952d101a1f5414e85f51dd500be06b813d008a01ac019810506063562002c04d021600cc10e80d700ea04f406d863d053a00bc6938d4b006a04a4002813a805f18f4a96802f10261f9c03d80710096384206dc6791aae3c2c7878e150616217a06bc0db0066042c055867901ae010c1808f9e81b700cc02280ab01ea075c03583031e1900ce35980db0216013402280ab01de42ac72b90a1053a414401981411dc900ce01980f581da014a077c033021601140798fc7006603cc35980db008a3efc14e803301e6013402280ef1f6a050471940ef808a00cc07980ef1db500ce085804d008a00cc09f807508fe04f414e80f5034e000c26a814308ca352469690591b11050e8278e5520b23b8a09fc10b008a02ac09f4033821601140558033027f035c8554033809a011403a813d027e0a74a9b80331a9236446968d89028300dc67792ae806719e44fd80331c1e3b74be68ee2806745643f087e30faa1fb49578032827f042c8518d971dce397401b82250ad904f60788052826f217c002821e81b71954074407b86e204a2011c6550046045c0d540098012036a01ec03d01b501b603680da80f301ec06d400381b6000c03c40438086036a065c0cb01b5004e0018012816302c406d406b81b6000c0354133832e036a030c0db0006018202ec00300ba036a006c003001a036a037c00300de036a098c31901b5016e06d800300b504b600191448257515c06d405581b6000c02a404d8006013406d41278006486a023c0db0006011a07bc00301ed00ee001803b01b5048697c80da805b036c001802c8057036c001802a8047008c06d40218006008406d411b800659c208cd60f01b5045e06d80032b15011602280da822b531406d410b8e36036a084c72101b503f638b80da81f71b2406d40eb8d8e036a074c0032556036a073c0030761038e0018b2c81bb000c1d340d380062d8a02fc00300bd0346001839c819f000c5ca40cd8006259205fc003073502ee00183988173000c1cb40b58e46036a059c71d01b502be27f80da815b142406d40ab8e4a036a051c71f01b5027628580da8137143406d409780062d12047c00306c902360018acc81170ebc00040898006036c02683108063000c0188088810b03541b04083834e0ce203fc003015602bcaa380b880db1c44036407d86ce022a03dc711076901e638895a4802702cc009406b8e22054a030c711029d0176388809c801b1c44006405b8e2201e202bc2470025015638884f680a30214009404d8e225b42023c71125890116388899c80771c44c334039923a004a016c7112d3500ae38894b480471c4426140218e2259fa00ec797002500460b380128017226c06c40038006014a004c09b0e3606da001c003007603cc00881790012009412a84c50119002601d81b501e6023c00881790012002c262899d064d002e004805d08ca627c02b4009819e26740354003800600ec03a80d5034a03c40798011036a00240bc81b109560074034800b049a004c010802323b60a64015402381161c6c0994021804a0024011867b08ca008414c823d00a20e8c0848132804700ac14c8022805708f442a8051074604cc0c4822f045a02fc09740239bda3ad4784909b014e086c0d140218e3605ba005c03b003a01a4001807501aa0694079801102f206c414e823d10aa0934150801300160e8c028401d800600ec03a80f3002206d40bc801d01be002412680210542022c0ba402181be0934045800a803b00ec0da899d054e022c001803b00ea03cc00881b5001205e4255801d0266042438d802b02321ed4117401d855e1ebc005c0eb0429000e2f1803b01e600440bc84ab0016009403484c10b16000c08a823c800709341dd807501e203cc001829d0045000e00983bb034a006442a82b5003a255499487ab0a9a17241d281270586011400186330fde011c2a2400b877600ec03a80f1009a0eec01080df0cae002a010c03b00ea0a2414e90c90f71002e010803b04ee) (ReplayFast.packedGroup 5 0x1ea004c01101d600740008015022e002200ac01101d60074000864b0cae004c044804100a603c401240138022003c009801100a6003c3c880eb002a01dc1d2800100360dec1db80848037178402a40138f22175c07583a50f4a004c468401580a60044005800f0f22175c00d802124b21b040b0807701aa00743d288c911a249749a6812b06c2020cae180990776005200ec3a5001d006e00783a5002203ac00040158cae00aa007c00f018d004e9a6812a802300440098089018d004e009801107461e44029808901f200540d281a7019e03342c7942f2f12034c36080c9012e07cc1ac82c101c2037c04d930f049e0eec4d5401580260694046401380a6035400a80110262004a00ac15b00220efc1d197fe802701dc0714011801e004405f81a501a2014c0d380d5011e02eca2780c6802300bc03b801101761744a7788890d0e003c09680752bc1004605d85d129de222c5d588890d0e00440098063003a003c09685e10071004e0d2859101a2044c09c8135067602ec04d807f025a013c00d95e080230694068811300ca02ec2e8858f29de222c5d5801100c6025409c834d01cd004603280bb0ba253bc4448687002a007400880b90092004c3848111025a1e9c0b28056803b02ec2e881a501a253bc443925d0226056c0c380c5016d005603280bb02461744a778889260a1a1c0b68013024201d405d85d129de22249828687263604b43ab85628027004400e810700263e2c096400b804e002c1bb8053002a0eac044800b004e0cec3bd801f004603c407980250052195c01581170776047c1f9875f109a017c9828115018d00a600080eb0212017c3af8182804b0a1c0308069004a18d4002822f025e02941144023802a0eac005877b003e001c01380c10316017c0758001000a01ac0214007811213e400380ed0196010c356811700b618d4055822f025e08a406480a4803f00541d58089004e03dc03a81a7003e008c3af818302e6089c05181370002049c0bb402380be03ac04e80ad015e00040118cb2803f03dc0a58217060e065200ac1a5001601dc3bd80270676007c00a80bb01a22e9402f875f26be023c0498091005201d40d280d101761d7c9af8033011e4f8c049806f02220372014c1a501a24a6402f875f26be00cc04793e3012613e414b401580a603ac0d280770676035400a8029013a2bbc98e83af018d005603b801506f603540d2833b002a02742eb80eb06660df42c78034803f069403b833b00a6035400f80eb0bae02b4018801506660dec1be858d006b568465a80630122031a018c35300530ce4b7c8360803f02ec00f934f011d007e0138ba500bd))) (q (ReplayFast.packedGroup 3 0x4643c888c900a6004c008808900ea000c2eb85fd01e617dc0c9812503e203940c882af095e192c2d98155008d000e0098011000603ac00e8001005a02240648019000e192c01d80b1022e1abc359803f002e04cc3dc877907ca0024bd7800b016601ca005c1cb023a07940ae815f015200dc30881de800f0044009800b000603ac00e8001008600f43d7811704be095c32a80068007014c008800301d60074000801501d21acc3578117005a03c40348059001a1de4004d027056208ac1744003802203ac00e8001002a03a408b800901e2002c00d87870af2048cc0e800280370044009808900ea03ac00e8001002a) (q (ReplayFast.packedGroup 2 0x4c00280eb07560002002c0130756001c001800500ca003c009802d0112010c064864b007601e403086b30456002a002c007022e192c0c58657001e07940ae83e303ae029c0048005000e003408e400f80260224061400d8026022412486a300b900260098037011232f2003c003017a0044009800f0746) (ReplayFast.packedGroup 0 0x88003000202b403240018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39603 : (runProg 6 (evenMask 217) (s39603,get4 s39603 0) p39603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h74 h78 h87 h88 h90 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R Z7355 u16 16),(R u1 Z3 1)⟩,⟨(R u87 Z981 87),Z4594,Z7838,(R u87 Z981 87)⟩,⟨Z1663,Z5460,Z1663,Z1663⟩,⟨(R Z2483 u111 111),(R Z6873 u64 64),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z176,Z3733,Z7447,Z176⟩,⟨Z1113,(R Z4841 u8 8),Z1113,Z1113⟩,⟨Z1876,Z5761,Z1876,Z1876⟩,⟨Z2651,(R Z6969 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z446 65),(R Z4012 u8 8),Z7599,(R u65 Z446 65)⟩,⟨(R u26 Z1324 26),Z4996,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2054,Z6510,Z2054,Z2054⟩,⟨(R u127 (R u87 Z2822 87) 127),Z7140,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u78 (R (R Z723 u70 70) u74 74) 78),Z4273,Z7743,(R u78 (R (R Z723 u70 70) u74 74) 78)⟩,⟨Z1498,Z5271,Z1498,Z1498⟩,⟨(R u107 Z2239 107),(R Z6774 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7257 u74 74),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7373 u16 16),(R u65 Z30 65)⟩,⟨(R u24 Z1006 24),Z4694,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1745,Z5494,Z1745,Z1745⟩,⟨(R u113 Z2512 113),(R (R Z6906 u70 70) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z192,Z3794,Z7468,Z192⟩,⟨(R u87 Z1189 87),(R Z4864 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z1924 109),Z5798,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R (R Z7000 u64 64) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z551 107),Z4056,(R Z7626 u64 64),(R u107 Z551 107)⟩,⟨Z1388,Z5021,Z1388,Z1388⟩,⟨Z2086,Z6694,Z2086,Z2086⟩,⟨(R u24 Z2853 24),(R (R Z7181 u16 16) u74 74),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z774 u111 111),Z4340,Z7766,(R Z774 u111 111)⟩,⟨Z1521,Z5299,Z1521,Z1521⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6801,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7281 u74 74),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7392 u16 16),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),(R Z4769 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1781,Z5681,Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R (R Z6927 u16 16) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3855,(R Z7500 u64 64),(R Z272 u14 14)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z4921,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z1972,(R Z6042 u70 70),Z1972,Z1972⟩,⟨Z2734,(R Z7025 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z599,Z4098,Z7701,Z599⟩,⟨(R u26 Z1416 26),Z5198,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6727 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2889 u88 88),(R Z7199 u74 74),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z820,Z4498,Z7784,Z820⟩,⟨Z1578,Z5359,Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z6834,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3298 127),(R Z7301 u16 16),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z7417,Z139⟩,⟨(R u24 Z1097 24),(R Z4792 u8 8),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1849,Z5720,Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z342 87),(R Z3982 u8 8),Z7562,(R u87 Z342 87)⟩,⟨(R u26 Z1308 26),Z4945,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2022,Z6306,Z2022,Z2022⟩,⟨Z2783,Z7072,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4218,Z7724,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 Z1458 124),Z5249,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2204 u74 74),(R Z6753 u74 74),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u124 Z2975 124),(R Z7239 u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z930 u90 90),Z4538,Z7810,(R Z930 u90 90)⟩,⟨(R u127 Z1614 127),Z5391,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6852,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3351,(R Z7323 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z7359 u16 16),(R u1 Z18 1)⟩,⟨(R u24 Z990 24),Z4626,Z7843,(R u24 Z990 24)⟩,⟨(R Z1673 u88 88),Z5467,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2490 49),Z6881,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z3759,Z7451,Z180⟩,⟨Z1128,(R Z4849 u8 8),Z1128,Z1128⟩,⟨Z1880,Z5768,Z1880,Z1880⟩,⟨(R u124 Z2659 124),(R Z6985 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4020 u8 8),Z7603,(R u26 Z469 26)⟩,⟨(R u26 Z1329 26),Z5003,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2061,Z6554,Z2061,Z2061⟩,⟨(R u127 Z2830 127),Z7147,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4292,(R Z7753 u64 64),(R Z747 u16 16)⟩,⟨Z1503,Z5278,Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6779,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7261 u74 74),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z7378 u16 16),Z35⟩,⟨Z1018,(R Z4735 u8 8),Z1018,Z1018⟩,⟨Z1755,Z5654,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z6911 u70 70) u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,Z7475,(R u1 Z200 1)⟩,⟨(R u87 Z1193 87),(R Z4871 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1939,Z5818,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z7004 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4063,(R Z7632 u64 64),(R u107 Z558 107)⟩,⟨Z1397,Z5025,Z1397,Z1397⟩,⟨Z2090,(R (R Z6714 u70 70) u74 74),Z2090,Z2090⟩,⟨Z2867,(R (R Z7185 u16 16) u74 74),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z805 78),Z4350,Z7771,(R u78 Z805 78)⟩,⟨(R u26 Z1530 26),Z5317,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2300 45),Z6809,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7285 u74 74),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R (R Z7397 u16 16) u64 64),(R u1 Z89 1)⟩,⟨(R Z1065 u23 23),(R Z4775 u8 8),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z1801 43),Z5693,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2532 49),(R Z6932 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z318,Z3873,Z7526,Z318⟩,⟨Z1254,Z4927,Z1254,Z1254⟩,⟨Z1986,(R Z6066 u70 70),Z1986,Z1986⟩,⟨(R u62 Z2749 62),(R (R Z7030 u64 64) u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z612 u74 74),Z4106,Z7708,(R Z612 u74 74)⟩,⟨(R u26 Z1424 26),Z5203,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6733,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R Z7211 u74 74),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4515,Z7788,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1600 87),Z5366,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6838 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u124 Z3309 124),(R Z7305 u16 16),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z156,Z3671,(R Z7422 u64 64),Z156⟩,⟨Z1101,(R Z4801 u8 8),Z1101,Z1101⟩,⟨Z1857,Z5728,Z1857,Z1857⟩,⟨(R u49 Z2590 49),(R Z6954 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u87 Z346 87),(R Z3989 u8 8),Z7581,(R u87 Z346 87)⟩,⟨(R u26 Z1312 26),Z4955,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2035,Z6342,Z2035,Z2035⟩,⟨Z2787,Z7080,Z2787,Z2787⟩⟩,⟨⟨(R u109 Z657 109),Z4228,(R Z7729 u64 64),(R u109 Z657 109)⟩,⟨Z1467,Z5253,Z1467,Z1467⟩,⟨(R u43 Z2213 43),(R Z6757 u74 74),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3019 43),(R Z7243 u74 74),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z934 u90 90),Z4558,Z7821,(R Z934 u90 90)⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5404,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6856,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,(R Z7330 u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7364 u16 16),(R u65 Z22 65)⟩,⟨(R u24 Z995 24),Z4656,(R Z7847 u64 64),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5474,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6887 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z184,Z3763,Z7455,Z184⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4853 u8 8),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1885,Z5775,Z1885,Z1885⟩,⟨(R u124 Z2665 124),(R Z6990 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z512,(R Z4028 u8 8),Z7613,Z512⟩,⟨Z1365,Z5007,Z1365,Z1365⟩,⟨Z2077,Z6586,Z2077,Z2077⟩,⟨Z2840,(R Z7169 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z753,Z4327,(R Z7758 u64 64),Z753⟩,⟨Z1513,Z5285,Z1513,Z1513⟩,⟨(R u43 Z2251 43),Z6786,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7268 u74 74),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7383 u16 16),(R u1 Z39 1)⟩,⟨Z1025,(R Z4741 u8 8),Z1025,Z1025⟩,⟨Z1770,Z5659,Z1770,Z1770⟩,⟨(R u113 Z2520 113),(R (R (R Z6916 u64 64) u70 70) u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3818,Z7480,(R u65 Z237 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4878 u8 8),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1955,Z5828,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z579,Z4077,Z7691,Z579⟩,⟨(R Z1408 u123 123),Z5036,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2094,(R Z6718 u70 70),Z2094,Z2094⟩,⟨Z2872,(R Z7191 u74 74),Z2872,Z2872⟩⟩,⟨⟨Z809,Z4472,Z7776,Z809⟩,⟨Z1547,Z5321,Z1547,Z1547⟩,⟨(R u45 Z2311 45),Z6814,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u127 (R (R Z3258 u111 111) u123 123) 127),(R (R Z7291 u64 64) u74 74),(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7405,(R u65 Z116 65)⟩,⟨(R u87 Z1072 87),(R Z4779 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1827 107),Z5709,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R Z6937 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3878,Z7534,(R u87 Z329 87)⟩,⟨Z1292,Z4931,Z1292,Z1292⟩,⟨(R Z1994 u70 70),(R Z6182 u74 74),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2764,(R (R Z7035 u64 64) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z616,Z4194,Z7713,Z616⟩,⟨Z1444,Z5212,Z1444,Z1444⟩,⟨Z2155,Z6741,Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R Z7218 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4524,Z7792,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1606 87),Z5374,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6843,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3320,(R Z7312 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3682,Z7437,(R Z164 u8 8)⟩,⟨Z1105,(R Z4805 u8 8),Z1105,Z1105⟩,⟨Z1863,Z5738,Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z6960 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z388,(R Z4003 u8 8),(R Z7587 u64 64),Z388⟩,⟨(R u26 Z1316 26),Z4959,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2044 u111 111),Z6410,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7106 u64 64),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u109 Z664 109),Z4236,Z7734,(R u109 Z664 109)⟩,⟨Z1480,Z5260,Z1480,Z1480⟩,⟨(R u43 Z2223 43),(R Z6762 u74 74),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3091 124),(R Z7248 u74 74),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z960,Z4566,Z7828,Z960⟩,⟨(R u24 Z1636 24),Z5445,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6861,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3378,(R Z7346 u16 16),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7368 u16 16),(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),Z4676,(R Z7852 u64 64),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5483,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R (R (R Z6901 u16 16) u70 70) u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z188,Z3771,(R Z7460 u64 64),Z188⟩,⟨(R u87 Z1185 87),(R Z4860 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1889,Z5791,Z1889,Z1889⟩,⟨(R u124 Z2671 124),(R Z6995 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4034 u8 8),Z7621,(R u107 Z542 107)⟩,⟨Z1381,Z5014,Z1381,Z1381⟩,⟨Z2081,(R Z6598 u64 64),Z2081,Z2081⟩,⟨Z2846,(R (R Z7177 u16 16) u74 74),Z2846,Z2846⟩⟩,⟨⟨Z761,Z4331,(R Z7762 u64 64),Z761⟩,⟨Z1517,Z5292,Z1517,Z1517⟩,⟨(R u107 Z2272 107),Z6791,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),(R Z7275 u74 74),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R Z7388 u16 16),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R Z4745 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1775,Z5667,Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R (R Z6922 u16 16) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3829,(R Z7485 u64 64),(R (R Z268 u8 8) u14 14)⟩,⟨(R u24 Z1214 24),(R Z4885 u8 8),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1962,Z5853,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z7018 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4084,Z7695,(R Z590 u16 16)⟩,⟨(R Z1412 u123 123),Z5047,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2098,(R Z6723 u70 70),Z2098,Z2098⟩,⟨Z2880,(R Z7195 u74 74),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z816 78),Z4488,Z7780,(R u78 Z816 78)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5353,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2316 109),Z6830,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z7296 u16 16),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7413,(R u65 Z126 65)⟩,⟨(R u87 Z1084 87),(R Z4788 u8 8),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1837,Z5713,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z6941 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z335,Z3930,Z7552,Z335⟩,⟨(R Z1302 u90 90),Z4940,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2017,(R Z6262 u16 16),Z2017,Z2017⟩,⟨Z2776,(R Z7051 u74 74),Z2776,Z2776⟩⟩,⟨⟨(R u45 Z633 45),Z4210,Z7719,(R u45 Z633 45)⟩,⟨(R u124 Z1448 124),Z5216,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2178,Z6746,Z2178,Z2178⟩,⟨(R u62 Z2952 62),(R Z7223 u74 74),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z906,Z4531,(R Z7796 u64 64),Z906⟩,⟨Z1610,Z5378,Z1610,Z1610⟩,⟨(R u109 Z2356 109),Z6848,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,(R Z7316 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z172,Z3708,Z7442,Z172⟩,⟨(R u24 Z1109 24),(R Z4809 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨Z2628,(R Z6964 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4007 u8 8),Z7593,(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1320 26),Z4991,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2049,Z6442,Z2049,Z2049⟩,⟨(R u127 Z2818 127),Z7131,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u74 74) 78),Z4256,Z7738,(R u78 (R (R Z719 u70 70) u74 74) 78)⟩,⟨Z1490,Z5264,Z1490,Z1490⟩,⟨(R u107 Z2228 107),(R Z6768 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3095 124),(R Z7253 u74 74),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z970,Z4574,Z7834,Z970⟩,⟨Z1655,Z5450,Z1655,Z1655⟩,⟨Z2479,Z6869,Z2479,Z2479⟩,⟨Z3388,(R Z7351 u16 16),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7356 u16 16),(R u1 Z4 1)⟩,⟨Z982,Z4600,(R Z7839 u64 64),Z982⟩,⟨Z1664,Z5464,Z1664,Z1664⟩,⟨(R Z2484 u111 111),(R Z6877 u64 64),(R Z2484 u111 111),(R Z2484 u111 111)⟩⟩,⟨⟨Z177,Z3735,Z7448,Z177⟩,⟨Z1114,(R Z4843 u8 8),Z1114,Z1114⟩,⟨Z1877,Z5762,Z1877,Z1877⟩,⟨(R Z2652 u60 60),(R (R Z6970 u64 64) u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4015 u8 8),Z7600,(R u65 Z449 65)⟩,⟨(R u26 Z1325 26),Z4997,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2055,Z6518,Z2055,Z2055⟩,⟨(R u87 Z2823 87),Z7141,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z724,Z4274,Z7744,Z724⟩,⟨Z1499,Z5272,Z1499,Z1499⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z6775 u16 16),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7258 u74 74),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R Z7374 u16 16),(R u65 Z31 65)⟩,⟨(R u24 Z1007 24),Z4695,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1748,Z5495,Z1748,Z1748⟩,⟨(R u113 Z2513 113),(R (R Z6907 u70 70) u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z193,Z3795,Z7471,Z193⟩,⟨(R u87 Z1190 87),(R Z4868 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1925 109),Z5802,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z7001 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z554 107),Z4060,Z7628,(R u107 Z554 107)⟩,⟨Z1389,Z5022,Z1389,Z1389⟩,⟨Z2087,(R Z6697 u64 64),Z2087,Z2087⟩,⟨(R u24 Z2856 24),(R (R Z7182 u16 16) u74 74),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z775 u111 111),Z4344,(R Z7768 u64 64),(R Z775 u111 111)⟩,⟨(R u62 Z1523 62),Z5303,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2277 107),(R Z6805 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7282 u64 64) u74 74),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z7393 u16 16),(R u65 Z71 65)⟩,⟨Z1042,(R Z4772 u8 8),Z1042,Z1042⟩,⟨Z1782,Z5682,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3861,Z7518,(R (R Z273 u8 8) u14 14)⟩,⟨(R u24 (R (R Z1224 u8 8) u23 23) 24),Z4922,(R u24 (R (R Z1224 u8 8) u23 23) 24),(R u24 (R (R Z1224 u8 8) u23 23) 24)⟩,⟨Z1975,(R Z6050 u70 70),Z1975,Z1975⟩,⟨(R u62 Z2736 62),(R (R Z7026 u64 64) u70 70),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z608,Z4100,Z7703,Z608⟩,⟨Z1418,Z5199,Z1418,Z1418⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6728 u70 70),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2890 u88 88),(R Z7200 u74 74),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z828,Z4500,Z7785,Z828⟩,⟨Z1584,Z5363,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6835,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 Z3299 127),(R Z7302 u16 16),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3654,Z7418,Z141⟩,⟨(R u24 Z1098 24),(R Z4793 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1850,Z5721,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z6946 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u87 Z343 87),(R Z3983 u8 8),(R Z7563 u64 64),(R u87 Z343 87)⟩,⟨(R u26 Z1309 26),Z4946,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2025,Z6310,Z2025,Z2025⟩,⟨(R Z2784 u126 126),Z7075,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,Z7725,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1459 124),Z5250,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2205 u74 74),(R Z6754 u74 74),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u124 Z2986 124),(R Z7240 u74 74),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z931 u90 90),Z4540,Z7813,(R Z931 u90 90)⟩,⟨(R u87 Z1615 87),Z5393,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6853,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3352,(R Z7325 u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z7360 u16 16),(R u65 Z19 65)⟩,⟨Z992,Z4628,Z7844,Z992⟩,⟨(R Z1675 u88 88),Z5468,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2491 49),(R Z6882 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z181,Z3760,(R Z7452 u64 64),Z181⟩,⟨Z1130,(R Z4850 u8 8),Z1130,Z1130⟩,⟨Z1881,Z5769,Z1881,Z1881⟩,⟨(R u124 Z2662 124),(R Z6986 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4023 u8 8),(R Z7604 u64 64),(R u26 Z473 26)⟩,⟨(R u26 Z1330 26),Z5004,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2063,Z6562,Z2063,Z2063⟩,⟨(R u127 (R u87 Z2831 87) 127),Z7155,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R Z749 u16 16),Z4300,Z7754,(R Z749 u16 16)⟩,⟨Z1506,Z5279,Z1506,Z1506⟩,⟨(R u43 Z2246 43),Z6782,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,(R Z7263 u74 74),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R Z7379 u16 16),(R u1 Z36 1)⟩,⟨Z1019,(R Z4736 u8 8),Z1019,Z1019⟩,⟨Z1756,Z5655,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R Z6912 u70 70) u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3813,Z7476,(R u1 Z206 1)⟩,⟨(R u87 Z1194 87),(R Z4872 u8 8),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1943,Z5819,Z1943,Z1943⟩,⟨(R u49 Z2699 49),(R Z7005 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z559,Z4064,Z7688,Z559⟩,⟨Z1398,Z5030,Z1398,Z1398⟩,⟨Z2091,(R (R Z6715 u16 16) u70 70),Z2091,Z2091⟩,⟨Z2868,(R (R Z7186 u16 16) u74 74),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z806 78),Z4352,Z7772,(R u78 Z806 78)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5318,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u45 Z2301 45),Z6811,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 Z3239 127),(R Z7287 u74 74),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7401,(R u1 Z91 1)⟩,⟨Z1067,(R Z4776 u8 8),Z1067,Z1067⟩,⟨(R u107 Z1815 107),Z5694,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z6933 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3874,(R Z7530 u64 64),(R (R Z321 u8 8) u23 23)⟩,⟨(R u26 Z1255 26),Z4928,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z1991 u70 70),(R Z6094 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2750,(R Z7032 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R Z613 u74 74),Z4108,Z7710,(R Z613 u74 74)⟩,⟨(R u26 Z1425 26),Z5204,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6734,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2895 49),(R (R Z7214 u64 64) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4516,Z7789,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 Z1602 127),Z5367,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2329,Z6839,Z2329,Z2329⟩,⟨Z3317,(R (R Z7306 u16 16) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z157,Z3672,Z7434,Z157⟩,⟨Z1102,(R Z4802 u8 8),Z1102,Z1102⟩,⟨Z1858,Z5732,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6955 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z348,(R Z3991 u8 8),Z7583,Z348⟩,⟨(R u26 Z1313 26),Z4956,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2038,(R Z6346 u64 64),Z2038,Z2038⟩,⟨Z2790,Z7088,Z2790,Z2790⟩⟩,⟨⟨(R u109 Z659 109),Z4230,(R Z7731 u64 64),(R u109 Z659 109)⟩,⟨Z1468,Z5254,Z1468,Z1468⟩,⟨(R u43 Z2214 43),(R Z6758 u74 74),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7244 u74 74),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R Z957 u23 23),Z4560,(R Z7822 u64 64),(R Z957 u23 23)⟩,⟨Z1625,Z5408,Z1625,Z1625⟩,⟨Z2435,Z6857,Z2435,Z2435⟩,⟨Z3372,(R (R Z7331 u16 16) u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7365 u16 16),(R u65 Z23 65)⟩,⟨(R u24 Z996 24),Z4660,(R Z7848 u64 64),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5476,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6892 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3764,Z7456,Z185⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z4854 u8 8),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1886,Z5779,Z1886,Z1886⟩,⟨(R u124 Z2668 124),(R (R Z6991 u64 64) u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4030 u8 8),Z7614,(R u43 Z519 43)⟩,⟨Z1366,Z5008,Z1366,Z1366⟩,⟨Z2078,Z6587,Z2078,Z2078⟩,⟨Z2841,(R (R Z7173 u16 16) u74 74),Z2841,Z2841⟩⟩,⟨⟨Z755,Z4328,Z7759,Z755⟩,⟨Z1514,Z5286,Z1514,Z1514⟩,⟨(R u107 Z2269 107),Z6787,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7270 u74 74),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R Z7384 u16 16),(R u1 Z40 1)⟩,⟨Z1029,(R Z4742 u8 8),Z1029,Z1029⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R u113 Z2521 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7481,(R u65 Z239 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4879 u8 8),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1956,Z5838,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z7010 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4078,Z7692,(R Z586 u16 16)⟩,⟨(R Z1409 u123 123),Z5038,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2095,(R Z6720 u70 70),Z2095,Z2095⟩,⟨Z2874,(R Z7192 u74 74),Z2874,Z2874⟩⟩,⟨⟨Z811,Z4474,Z7777,Z811⟩,⟨(R u78 Z1548 78),Z5322,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2312 45),Z6816,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R (R Z3260 u111 111) u123 123) 127),(R (R Z7292 u64 64) u74 74),(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7406,(R u65 Z117 65)⟩,⟨Z1076,(R Z4780 u8 8),Z1076,Z1076⟩,⟨(R u107 Z1828 107),Z5710,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R Z6938 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3879,Z7535,(R u87 Z332 87)⟩,⟨Z1293,Z4932,Z1293,Z1293⟩,⟨(R Z1995 u70 70),(R Z6206 u74 74),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2770,(R (R Z7036 u64 64) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R Z617 u74 74),Z4196,Z7714,(R Z617 u74 74)⟩,⟨Z1445,Z5213,Z1445,Z1445⟩,⟨Z2175,Z6742,Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R Z7220 u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4528,(R Z7793 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5375,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u45 Z2334 45),Z6844,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R Z7313 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,Z3684,Z7438,Z165⟩,⟨(R u24 Z1106 24),(R Z4806 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1864,Z5739,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R Z6961 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z397,(R Z4004 u8 8),Z7588,Z397⟩,⟨(R u26 Z1317 26),Z4960,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2046 u111 111),Z6422,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2812 u23 23) u63 63),Z7123,(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u78 Z700 78),Z4238,Z7735,(R u78 Z700 78)⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨(R u43 Z2224 43),(R (R Z6763 u64 64) u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3092 124),(R Z7249 u74 74),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u87 Z967 87),Z4568,(R Z7829 u64 64),(R u87 Z967 87)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5446,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6863,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3380,(R Z7347 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R (R Z7369 u16 16) u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),Z4678,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5484,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z6902 u70 70) u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3773,Z7463,Z189⟩,⟨(R u87 Z1186 87),(R Z4861 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1890,Z5792,Z1890,Z1890⟩,⟨(R u124 Z2672 124),(R Z6996 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4035 u8 8),(R Z7622 u64 64),(R u107 Z545 107)⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨Z2082,(R Z6599 u64 64),Z2082,Z2082⟩,⟨(R u24 Z2847 24),(R (R Z7178 u16 16) u74 74),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z767,Z4332,Z7763,Z767⟩,⟨Z1518,Z5293,Z1518,Z1518⟩,⟨(R u107 Z2273 107),(R Z6792 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),(R Z7278 u74 74),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R Z7389 u16 16),(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),(R Z4746 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1778,Z5668,Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R (R Z6923 u16 16) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3830,Z7486,(R (R Z269 u8 8) u14 14)⟩,⟨(R u24 Z1216 24),(R Z4889 u8 8),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1964,Z5978,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z7020 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4088,(R Z7696 u64 64),(R Z591 u16 16)⟩,⟨Z1413,Z5193,Z1413,Z1413⟩,⟨Z2099,(R Z6724 u70 70),Z2099,Z2099⟩,⟨Z2883,(R Z7196 u74 74),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z817 78),Z4492,(R Z7781 u64 64),(R u78 Z817 78)⟩,⟨Z1572,Z5355,Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z6831,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7297 u16 16),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7414,(R u65 Z127 65)⟩,⟨Z1093,(R Z4789 u8 8),Z1093,Z1093⟩,⟨Z1840,Z5717,Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R Z6942 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z3974 u8 8),Z7555,(R u87 Z336 87)⟩,⟨(R Z1304 u90 90),Z4941,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2018,(R Z6274 u16 16),Z2018,Z2018⟩,⟨Z2779,(R Z7053 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u45 Z634 45),Z4212,Z7721,(R u45 Z634 45)⟩,⟨(R u124 Z1449 124),Z5217,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2195,(R (R Z6748 u16 16) u74 74),Z2195,Z2195⟩,⟨(R u62 Z2963 62),(R Z7225 u74 74),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z921,Z4532,Z7798,Z921⟩,⟨(R u127 Z1611 127),Z5382,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 Z2357 109),Z6849,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,(R Z7318 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z173,Z3710,(R Z7443 u64 64),Z173⟩,⟨(R u24 Z1110 24),(R Z4838 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1870,Z5755,Z1870,Z1870⟩,⟨Z2647,(R Z6965 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4008 u8 8),Z7595,(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1321 26),Z4992,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2050,(R Z6446 u64 64),Z2050,Z2050⟩,⟨Z2819,(R Z7136 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R Z720 u74 74) 78),Z4266,Z7739,(R u78 (R Z720 u74 74) 78)⟩,⟨Z1493,Z5268,Z1493,Z1493⟩,⟨(R u107 Z2230 107),(R Z6771 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3096 124),(R Z7254 u74 74),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z971,Z4576,Z7835,Z971⟩,⟨Z1657,Z5454,Z1657,Z1657⟩,⟨Z2480,Z6870,Z2480,Z2480⟩,⟨Z3432,(R (R Z7352 u16 16) u64 64),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R Z7357 u16 16),(R u1 Z8 1)⟩,⟨Z986,Z4604,(R Z7841 u64 64),Z986⟩,⟨Z1667,Z5465,Z1667,Z1667⟩,⟨(R Z2485 u111 111),Z6879,(R Z2485 u111 111),(R Z2485 u111 111)⟩⟩,⟨⟨Z178,Z3756,Z7449,Z178⟩,⟨Z1115,(R Z4844 u8 8),Z1115,Z1115⟩,⟨Z1878,Z5763,Z1878,Z1878⟩,⟨(R Z2653 u60 60),(R Z6982 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4016 u8 8),Z7601,(R Z455 u74 74)⟩,⟨(R u26 Z1326 26),Z4998,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2057,Z6526,Z2057,Z2057⟩,⟨(R u127 Z2827 127),Z7143,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z738,Z4275,Z7748,Z738⟩,⟨Z1500,Z5273,Z1500,Z1500⟩,⟨Z2242,(R Z6777 u16 16),Z2242,Z2242⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7259 u74 74),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R Z7375 u16 16),(R u65 Z32 65)⟩,⟨(R u24 Z1008 24),Z4696,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1749,Z5499,Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R (R Z6908 u70 70) u74 74),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3799,Z7472,Z194⟩,⟨(R u87 Z1191 87),(R Z4869 u8 8),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z1930 109),Z5803,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z7002 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4061,(R Z7629 u64 64),(R u107 Z556 107)⟩,⟨Z1391,Z5023,Z1391,Z1391⟩,⟨Z2088,(R Z6710 u64 64),Z2088,Z2088⟩,⟨(R u24 Z2859 24),(R (R Z7183 u16 16) u74 74),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z776 u111 111),Z4346,Z7769,(R Z776 u111 111)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5315,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6807,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7283 u74 74),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3596,(R (R Z7394 u16 16) u64 64),(R (R Z87 u70 70) u74 74)⟩,⟨(R Z1063 u23 23),(R Z4773 u8 8),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1784,Z5683,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R (R Z6930 u16 16) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3866,Z7522,Z300⟩,⟨(R u24 (R (R Z1226 u8 8) u23 23) 24),Z4925,(R u24 (R (R Z1226 u8 8) u23 23) 24),(R u24 (R (R Z1226 u8 8) u23 23) 24)⟩,⟨Z1981,(R Z6058 u70 70),Z1981,Z1981⟩,⟨(R u62 Z2745 62),(R Z7027 u70 70),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z610,Z4102,(R Z7704 u64 64),Z610⟩,⟨Z1419,Z5200,Z1419,Z1419⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6729 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2891 u88 88),(R (R Z7201 u64 64) u74 74),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4513,(R Z7786 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1598 u23 23) u63 63),Z5364,(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u109 Z2326 109),Z6836,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3307 124),(R Z7303 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z150,Z3656,Z7419,Z150⟩,⟨(R u24 Z1099 24),(R Z4794 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1853,Z5726,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z6948 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,(R Z3984 u8 8),Z7578,Z344⟩,⟨(R u26 Z1310 26),Z4947,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2029,Z6314,Z2029,Z2029⟩,⟨(R Z2785 u126 126),Z7076,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4222,Z7727,(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1460 u90 90),Z5251,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2206 u74 74),(R Z6755 u74 74),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7241 u74 74),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z932,Z4554,(R Z7814 u64 64),Z932⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5397,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6854,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3353,(R Z7327 u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z7361 u16 16) u64 64),(R u65 Z20 65)⟩,⟨Z993,Z4636,(R Z7845 u64 64),Z993⟩,⟨(R Z1676 u88 88),Z5469,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2492 49),(R Z6883 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z182,Z3761,Z7453,Z182⟩,⟨Z1139,(R Z4851 u8 8),Z1139,Z1139⟩,⟨Z1882,Z5770,Z1882,Z1882⟩,⟨(R u124 Z2663 124),(R Z6987 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4024 u8 8),Z7607,(R u26 Z475 26)⟩,⟨Z1360,Z5005,Z1360,Z1360⟩,⟨Z2066,Z6578,Z2066,Z2066⟩,⟨(R u87 Z2832 87),Z7161,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z750,Z4325,Z7755,Z750⟩,⟨Z1507,Z5280,Z1507,Z1507⟩,⟨(R u43 Z2247 43),Z6783,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7264 u64 64) u74 74),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R Z7381 u16 16),(R u1 Z37 1)⟩,⟨Z1023,(R Z4739 u8 8),Z1023,Z1023⟩,⟨Z1768,Z5657,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R (R Z6913 u70 70) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,Z7477,(R u65 Z232 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4876 u8 8),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1944,Z5823,Z1944,Z1944⟩,⟨(R u113 Z2708 113),(R Z7006 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z4074,Z7689,Z565⟩,⟨Z1400,Z5031,Z1400,Z1400⟩,⟨Z2092,(R Z6716 u70 70),Z2092,Z2092⟩,⟨Z2869,(R (R (R Z7187 u16 16) u64 64) u74 74),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z807 78),Z4356,Z7774,(R u78 Z807 78)⟩,⟨(R u62 Z1534 62),Z5319,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2309 45),Z6812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u127 Z3241 127),(R Z7288 u74 74),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z7402,(R u1 Z100 1)⟩,⟨(R u87 Z1070 87),(R Z4777 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1818 107),Z5698,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z6935 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3875,Z7532,(R (R Z323 u8 8) u23 23)⟩,⟨(R u26 Z1258 26),Z4929,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z1992 u70 70),(R (R Z6098 u64 64) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u62 Z2754 62),(R (R Z7033 u64 64) u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z614 u74 74),Z4190,(R Z7711 u64 64),(R Z614 u74 74)⟩,⟨(R u26 Z1427 26),Z5210,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6735,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7216 u74 74),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4520,(R Z7790 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1603 87),Z5368,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2330 45),Z6840,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,(R Z7307 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3677,Z7435,Z161⟩,⟨Z1103,(R Z4803 u8 8),Z1103,Z1103⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6957 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z384,(R Z3992 u8 8),Z7584,Z384⟩,⟨(R u26 Z1314 26),Z4957,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2041,Z6350,Z2041,Z2041⟩,⟨Z2793,Z7090,Z2793,Z2793⟩⟩,⟨⟨(R u109 Z660 109),Z4232,(R Z7732 u64 64),(R u109 Z660 109)⟩,⟨Z1471,Z5258,Z1471,Z1471⟩,⟨(R u43 Z2216 43),(R Z6760 u74 74),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3089 124),(R Z7246 u74 74),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z958 u23 23),Z4562,Z7823,(R Z958 u23 23)⟩,⟨(R u24 Z1627 24),Z5443,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R Z2456 u64 64),Z6858,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3373,(R Z7343 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7366 u16 16),(R u65 Z24 65)⟩,⟨Z998,Z4673,(R Z7850 u64 64),Z998⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5481,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6898 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z186,Z3767,Z7457,Z186⟩,⟨(R Z1146 u70 70),(R Z4855 u8 8),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1887,Z5789,Z1887,Z1887⟩,⟨(R u124 Z2669 124),(R Z6992 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4031 u8 8),(R Z7617 u64 64),(R u43 Z522 43)⟩,⟨Z1367,Z5012,Z1367,Z1367⟩,⟨Z2079,Z6590,Z2079,Z2079⟩,⟨Z2843,(R (R Z7174 u16 16) u74 74),Z2843,Z2843⟩⟩,⟨⟨Z756,Z4329,Z7760,Z756⟩,⟨Z1515,Z5287,Z1515,Z1515⟩,⟨(R u107 Z2270 107),Z6788,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7272 u74 74),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R Z7386 u16 16),(R u1 Z41 1)⟩,⟨Z1030,(R Z4743 u8 8),Z1030,Z1030⟩,⟨Z1772,Z5665,Z1772,Z1772⟩,⟨Z2522,(R (R Z6918 u16 16) u70 70),Z2522,Z2522⟩⟩,⟨⟨(R Z244 u70 70),Z3825,(R Z7482 u64 64),(R Z244 u70 70)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4883 u8 8),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1959,Z5839,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z7011 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4080,Z7693,(R Z587 u16 16)⟩,⟨(R Z1410 u123 123),Z5042,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2096,(R Z6721 u70 70),Z2096,Z2096⟩,⟨Z2877,(R Z7193 u74 74),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z814 78),Z4476,Z7778,(R u78 Z814 78)⟩,⟨(R u78 Z1553 78),Z5323,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2314 109),(R Z6817 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7293 u16 16),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7410 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1082 87),(R Z4784 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1830 107),Z5711,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R Z6939 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z333,Z3881,(R Z7538 u64 64),Z333⟩,⟨Z1296,Z4933,Z1296,Z1296⟩,⟨Z1996,(R Z6210 u74 74),Z1996,Z1996⟩,⟨Z2772,(R Z7038 u74 74),Z2772,Z2772⟩⟩,⟨⟨Z618,Z4206,Z7715,Z618⟩,⟨(R u124 Z1446 124),Z5214,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2176,Z6743,Z2176,Z2176⟩,⟨(R Z2942 u123 123),(R Z7221 u74 74),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z883,Z4529,Z7794,Z883⟩,⟨(R u127 Z1608 127),Z5376,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6846,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3322,(R Z7314 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3688,Z7439,(R Z166 u8 8)⟩,⟨(R u24 Z1107 24),(R Z4807 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1866,Z5743,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6962 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4005 u8 8),Z7591,(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1318 26),Z4961,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2047 u111 111),Z6430,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 Z2815 127),Z7124,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u78 Z713 78),Z4240,Z7736,(R u78 Z713 78)⟩,⟨Z1488,Z5262,Z1488,Z1488⟩,⟨(R u43 Z2225 43),(R Z6765 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3093 124),(R Z7250 u74 74),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u87 Z968 87),Z4570,(R Z7831 u64 64),(R u87 Z968 87)⟩,⟨Z1652,Z5448,Z1652,Z1652⟩,⟨(R (R Z2460 u16 16) u64 64),Z6866,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3382,(R Z7348 u16 16),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R Z7371 u16 16),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),Z4680,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1731,Z5488,Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R (R Z6903 u70 70) u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z190,Z3774,Z7464,Z190⟩,⟨(R u87 Z1187 87),(R Z4862 u8 8),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z1892 45),Z5796,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,(R Z6997 u70 70),Z2673,Z2673⟩⟩,⟨⟨(R u107 Z547 107),(R Z4036 u8 8),Z7623,(R u107 Z547 107)⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨Z2083,Z6646,Z2083,Z2083⟩,⟨(R u24 Z2850 24),(R (R Z7179 u16 16) u74 74),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z772 u111 111),Z4337,Z7764,(R Z772 u111 111)⟩,⟨Z1519,Z5294,Z1519,Z1519⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6797,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u62 Z3176 62),(R Z7279 u74 74),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7390 u16 16),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R Z4747 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1779,Z5675,Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R (R Z6925 u16 16) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3831,(R Z7488 u64 64),(R Z270 u8 8)⟩,⟨(R u24 Z1219 24),(R Z4890 u8 8),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1967,Z6006,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z596,Z4092,Z7697,Z596⟩,⟨(R u26 Z1414 26),Z5196,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2100,(R Z6725 u70 70),Z2100,Z2100⟩,⟨Z2887,(R Z7197 u74 74),Z2887,Z2887⟩⟩,⟨⟨(R u78 Z818 78),Z4494,Z7782,(R u78 Z818 78)⟩,⟨Z1573,Z5357,Z1573,Z1573⟩,⟨(R u109 Z2322 109),Z6832,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7298 u16 16),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7415,(R u65 Z128 65)⟩,⟨Z1095,(R Z4790 u8 8),Z1095,Z1095⟩,⟨Z1841,Z5718,Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R Z6943 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z3975 u8 8),(R Z7556 u64 64),(R u87 Z340 87)⟩,⟨(R Z1305 u90 90),Z4942,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2020,(R Z6278 u16 16),Z2020,Z2020⟩,⟨(R Z2781 u126 126),Z7068,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u45 Z637 45),Z4214,(R Z7722 u64 64),(R u45 Z637 45)⟩,⟨Z1456,Z5218,Z1456,Z1456⟩,⟨Z2202,(R Z6749 u74 74),Z2202,Z2202⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7226 u64 64) u74 74),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z922,Z4534,Z7799,Z922⟩,⟨(R u87 Z1612 87),Z5384,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6850,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3328,(R (R Z7319 u16 16) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z174,Z3713,Z7444,Z174⟩,⟨(R u24 Z1111 24),(R Z4839 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1873,Z5756,Z1873,Z1873⟩,⟨(R Z2649 u60 60),(R Z6966 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4010 u8 8),(R Z7596 u64 64),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1322 26),Z4993,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2051,Z6494,Z2051,Z2051⟩,⟨(R u87 Z2820 87),Z7138,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4270,(R Z7740 u64 64),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1494,Z5269,Z1494,Z1494⟩,⟨(R u107 Z2232 107),(R Z6772 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3097 124),(R Z7255 u74 74),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u87 Z979 87),Z4590,(R Z7836 u64 64),(R u87 Z979 87)⟩,⟨Z1658,Z5458,Z1658,Z1658⟩,⟨Z2481,Z6871,Z2481,Z2481⟩,⟨Z3433,(R Z7353 u16 16),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R Z7358 u16 16),(R u1 Z11 1)⟩,⟨Z989,Z4608,(R Z7842 u64 64),Z989⟩,⟨Z1670,Z5466,Z1670,Z1670⟩,⟨(R Z2486 u111 111),(R Z6880 u64 64),(R Z2486 u111 111),(R Z2486 u111 111)⟩⟩,⟨⟨Z179,Z3758,Z7450,Z179⟩,⟨Z1126,(R Z4845 u8 8),Z1126,Z1126⟩,⟨Z1879,Z5764,Z1879,Z1879⟩,⟨(R Z2654 u60 60),(R Z6983 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z463,(R Z4019 u8 8),Z7602,Z463⟩,⟨(R u26 Z1327 26),Z5002,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2060,(R Z6530 u64 64),Z2060,Z2060⟩,⟨(R u127 (R u87 Z2828 87) 127),(R Z7144 u64 64),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4276,Z7752,(R Z746 u16 16)⟩,⟨Z1501,Z5277,Z1501,Z1501⟩,⟨(R u43 Z2243 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7260 u74 74),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7377 u16 16),(R u65 Z34 65)⟩,⟨Z1017,(R Z4734 u8 8),Z1017,Z1017⟩,⟨Z1754,Z5653,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R (R Z6910 u70 70) u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,Z7474,(R u1 Z195 1)⟩,⟨(R u87 Z1192 87),(R Z4870 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z1931 109),Z5807,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R Z7003 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4062,(R Z7631 u64 64),(R u107 Z557 107)⟩,⟨Z1394,Z5024,Z1394,Z1394⟩,⟨Z2089,(R Z6713 u70 70),Z2089,Z2089⟩,⟨(R Z2861 u64 64),(R (R Z7184 u16 16) u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z804 78),Z4348,Z7770,(R u78 Z804 78)⟩,⟨(R u62 Z1528 62),Z5316,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2299 45),Z6808,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3183 62),(R Z7284 u74 74),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨Z88,Z3610,(R Z7395 u16 16),Z88⟩,⟨(R Z1064 u23 23),(R Z4774 u8 8),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z1789 43),Z5688,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3868,Z7523,Z315⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4926,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z1983,(R Z6062 u70 70),Z1983,Z1983⟩,⟨(R u62 Z2748 62),(R Z7029 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z611,Z4104,Z7706,Z611⟩,⟨Z1421,Z5202,Z1421,Z1421⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6730 u64 64) u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2892 u88 88),(R Z7209 u74 74),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4514,Z7787,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5365,Z1599,Z1599⟩,⟨(R u109 Z2327 109),Z6837,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3308 124),(R Z7304 u16 16),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z151,Z3660,Z7421,Z151⟩,⟨Z1100,(R Z4795 u8 8),Z1100,Z1100⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z6950 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z345 87),(R Z3988 u8 8),Z7579,(R u87 Z345 87)⟩,⟨(R u26 Z1311 26),Z4954,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2032,Z6326,Z2032,Z2032⟩,⟨(R Z2786 u126 126),Z7079,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4224,Z7728,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,Z5252,Z1466,Z1466⟩,⟨(R u43 Z2212 43),(R Z6756 u74 74),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3015 43),(R Z7242 u74 74),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z933 u90 90),Z4556,Z7819,(R Z933 u90 90)⟩,⟨(R u127 Z1617 127),Z5399,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6855 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,(R Z7328 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7362 u16 16),(R u65 Z21 65)⟩,⟨(R u24 Z994 24),Z4652,Z7846,(R u24 Z994 24)⟩,⟨Z1678,Z5473,Z1678,Z1678⟩,⟨(R u49 Z2495 49),(R Z6886 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z183,Z3762,Z7454,Z183⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z4852 u8 8),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1884,Z5774,Z1884,Z1884⟩,⟨Z2664,(R Z6988 u70 70),Z2664,Z2664⟩⟩,⟨⟨(R u26 Z479 26),(R Z4026 u8 8),Z7608,(R u26 Z479 26)⟩,⟨Z1361,Z5006,Z1361,Z1361⟩,⟨Z2076,Z6585,Z2076,Z2076⟩,⟨(R u127 (R u87 Z2833 87) 127),Z7164,(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨Z752,Z4326,Z7757,Z752⟩,⟨Z1509,Z5281,Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z6784,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7267 u74 74),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R (R Z7382 u16 16) u64 64),(R u1 Z38 1)⟩,⟨Z1024,(R Z4740 u8 8),Z1024,Z1024⟩,⟨Z1769,Z5658,Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R (R Z6915 u70 70) u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R Z7478 u64 64),(R u65 Z233 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4877 u8 8),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1950,Z5824,Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z7007 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z567,Z4076,Z7690,Z567⟩,⟨Z1403,Z5032,Z1403,Z1403⟩,⟨Z2093,(R Z6717 u70 70),Z2093,Z2093⟩,⟨Z2871,(R Z7189 u74 74),Z2871,Z2871⟩⟩,⟨⟨Z808,Z4470,(R Z7775 u64 64),Z808⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5320,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u45 Z2310 45),Z6813,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 Z3246 127),(R (R Z7289 u64 64) u74 74),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7404,(R u65 Z115 65)⟩,⟨(R u87 Z1071 87),(R Z4778 u8 8),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1819 107),Z5708,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z6936 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3876,Z7533,Z328⟩,⟨Z1280,Z4930,Z1280,Z1280⟩,⟨(R Z1993 u70 70),(R Z6174 u74 74),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2757,(R Z7034 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z615 u74 74),Z4192,Z7712,(R Z615 u74 74)⟩,⟨Z1430,Z5211,Z1430,Z1430⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6739,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7217 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4522,Z7791,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1605 127),Z5369,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 Z2331 45),Z6842,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R Z7309 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3680,Z7436,(R Z162 u8 8)⟩,⟨Z1104,(R Z4804 u8 8),Z1104,Z1104⟩,⟨Z1862,Z5734,Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z386,(R Z4002 u8 8),Z7586,Z386⟩,⟨(R u26 Z1315 26),Z4958,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2043 u111 111),Z6406,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z2809 u23 23) u63 63),Z7102,(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u109 Z663 109),Z4234,Z7733,(R u109 Z663 109)⟩,⟨Z1477,Z5259,Z1477,Z1477⟩,⟨(R u43 Z2218 43),(R Z6761 u74 74),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3090 124),(R (R Z7247 u64 64) u74 74),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z959 u23 23),Z4564,(R Z7826 u64 64),(R Z959 u23 23)⟩,⟨(R u24 Z1630 24),Z5444,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R Z2457 u16 16),Z6860,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,(R Z7344 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7367 u16 16),(R u65 Z25 65)⟩,⟨Z999,Z4675,(R Z7851 u64 64),Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5482,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6899 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z187,Z3769,Z7459,Z187⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4859 u8 8),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1888,Z5790,Z1888,Z1888⟩,⟨Z2670,(R Z6993 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u43 Z531 43),(R Z4032 u8 8),Z7619,(R u43 Z531 43)⟩,⟨Z1371,Z5013,Z1371,Z1371⟩,⟨Z2080,(R Z6597 u64 64),Z2080,Z2080⟩,⟨(R u24 Z2844 24),(R (R Z7175 u16 16) u74 74),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z758,Z4330,Z7761,Z758⟩,⟨Z1516,Z5288,Z1516,Z1516⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6790,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7274 u74 74),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3555,(R (R Z7387 u16 16) u64 64),(R u1 Z42 1)⟩,⟨Z1031,(R Z4744 u8 8),Z1031,Z1031⟩,⟨Z1774,Z5666,Z1774,Z1774⟩,⟨(R u49 Z2523 49),(R (R Z6919 u16 16) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z257,Z3826,Z7484,Z257⟩,⟨(R u24 Z1212 24),(R Z4884 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1960,Z5843,Z1960,Z1960⟩,⟨(R u113 Z2719 113),(R Z7017 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4082,Z7694,(R Z588 u16 16)⟩,⟨(R Z1411 u123 123),Z5043,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2097,(R Z6722 u70 70),Z2097,Z2097⟩,⟨Z2878,(R Z7194 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z815 78),Z4486,Z7779,(R u78 Z815 78)⟩,⟨(R u78 Z1559 78),Z5352,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2315 109),Z6829,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 (R (R Z3262 u111 111) u123 123) 127),(R Z7294 u16 16),(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,Z7412,(R u65 Z125 65)⟩,⟨(R u87 Z1083 87),(R Z4787 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,Z5712,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6940 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z3895 u8 8),(R Z7551 u64 64),(R u87 Z334 87)⟩,⟨(R Z1301 u90 90),Z4937,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2006,(R Z6218 u74 74),Z2006,Z2006⟩,⟨Z2773,(R Z7049 u74 74),Z2773,Z2773⟩⟩,⟨⟨(R u45 Z631 45),Z4208,Z7718,(R u45 Z631 45)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨Z2177,Z6745,Z2177,Z2177⟩,⟨Z2946,(R Z7222 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u26 Z894 26),Z4530,(R Z7795 u64 64),(R u26 Z894 26)⟩,⟨(R u87 Z1609 87),Z5377,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6847 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3323,(R Z7315 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3707,Z7440,(R Z167 u8 8)⟩,⟨(R u24 Z1108 24),(R Z4808 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1867,Z5753,Z1867,Z1867⟩,⟨(R Z2626 u123 123),(R Z6963 u70 70),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4006 u8 8),Z7592,(R Z401 u70 70)⟩,⟨(R u26 Z1319 26),Z4962,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2048 u111 111),Z6434,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u87 Z2817 87),Z7128,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 (R (R Z718 u70 70) u74 74) 78),Z4254,Z7737,(R u78 (R (R Z718 u70 70) u74 74) 78)⟩,⟨Z1489,Z5263,Z1489,Z1489⟩,⟨(R u107 Z2226 107),(R Z6766 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3094 124),(R Z7251 u74 74),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u87 Z969 87),Z4572,Z7833,(R u87 Z969 87)⟩,⟨Z1654,Z5449,Z1654,Z1654⟩,⟨Z2476,(R Z6868 u64 64),Z2476,Z2476⟩,⟨Z3385,(R Z7349 u16 16),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7372 u16 16),(R u65 Z29 65)⟩,⟨Z1005,Z4693,Z1005,Z1005⟩,⟨Z1742,Z5489,Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R (R Z6904 u70 70) u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z191,Z3793,Z7466,Z191⟩,⟨(R u87 Z1188 87),(R Z4863 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1918 109),Z5797,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2674 124),(R Z6999 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4054,Z7625,(R u107 Z548 107)⟩,⟨Z1387,Z5017,Z1387,Z1387⟩,⟨Z2085,Z6666,Z2085,Z2085⟩,⟨Z2852,(R (R Z7180 u16 16) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R Z773 u111 111),Z4338,(R Z7765 u64 64),(R Z773 u111 111)⟩,⟨(R u26 Z1520 26),Z5298,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2275 107),Z6800,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7280 u74 74),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R (R Z7391 u16 16) u64 64),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R Z4768 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1780,Z5676,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3854,Z7497,(R (R Z271 u8 8) u14 14)⟩,⟨(R u24 (R (R Z1222 u8 8) u23 23) 24),(R Z4894 u8 8),(R u24 (R (R Z1222 u8 8) u23 23) 24),(R u24 (R (R Z1222 u8 8) u23 23) 24)⟩,⟨Z1970,(R (R Z6034 u70 70) u74 74),Z1970,Z1970⟩,⟨Z2731,(R Z7023 u70 70),Z2731,Z2731⟩⟩,⟨⟨Z597,Z4096,Z7700,Z597⟩,⟨(R u26 Z1415 26),Z5197,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2101,(R Z6726 u70 70),Z2101,Z2101⟩,⟨(R Z2888 u88 88),(R Z7198 u74 74),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u78 Z819 78),Z4496,Z7783,(R u78 Z819 78)⟩,⟨Z1575,Z5358,Z1575,Z1575⟩,⟨(R u109 Z2323 109),Z6833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7300 u16 16),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,Z7416,(R u65 Z130 65)⟩,⟨(R u24 Z1096 24),(R Z4791 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨Z2575,(R Z6944 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z341,(R Z3976 u8 8),(R Z7560 u64 64),Z341⟩,⟨Z1306,Z4944,Z1306,Z1306⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨(R Z2782 u126 126),Z7069,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u45 Z638 45),Z4216,Z7723,(R u45 Z638 45)⟩,⟨(R u124 Z1457 124),Z5247,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2203 u74 74),(R Z6751 u74 74),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7238 u74 74),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z925,Z4536,Z7808,Z925⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5386,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u109 Z2360 109),Z6851,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R Z7322 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z175,Z3716,Z7446,Z175⟩,⟨Z1112,(R Z4840 u8 8),Z1112,Z1112⟩,⟨Z1875,Z5757,Z1875,Z1875⟩,⟨(R Z2650 u60 60),(R Z6967 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4011 u8 8),Z7598,(R u1 Z414 1)⟩,⟨(R u26 Z1323 26),Z4995,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2052,Z6506,Z2052,Z2052⟩,⟨(R u127 Z2821 127),Z7139,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u74 74) 78),Z4272,Z7742,(R u78 (R (R Z722 u70 70) u74 74) 78)⟩,⟨Z1497,Z5270,Z1497,Z1497⟩,⟨(R u107 Z2234 107),(R Z6773 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3098 124),(R (R Z7256 u64 64) u74 74),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u87 Z980 87),Z4592,Z7837,(R u87 Z980 87)⟩,⟨Z1661,Z5459,Z1661,Z1661⟩,⟨(R Z2482 u111 111),Z6872,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3434,(R Z7354 u16 16),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39603 ok39603)
