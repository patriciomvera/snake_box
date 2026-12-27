import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s13383 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1098979475154468900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1441187619047669808) (lf 17114783987) (lf 83567179055128)) (node (lf 113809185431687) (lf 53331750363153) (lf 3408193) (lf 954855485616783400)) (node (lf 1351843) (lf 14564270233) (lf 79169333870608) (lf 954876376337989696)) (node (lf 26941189365777) (lf 7047028777) (lf 7822104113566684741648) (lf 101164599672846))) (node (node (node (lf 4630814725) (lf 1098992670099505200) (lf 4630814725) (lf 4630814725)) (lf 5302198343) (lf 2056435) (lf 7600959361861928157208)) (node (lf 97316511015049) (lf 132505178546321) (lf 3490127) (lf 131948911902764)) (node (lf 1384489) (lf 1040479) (lf 107212987432990) (lf 1826828)) (node (lf 1466419) (lf 7584194605) (lf 819734300642869264) (lf 101166210285606))) (node (node (lf 40133852274697) (lf 1663051) (lf 9408965512754617893054) (lf 1008893184392396830)) (node (lf 3691192343) (lf 729111) (lf 3195235) (lf 1080977167783411756)) (node (lf 128104984289445) (lf 106994141370981130044981282) (lf 13086752812) (lf 114358336749576)) (node (lf 4362543159) (lf 1144046262788341966) (lf 900799095143661584) (lf 16376021042))) (node (node (lf 7379382255801213173892) (lf 100949364644900102929432590) (lf 3490073) (lf 1080950779504230430)) (node (lf 101715094462601) (lf 9076798002143725928598) (lf 3539321) (lf 1144030862041055278)) (node (lf 59926403964965) (lf 16443580645) (lf 123158389325888) (lf 15838576652)) (node (lf 2056363) (lf 8892402629997261095088) (lf 711652307095502872) (lf 16376496236)))) (node (node (node (node (lf 1597573) (lf 6789194543922755797030) (lf 1597573) (lf 1597573)) (lf 175926222979120) (lf 206716105719896) (lf 1080947480969199640)) (node (lf 927820697673220230) (lf 15101206735) (lf 3522881) (lf 927833887449923624)) (node (lf 1351717) (lf 680011) (lf 89620398571544) (lf 1144030862041055296)) (node (lf 62125695688721) (lf 1080992019110232232) (lf 711647909048991760) (lf 1098971777096564750))) (node (node (node (lf 1351813) (lf 1098992670636376120) (lf 1351813) (lf 1351813)) (lf 15503843527) (lf 25502367836) (lf 8265096191712208519192)) (node (lf 114361021636750) (lf 1745107) (lf 3490133) (lf 1008906378532012076)) (node (lf 31339370061863) (lf 2089183) (lf 954870333990141982) (lf 14966734898)) (node (lf 169328549183524) (lf 131957302051044) (lf 1008885487811002384) (lf 114360618450986))) (node (node (lf 79791760605869319544422404) (lf 14027415749) (lf 17248944352) (lf 900806791724908574)) (node (lf 12282175639) (lf 103367511432038938879508502) (lf 3211625) (lf 1144046255204073516)) (node (lf 128105521160329) (lf 1876163) (lf 109955994992675) (lf 16375676936)) (node (lf 466985) (lf 13577312605488510992464) (lf 1080943082922835984) (lf 130854232637496))) (node (node (lf 2885787659) (lf 131405666967695) (lf 3490079) (lf 9371846796239801221150)) (node (lf 1302559) (lf 729173) (lf 3416479) (lf 954863182198341686)) (node (lf 59926672416781) (lf 15906676933) (lf 1144030864524427348) (lf 792723697592205324)) (node (lf 35738356211743) (lf 134706416615636) (lf 8855148807692109463576) (lf 6789149506826970382372)))) (node (node (node (node (lf 1597575) (lf 8707655929791062081578) (lf 1597575) (lf 1597575)) (lf 1663171) (lf 206715166064696) (lf 8855256894083166552088)) (node (lf 9346855575561) (lf 15101206729) (lf 3293509) (lf 954855485616947240)) (node (lf 125355601207458) (lf 1728715) (lf 107212584779800) (lf 9371873840927309676616)) (node (lf 62125695672337) (lf 16040960235) (lf 7600770206279531741200) (lf 140753864081422))) (node (node (lf 2617368583) (lf 99135754527527676485877768) (lf 14093884496544902398014) (lf 756691601904173086)) (node (lf 1253523) (lf 1744981) (lf 3375457) (lf 113254932676652)) (node (lf 31339370061861) (lf 12986944728738600517712) (lf 1144003926154002462) (lf 140752454975524)) (node (lf 135802505339063) (lf 62129856700463) (lf 79169132544016) (lf 101166881374256))) (node (node (lf 110512261111943) (lf 15839396042) (lf 3514795) (lf 1144001175226794014)) (node (lf 12282159239) (lf 2023641) (lf 3457393) (lf 1080963973643681838)) (node (lf 8560118005452542083208) (lf 1892547) (lf 927848737836482614) (lf 8560117987306438590472)) (node (lf 3825541145) (lf 141303419363561) (lf 7822347307946563190800) (lf 114362363281476))) (node (node (lf 1171471) (lf 1712209) (lf 3326247) (lf 8855392005370522796062)) (node (lf 10551960982613777367054) (lf 6510288921) (lf 3539325) (lf 8855364996966898057270)) (node (lf 61027123601455) (lf 15369543845) (lf 1144046257687216240) (lf 828755793682972684)) (node (lf 69823350956063) (lf 134706416615636) (lf 83565971079192) (lf 8707628904894762926116)))) (node (node (node (node (lf 1335443) (lf 7010591507102250238000) (lf 1335443) (lf 1335443)) (lf 14295834821) (lf 1007723) (lf 954846689523925016)) (node (lf 44533509398543) (lf 15101206673) (lf 3359055) (lf 4295344172)) (node (lf 88859811120682653817520134) (lf 794717) (lf 86865915248670) (lf 8855392031758801862734)) (node (lf 11879645328) (lf 16040943787) (lf 9371657637358869921808) (lf 114360215797796))) (node (node (lf 11208351879) (lf 8560226109437932765320) (lf 141304358985919) (lf 86865713922078)) (node (lf 1745029) (lf 16443416773) (lf 3490145) (lf 139646432968748)) (node (lf 97318121824421) (lf 1153045214564909264) (lf 3087368227) (lf 78074452492296)) (node (lf 9076653868811560468630) (lf 132507192058063) (lf 819734301314039824) (lf 129754184122416))) (node (node (lf 110511187435657) (lf 61028331806735) (lf 3522833) (lf 900806791725056030)) (node (lf 1261056277933662230) (lf 1827015) (lf 3424633) (lf 1144024264971190318)) (node (lf 26941055131685) (lf 8929278100447367282850) (lf 109964249595968) (lf 11811553292)) (node (lf 101717040758936) (lf 132507057660081) (lf 9371900831738748370960) (lf 16376266832))) (node (node (lf 43433863667727) (lf 62128917192783) (lf 3424567) (lf 819747494782402600)) (node (lf 122058542669966) (lf 15101272277) (lf 3441023) (lf 9372026953419035902006)) (node (lf 61026049810471) (lf 15503777959) (lf 6715299469142098378768) (lf 134152230141964)) (node (lf 17114325175) (lf 1040503) (lf 1008889885857513496) (lf 8707655926492527198244))))) (node (node (node (node (node (lf 1106053) (lf 1153022670682914852) (lf 1106053) (lf 1106053)) (lf 175926223028280) (lf 17114783975) (lf 900803493190025240)) (node (lf 113810124972175) (lf 62127843385361) (lf 3440961) (lf 1008898681950535720)) (node (lf 1368227) (lf 761931) (lf 107212047908880) (lf 1080977167783411776)) (node (lf 62125695688749) (lf 108807456308923179341512744) (lf 8264825971336519286800) (lf 129751902421006))) (node (node (node (lf 1122437) (lf 1153049059767681072) (lf 1122437) (lf 1122437)) (lf 13893181639) (lf 2056427) (lf 7822320290746845429784)) (node (lf 114908697059465) (lf 132506252353681) (lf 3375445) (lf 139646432821292)) (node (lf 26940786663461) (lf 778271) (lf 900827138461597726) (lf 17181696012)) (node (lf 63225610002451) (lf 13429734148749317144620) (lf 79169132527632) (lf 16375922726))) (node (node (lf 40134926016521) (lf 1695947) (lf 141304358904033) (lf 1080950779504066590)) (node (lf 3691241495) (lf 974919) (lf 3228003) (lf 1008922871206674476)) (node (lf 101716168319113) (lf 1892581) (lf 113260637044780) (lf 127552476479496)) (node (lf 3825655833) (lf 1974385) (lf 927820693310537744) (lf 104465953177656))) (node (node (lf 7379454317793297612932) (lf 100949364644899552838074382) (lf 3522841) (lf 1144001175226941470)) (node (lf 12416393353) (lf 1777753) (lf 3187075) (lf 1144037459110920238)) (node (lf 59926403964941) (lf 15638241477) (lf 954876383787122766) (lf 1998860)) (node (lf 137451705614506) (lf 9445818463007429755056) (lf 711652308303462424) (lf 17181802604)))) (node (node (node (node (lf 1138823) (lf 8560081975002093977638) (lf 1138823) (lf 1138823)) (lf 565315) (lf 206716105719864) (lf 1143997876691910680)) (node (lf 927828394321764490) (lf 16174948559) (lf 3547567) (lf 1008898681950552104)) (node (lf 3020234789) (lf 1007691) (lf 107212584615960) (lf 1080987063388209216)) (node (lf 35737416605737) (lf 1080992018976014504) (lf 6715326490739862650896) (lf 1098975075631497230))) (node (node (node (lf 1613957) (lf 1098992671039029310) (lf 1613957) (lf 1613957)) (lf 8486430125394151096454) (lf 25502253148) (lf 9371900836136794882072)) (node (lf 936845489248256136) (lf 1728707) (lf 3539285) (lf 1080963973643681836)) (node (lf 57727649128487) (lf 1826975) (lf 1008895937332641822) (lf 14966784056)) (node (lf 20669988900) (lf 1957999) (lf 1080943082922672144) (lf 129753781469226))) (node (node (lf 84122371432583) (lf 15906513099) (lf 3162371) (lf 954849988058660894)) (node (lf 10671546515) (lf 1777875) (lf 3178861) (lf 900819985864507438)) (node (lf 6789194545579406164104) (lf 1876131) (lf 109955995164718) (lf 17180983304)) (node (lf 466969) (lf 13577312605488510795824) (lf 1143993478645547024) (lf 16376070200))) (node (node (lf 11476787339) (lf 8781650092566125297862) (lf 3309861) (lf 7822347315643144585246)) (node (lf 10551960965571011592206) (lf 5973385241) (lf 3441021) (lf 1008906378532094006)) (node (lf 59926403915789) (lf 15906676901) (lf 1144030866671910996) (lf 828752495148040204)) (node (lf 69823350956087) (lf 16443654372) (lf 9371657641756916432920) (lf 8560036937906308562980)))) (node (node (node (node (lf 1204363) (lf 1098975077510545450) (lf 1204363) (lf 1204363)) (lf 1613893) (lf 2056315) (lf 9371765728147973521432)) (node (lf 44531361898509) (lf 16174948553) (lf 3342661) (lf 1008898681950699560)) (node (lf 125355399856260) (lf 2056395) (lf 927848735823216664) (lf 8855392028460266979400)) (node (lf 62125695639569) (lf 16846266603) (lf 7822131135164449013776) (lf 93469494558756))) (node (node (lf 9597689991) (lf 128107132035209) (lf 14093884496544365527102) (lf 7822176178857304195102)) (node (lf 1745043) (lf 12544200349672429731908) (lf 3408225) (lf 116553870213164)) (node (lf 57727649128485) (lf 1585320401457348696) (lf 1144021518340046878) (lf 134154580000816)) (node (lf 135802102669479) (lf 69826438094895) (lf 954842291477266448) (lf 104465416306736))) (node (node (lf 84122371432581) (lf 15839346884) (lf 3547567) (lf 819741997895434270)) (node (lf 1253401) (lf 1777815) (lf 3482023) (lf 113254932676654)) (node (lf 25841543503883) (lf 1990891) (lf 1008906383028650038) (lf 11006148620)) (node (lf 101717107875993) (lf 141303419363537) (lf 9371873810140984098832) (lf 16376168516))) (node (node (lf 25840603766799) (lf 53331750412361) (lf 3162411) (lf 9371900839435329765406)) (node (lf 105014031999119) (lf 729161) (lf 3359103) (lf 8265096208204882935862)) (node (lf 61026184060943) (lf 7047274535) (lf 5829855753602429288464) (lf 1062942977795899404)) (node (lf 69823216607263) (lf 16443539668) (lf 819738698689380376) (lf 1098971778572959780)))) (node (node (node (node (lf 1597587) (lf 8560118009296671146032) (lf 1597587) (lf 1597587)) (lf 15369576645) (lf 17114816755) (lf 1008889885857677336)) (node (lf 44533509398537) (lf 16174948497) (lf 3408207) (lf 109955994992684)) (node (lf 819747502366670982) (lf 761941) (lf 107212987285534) (lf 9371954909019137376334)) (node (lf 16107577512) (lf 16846250155) (lf 756683905188560912) (lf 129753378816036))) (node (node (lf 13356032135) (lf 8560262138234951729288) (lf 141304358953199) (lf 900806791724892190)) (node (lf 116558434287748) (lf 1098997070630109380) (lf 3514795) (lf 927851479636181036)) (node (lf 101716705222823) (lf 123709958062288) (lf 10939121708) (lf 91268592222216)) (node (lf 1515577) (lf 140203907735759) (lf 7822239221555506102288) (lf 130853695766576))) (node (node (lf 110512261177481) (lf 100949364644900102929465414) (lf 3375385) (lf 927828389891932190)) (node (lf 10330573028832560988168) (lf 2023623) (lf 3449251) (lf 1008919572671741998)) (node (lf 26941055131661) (lf 7315726437) (lf 113262784528448) (lf 12348489740)) (node (lf 12416516248) (lf 141303419314385) (lf 9371954874934276915216) (lf 17181573200))) (node (node (lf 87420906365067) (lf 53331750412305) (lf 3244351) (lf 92363272060968)) (node (lf 303139) (lf 14564368585) (lf 3539327) (lf 954873077803057216)) (node (lf 61026049777679) (lf 1908841) (lf 684626312492679184) (lf 855785088431357964)) (node (lf 17114325151) (lf 974951) (lf 1080947480969183256) (lf 1098975077107892260))))) (node (node (node (node (node (lf 1138821) (lf 1099008062457217060) (lf 1138821) (lf 1138821)) (lf 175926223028272) (lf 17114783927) (lf 927825091356901400)) (node (lf 711647915559436422) (lf 62128917192721) (lf 3473729) (lf 1080956277062205480)) (node (lf 1400995) (lf 1007709) (lf 734173610880778264) (lf 1008922871206674496)) (node (lf 35737416622097) (lf 132506789159081) (lf 8855121781696298680336) (lf 16375726094))) (node (node (node (lf 11074084997) (lf 1099008063262523440) (lf 11074084997) (lf 11074084997)) (lf 15503794375) (lf 208915397443676) (lf 8855337958876459368472)) (node (lf 96766755192968) (lf 8855446076609906933904) (lf 3391829) (lf 100059853537324)) (node (lf 31338833174565) (lf 1843423) (lf 927848736225869854) (lf 14966620196)) (node (lf 16308953267) (lf 16175177963) (lf 900799095143497744) (lf 96768432144426))) (node (node (lf 40134926082057) (lf 1925323) (lf 17249059056) (lf 1144001175226777630)) (node (lf 10671562903) (lf 581655) (lf 3309923) (lf 1144030862041055276)) (node (lf 101716705222793) (lf 1925349) (lf 123156241842220) (lf 129751499767816)) (node (lf 4362543129) (lf 62129722695761) (lf 954842291477413904) (lf 114361557975096))) (node (node (lf 7379454317793767399558) (lf 131405666967755) (lf 3359007) (lf 7822320294045380313118)) (node (lf 119309428007049) (lf 6510288981) (lf 3219847) (lf 1144046255204073518)) (node (lf 26941055082509) (lf 15638241445) (lf 1008919579315667022) (lf 2097164)) (node (lf 1564735) (lf 16846332147) (lf 7379409281792660979736) (lf 2097396)))) (node (node (node (node (lf 1204359) (lf 8560118003799113007142) (lf 1204359) (lf 1204359)) (lf 1614019) (lf 206716105588792) (lf 819738699360550936)) (node (lf 927828394321764486) (lf 14027448465) (lf 3178821) (lf 900812289283194920)) (node (lf 88255274378863047984037892) (lf 614427) (lf 819744752580083736) (lf 1144037459110920256)) (node (lf 35737416605713) (lf 7449976939) (lf 711647910256951312) (lf 1098992667817803790))) (node (node (node (lf 13221798021) (lf 140753864622160) (lf 13221798021) (lf 13221798021)) (lf 57729259970569) (lf 2089087) (lf 9372026936926361485336)) (node (lf 114361021636744) (lf 1990867) (lf 3359063) (lf 1144014369366392876)) (node (lf 57728185999399) (lf 1843297) (lf 1008913529518686238) (lf 1999059)) (node (lf 1499191) (lf 69826572574799) (lf 1143993478645383184) (lf 16375955498))) (node (node (lf 92918464454791) (lf 129756332376260) (lf 3252619) (lf 1008893184392413214)) (node (lf 10671546503) (lf 1827033) (lf 3342703) (lf 927841584031383598)) (node (lf 8560118009301034123428) (lf 1925351) (lf 123156241842222) (lf 8560081958509419560968)) (node (lf 4362543145) (lf 13577312604388730732592) (lf 7822320286348798918672) (lf 17181376568))) (node (node (lf 13624270987) (lf 8191291231262545068174) (lf 3162407) (lf 8265069173412979130398)) (node (lf 10551960982613777399830) (lf 6510288969) (lf 3473789) (lf 1080963973643763766)) (node (lf 26941189316623) (lf 16443547845) (lf 1144037461594194016) (lf 1062939679260966924)) (node (lf 35738356146207) (lf 16443654356) (lf 756688303235072024) (lf 6494019616045590200356)))) (node (node (node (node (lf 1335435) (lf 8707691958588081111082) (lf 1335435) (lf 1335435)) (lf 11953940565910847266882) (lf 1040507) (lf 900803493190172696)) (node (lf 26939175854089) (lf 14027399313) (lf 3424585) (lf 7822320299542938452008)) (node (lf 88859811120685952419553314) (lf 137453853360330) (lf 1008913529116033048) (lf 9371954905720602493000)) (node (lf 62126769446929) (lf 15906726091) (lf 8264852992934283558928) (lf 96768029491236))) (node (node (lf 10134560903) (lf 8560262142083443769540) (lf 14093884494345342271550) (lf 9371702681051725103134)) (node (lf 1253509) (lf 1531274456747122770) (lf 3440993) (lf 123151745286188)) (node (lf 57728185999397) (lf 1585320401457315920) (lf 92369915838504) (lf 140752455073840)) (node (lf 9076653869361651925142) (lf 110620845065368920025317422) (lf 1008885487811018768) (lf 114361021104176))) (node (node (lf 92918464454789) (lf 15839396036) (lf 3326217) (lf 8264961087021922041886)) (node (lf 1261038683667218440) (lf 1728711) (lf 3375481) (lf 116553870213166)) (node (lf 90068884478223274941366282) (lf 1925315) (lf 1008913531129298998) (lf 11140382732)) (node (lf 12416630952) (lf 141303419363505) (lf 8265096187314162008080) (lf 127557308317776))) (node (node (lf 43432789811215) (lf 62127843434569) (lf 3391797) (lf 9372026940224896368670)) (node (lf 122056462221454) (lf 5973286937) (lf 3383707) (lf 8855392018564662329398)) (node (lf 34637770743847) (lf 7449927719) (lf 684626311150501904) (lf 828759092217905164)) (node (lf 11732696719070564040734) (lf 2023543) (lf 83567179038744) (lf 6789194542823244169252)))) (node (node (node (node (lf 7158066364012550996100) (lf 8707691961886615994416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 15369674949) (lf 17114816747) (lf 1080947480969347096)) (node (lf 10035389090457605750796) (lf 132506252353737) (lf 3440975) (lf 116553870065708)) (node (lf 1035920284480454790) (lf 794719) (lf 819744752982736926) (lf 9372026966613175435342)) (node (lf 16107577488) (lf 15772246187) (lf 756683905322778640) (lf 16375906340))) (node (node (lf 1122313) (lf 8560262142083443769480) (lf 141304358887615) (lf 927828389891768350)) (node (lf 1237015) (lf 729159) (lf 3539297) (lf 1080973869248479276)) (node (lf 101716168335497) (lf 140752589668568) (lf 4496670764) (lf 96766150443016)) (node (lf 4362543159) (lf 1080995317913796814) (lf 8264961079325340647440) (lf 16376004656))) (node (node (lf 110512261243017) (lf 100948774286038799349235726) (lf 3408153) (lf 954849988058808350)) (node (lf 10330573028832560988168) (lf 1630359) (lf 3473785) (lf 1008922871206674478)) (node (lf 59926672416811) (lf 7047258181) (lf 116559171977280) (lf 13153894412)) (node (lf 1564843) (lf 141303419314353) (lf 9372026932528314974224) (lf 16376463464))) (node (node (lf 113809185431691) (lf 62127843434513) (lf 3350935) (lf 900812289283031080)) (node (lf 319523) (lf 15101272265) (lf 878288798419763216) (lf 1008916274136809536)) (node (lf 1450033) (lf 7584161865) (lf 7379382255796850196496) (lf 1062950674377408524)) (node (lf 140200551833759) (lf 974903) (lf 1143997876691894296) (lf 7010591500505180471332))))) (node (node (node (node (node (lf 1335429) (lf 140753864261668) (lf 1335429) (lf 1335429)) (lf 1441187619047669808) (lf 1144050111280365750) (lf 1008889885857529880)) (node (lf 7600770206283894702214) (lf 14027448521) (lf 3506497) (lf 1144006672784916520)) (node (lf 1466531) (lf 761883) (lf 878288798956634136) (lf 1080980466318344256)) (node (lf 62126769446959) (lf 1080992019110461640) (lf 711647908914774032) (lf 17181032462))) (node (node (node (lf 13221568645) (lf 8707718987882426777656) (lf 13221568645) (lf 13221568645)) (lf 13490512007) (lf 25502367852) (lf 8855364980474223640600)) (node (lf 114358941237384) (lf 696403) (lf 3424597) (lf 954863182198259756)) (node (lf 57727112241189) (lf 1827023) (lf 954852741804097566) (lf 14161412144)) (node (lf 3825623077) (lf 16175177957) (lf 927820693310373904) (lf 101166478721066))) (node (node (lf 79791760605864921497911300) (lf 1663115) (lf 17249059040) (lf 86865713938462)) (node (lf 10268893319) (lf 974871) (lf 3178857) (lf 1144037459110920236)) (node (lf 128105521225897) (lf 1990885) (lf 123158389325868) (lf 130851011411976)) (node (lf 532537) (lf 62129722695729) (lf 1008885487811166224) (lf 127555697705016))) (node (node (lf 7379454317793767399556) (lf 114912858300559) (lf 3440927) (lf 8855337962174994251806)) (node (lf 972878684850667656) (lf 5973385289) (lf 3391869) (lf 927841584031465526)) (node (lf 59926672416805) (lf 16443613413) (lf 1144027568137027662) (lf 765702099425329164)) (node (lf 35738356211759) (lf 16443662515) (lf 7600770210677578252312) (lf 6494001601647080685604)))) (node (node (node (node (lf 1335431) (lf 6789194546121779052586) (lf 1335431) (lf 1335431)) (lf 1630403) (lf 1693418338057388088) (lf 7379517368183718068248)) (node (lf 927828394254614662) (lf 132506252353743) (lf 3195205) (lf 927833887450071080)) (node (lf 92370051022980) (lf 1007643) (lf 89620398735384) (lf 8855365006862502707272)) (node (lf 62126769446957) (lf 7315742763) (lf 7379409277394614468624) (lf 1099008060980822030))) (node (node (lf 2617319431) (lf 57729796874249) (lf 14093884496544902529118) (lf 756691601769955358)) (node (lf 1466515) (lf 1728659) (lf 3318163) (lf 109955995140140)) (node (lf 57727112241161) (lf 12986944728738600517712) (lf 1080971123556745246) (lf 2097375)) (node (lf 93696104730989123407855638) (lf 69826572574767) (lf 819734300642885648) (lf 17181261866))) (node (node (lf 110510650499207) (lf 13960298692) (lf 3482023) (lf 1080950779504082974)) (node (lf 12282224791) (lf 1777863) (lf 3441009) (lf 1008906378532012078)) (node (lf 8560081976655523119240) (lf 1990887) (lf 123158389325870) (lf 1153018270757289992)) (node (lf 4362543129) (lf 141303419363565) (lf 9371846788543219826704) (lf 16376119358))) (node (node (lf 13624500363) (lf 8781650092566125265038) (lf 3211559) (lf 8265096195010743402526)) (node (lf 10551960982613777399822) (lf 794713) (lf 3506557) (lf 1144014369366474806)) (node (lf 34637904994319) (lf 16443547813) (lf 1144037463741677664) (lf 792726996127137804)) (node (lf 69823350956079) (lf 134706416615636) (lf 756688304577249304) (lf 6789167521225479897124)))) (node (node (node (node (lf 1597579) (lf 1099008062859870250) (lf 1597579) (lf 1597579)) (lf 11953940559313576148996) (lf 1007731) (lf 927825091357048856)) (node (lf 44531361898505) (lf 16175079633) (lf 3457353) (lf 8855392010868080934952)) (node (lf 88859811084653856798556166) (lf 6510321749) (lf 86864371671070) (lf 9372026963314640552008)) (node (lf 132503030800529) (lf 15906726059) (lf 8855148803294062952464) (lf 101166076067876))) (node (node (lf 13355786375) (lf 7969930299079227113608) (lf 141304358985967) (lf 86864505962526)) (node (lf 1745049) (lf 14564368581) (lf 3473761) (lf 131948912050220)) (node (lf 57728186064937) (lf 141302345441489) (lf 107213658357800) (lf 9126903816)) (node (lf 9076653869361651826838) (lf 140203907735783) (lf 1143993478645399568) (lf 127555160834096))) (node (node (lf 92919001391241) (lf 1695823) (lf 3440913) (lf 8855256897381701435422)) (node (lf 1261056275853262856) (lf 1728663) (lf 3408249) (lf 1008916274136809518)) (node (lf 128654337392778) (lf 1990851) (lf 1144014371850010678) (lf 11408850956)) (node (lf 12416630936) (lf 141303419347121) (lf 8855391997673941401616) (lf 129756331606096))) (node (node (lf 43433863553039) (lf 44535523123217) (lf 3522869) (lf 92362064101416)) (node (lf 122058542669974) (lf 729113) (lf 3408255) (lf 8855446061760190873654)) (node (lf 25841409253391) (lf 16040911015) (lf 684626311284719632) (lf 1062946276330831884)) (node (lf 12819292319) (lf 974963) (lf 900803493190008856) (lf 8560081973902582349860)))) (node (node (node (node (lf 4630585349) (lf 1098979475959775280) (lf 4630585349) (lf 4630585349)) (lf 8412670170696942895236) (lf 2089211) (lf 1143997876692058136)) (node (lf 10035389090457605750792) (lf 123709085524113) (lf 3457359) (lf 123151745138732)) (node (lf 1035927981061849222) (lf 778319) (lf 878301993499017246) (lf 9372026976508780085344)) (node (lf 131953274978448) (lf 1941613) (lf 79167924568080) (lf 17181212708))) (node (node (lf 22541666230281) (lf 8560262142083443753096) (lf 9445881521099733975230) (lf 954849988058644510)) (node (lf 2080579607) (lf 974937) (lf 3162467) (lf 1144024264971190316)) (node (lf 97318121808009) (lf 140752589668560) (lf 10939269164) (lf 101164197019656)) (node (lf 466999) (lf 1144046262788374734) (lf 8855256889685120040976) (lf 17181311024))) (node (node (lf 6198790635083801870468) (lf 100949364644900102929465358) (lf 3424537) (lf 1008893184392560670)) (node (lf 1261056277933662216) (lf 2023575) (lf 3506553) (lf 1080980466318344238)) (node (lf 24741897609229) (lf 7315693637) (lf 123156241842240) (lf 15570108428)) (node (lf 1466539) (lf 141303419117745) (lf 711652306961285144) (lf 17181769832))) (node (node (lf 87420906365063) (lf 62128917192777) (lf 3375425) (lf 927833887449907240)) (node (lf 352291) (lf 15101272217) (lf 79167924494352) (lf 1080973869248479296)) (node (lf 35737416622125) (lf 7584161833) (lf 7600743184681767469072) (lf 96766553096206)) (node (lf 1441187619047669808) (lf 8523800631) (lf 819738698689396760) (lf 8560118002699601379364))))))
set_option maxRecDepth 524288 in
private def p13383 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x126620e82008897112c24c449589b612521d8c3b10d310ace15382b2909f0dfc1c086bc899f136426d84ce873304141cc47c980b20a8405541b3865206ca0b6c27104f605b4358445989161162021c0f300ca010c3a744f5912a115a1b2c4f50931010e01f80430bed037e082836481ab037c16080d48f43225424142bb85520aea393c38105e6010c110827704611a1e21c820889a3134c26840ed864603b22cdc40d09cf166c27340ef8646061403980ef04091a1643684808c5f0bdc31744f389e61032341c32110f51a0612183148cff1054256467b85ee02fc317c0d90bdb1244206459b89d2135a29bc89f0811119615382b4867b0cac43e40f381e618bc19e85ed017e19ec29b846505f221ac34044658cf603cc317884f0a6e0c9419d82990b3619ec079862f067a17b405f81cf064621dc27a8465111906ce0fc81b289130b04163840c867b19ec29b81c7064a0bfc19e833b01e618bc14c859b0912080c10481f10f41122624084e9094a02dc24445378cf61a0c18e82ef06320ccc25a84db08be14dc2f681cf01e618bc33ec0bf01b103ce07980cf0cf914de18e867b05de0c6419980f3019219f431784b90976121c0e385368cfb03cc19588988cf3215c1034677883a081229bc84f040514d602c883689e720cc26b405380a6012c00e44ad863a0bbc18c885e89131a04164c2a705d20c6c15a429f89ae10320ecc88109a905ce27a84ad059103ce33c867b038203cc31781e9053e07643e681730912110c279868689131a1424488410cfa0e241be87c682e719e433d81c1053e07643e680f30c5e214c2f682f703d2030c191868310f2081c2238319087a0ccc3e484b109ea19dc232817301e10a7e29a8683064a0bfc33c867b01e618bc19d82970d0a07041fe8537081a0bcc33e829f03aa122229bc1e90382136426d848310e114d633c867b01e618bc0f480c306460704177889284cf0c5c43440f38cf219ec0e0826703b21f34079888b0912110c34381eb09e7105427944898b3619ec342819f032a1ec221cc48b0911099e195867b0a6a14dc06280f701ea03cc17f833d067622a42cd82970d0a067c2228195087a10e439387bb0cee0c541d882670cfd03ce44e80f3088d22a619580c501ea0f6c03d8874913b19e433d81c103aa1f3224fc4d3093d222e195867907fa210433e82f3053212bc19d868105a60bfc15380f50bda020c060867f063e088416484ad09ea135441847c3808203723d0c1950d0e110c342416d8776088c121826a82370a8c19f40f38cf219ec453888b0cf219ec0e08535018a03340ec87c30f9a03cc33b811b113a1e043d0817b02da1f241ea87b0914f0cac0fd80f6914b0bcc1be840e91470ab418a48a180821cf244fc2c30461227633b867b0d0a066c0c387b091370a6419d489983ee03da073c0a301cd11e626d8478912f12d444ac4db08bd2166059801c81db21640764893840621e623f848709ea12ec23284b901da0c1c199485583d613ce43c887e883b2154279441b883a106c1ac48918652107c0fd84408577086415d4469851a090c12740ef890e11a4077488f85520aea033c4bb09710196032800300cd223607880730ced222e0f3867690e321c410348678642219a1edc0cd07b5222603d80f490c70bac1538862910f20bc1018885897212ec243486590ca1292441c4b1110313d4279487f86420ffc0f5843090fb07dc439487b886221e627984f510ef11fc10148678632214443384e7057e13a4259833290eb02d4058801c90e7033c07b4871830e19da437c325067921b627484e690d70bac153831b038a218a254c4a9097613bc21444a18852128441744a789b6129a434c2a705ca0ad441a882e90cf0c8420a88510862139c432c4e909ed218e15a80d910c31294274845c90bf10a419984a18942139a42ec075013d11a625d846890b712e425d84de90b3080c42bc46510ab13d423f41b5819210140da485383d207043e14851882a10a2427c1ed0ced130e06280f6895f0c944264379839e0bdc06e41b3883e101421f403b820607540d982e106f200ea248c4df08a712ec230436d86da114a01dc03b023911ce257849088db089c00e446385f60b82229c2b907e50e461c883a8889713d426a400188960002086c10102190556229846280d30e3c07f806908e605521cac4e308d90e4e1c9839506290d961cb815682270404089411182020d94088400d801a089c05d83010479043e080810e889b1134261834087330e640ab4473874611cc27184ca909b0be419d408d89ea1192045c08b00160232425c02f06e6045a424c107015e0072423c06f0629211616682cb00da0c52228c20709b2136c241444f89ba137c2278451092e118411882c501b5210e269849690830c9417e829f067520fe2f2837d0bd10f6e03f80f487170f6c1c4c38b06860e220c4c18903021ada211c32505520be41704421801a000c05d426d864a0a24121826c877b0e641de423f884610841ac4239847e0b3c11c483d82020dc4089483b80e620e62f080770bcd20de18080e6906b12cc419c4e90949128627484b28783114425043bf848609321a6c3c1069a0efa1cdc15707360e7418a438786c20e1a168c2db05a2017411d483185ee070c206482f863a0b9418b8332865f0bc4197410d8052044a07dc0fb0219) (ReplayFast.packedGroup 6 0x1adc138822301e9127635983b1004e0bfc11582890d620a9c2d18075063609b43578221052e1adc173827108ca12742514285850a03aa24fc361070e0d3e1a783ea8763009c05b83b087cb0f941f5445988b213c224bc41f01f1122e0df840c88ef0a6c12843b187621ad2234c243016a11a412883a7043d0ffe2348243077f087c1b4825087631acc41784b310661acc18b82e508c9047e01c811e866b0a2c1df431d87fe122a186c49f096d0a16162825c85030c34075422380e20ec413041fd839610320b6c4f308c9035e020831c804f17d406b8271004e0bac17886b3095e1ad2013c1fd0d6e09c401385a302da1ad42578193045608cc35986af059e110c18d82770d721ac420a83f90486067c1d583cf085e093427b8213097d05b613880270b460c64140827b0d5e1ac40b6822304861ae40cf8415075621a434c84b1110210bc21983ff03e6125a0fec271004e168c14282830d6a07f435740d78bea0bdc06b86b3066a128423b86b5098b0a5c25744778bea0c6426243358bea1adc250847706321ad4136833488ef128435b85f508ee0cd635781cb06fa0cd42084467912a119a23bc26d08ed131619884b5086a072c20682c7065d128626c86b5063211de2fa86b50662062625a8435112a131206bc5f50636062423b84a101ad11de18d80270b4617d402086af032611da0fec2fd0455062601385a30bea136c1f086a509c6033c07b81fd088a1a640ce81890f7d138e26d831b0bea18e405f80d781ae119223bc4770d69136e23e86b509b317d401385a3008209b435743ad882a0fe41d644d3817e10c603a8430899b107c02144c5839621f21d6c3ad085d130e43080d48983072c31744bf90660aca25dc40501a20e4224ec3b106ca0982035c06b0731119e233849d08610f861f08491056910961fc83208813091c12743e18182070c06e4339867213221c8c02300c10c761be8536809b0d9c1d44027809a0c741388027095e0a9c11986b305c60e440cb84430d720c6c02a83f9082a128c41984a71102135c275842f081210941d5837b073e0f821c8c2a704e208cc16782cb04da1abc19286b704ea1ac4121819f088a10dc18a405586361192026c02707221ad418e82710a7e150425f86af04e61ac40cb80ad009a015425d44bf804e0e4435a831d04e217d402d83850472084c10c86b305e2113e18b844e87231ad418e82710d6e09fc13c86af0d62088c121819f08d2094410d83908977090c234825101520e9c03e8859043d113e1598833096621a218ec31d053217d422784a1818202fc24bc6a5067a18e2227c5f50d6a0bc422784b5112a072c06c449381960072247c3f90917105419043f385a603d218ec5f503960c721f6c243033d0d1e1f9834707d90c7618e85f5095e1acc14fc2eb063611944318833058e0a7a18ec6b5063a18e429f85410f8a122c359826f017202cc00e81d7019e21ea18ec5f505e202fc18e80d889170c5c2fa82f108ed11f618b8477866220d423240d790c2035a23ac43508e900b6016883c863b17d417b8895063911d61be8410863b12d418e444f85ee0c72068c0d1006e0b82218c31f09750e6e18c84a0866b0bd4227400d80060032191c105073501a60b18068831306140c4412f825e212a18ec31d0669045e07e8116822b03f408a42178416085a10ac20b0429097618f825c86430c8421840eb864603aa078c32301e110ce1908432885f0c842174263863e098a130c31f04c1096e18f825a84bf0c7c12f4441891611da19cc4e5067110fe272848e886b136c26c43db89d211d21dec47d09990d0623e8492867f138c19f400189c6000219fc4bf06810cee2628340867313041a0411981fa0462198c31d06610aee17d82ba86670c8421a42b587fa20c2153c32511350a3e19584c284df0cac1ed426b86ee0ef210fc20d043d047e081811e84670c9419f422b864a0cea08ec10302390746107822a82af04140ab419f864e09aa08dc32704dd03e6194844081eb0cac07a4065865603e2021c329087d009e0138332807f0c9408d40278bea03cc01380430b4600fc0c980650e96074402185a303261abc1c082f7064a110c35c83f9081e135c26e84e909a6125c39386b1051e213435982a706360ad20c9c32505fa0a7419d404385ee0744192884105461abc42683810d660a9c18d841109ae13a415a4027864a17d407986b706fe009c19b85a3033e00fc0c980430e9e208c17e823306710cde1928299067d009e07986b706fe17d401385a3033e00fc0c9826d00ca0e243a6426d85fa21e2013c5f501e62104357804507121adc1bf874310e60b3c19b87d504ea1ac413684690102009c0314873908221da429c1e501ef0cac07b416d865205b225dc0eb061a0972197c2f1063a037444b832e8973076420644a5865207f443943338bea0ccc35a445f863210541fc8852856b129415a433381e6074418c82f1063a0ccc25c84b50976136c26f845f10fb103416380d890af0e0442b487b8656222243cc32505220cea43bc0f30d5e1adc2fa8045064a226c2d1819f00ca064c39e4857808a0bdc0e88857058e118606e84610976137c2084871894a0b1c274845d01b501fe03d807f003921ae06288a690d30c74199485385de214a42fc4e70851215e17b81d10702103c26f84bb08c20352429c59b0851)) (q (ReplayFast.packedGroup 6 0x21a41878419082e12c425a808d086a122420680eb07f601c404c83830156140427f8338842b03b40f481ed038e1bcc14f860681f7086412a40218fb21f143da87d70faa0d1c0ed835b0562086409087d1047208540a184730f3211ac010816701f50e2e30186d7069f0c640c4418b86b60e0c0c583a284cb0bbc26c425b836621842244249817e16c2122c68709c108ee22184be80d303b40f481ed038e0ca420f823b068e1f94396844304b60bfc1dc8069062a08ac138826d04961f841d082450b421a9c0ca82e9063611941328208848b1f2c0e986b9071501a617f872d083e0ca418a822b048a091c124824b0ec61f4c3f0806902ae1eb2132c4390955096e11d83470e5a071c3e5841f01da079419481d7080a125c1d5826504b6055418a826d048613cc1a787d90cfa0f2e1e5827d050618821e5c57d04ea15fa1a7c4f30486091c07482710ec610841c880870cfa1d243c28091069d096e3f284430e5a107c0e3832904da0c5412d82430fb20f2c05f853f0e261c6413b85d68797189431382770b09099607681c704760d1c3f284430e5a107c0f6832904ca0554420831509e60a643ec82430cfa181413a860284cb1b7c14f8608847702dc34b826504da071c0aa80ed03d2079411d82f70cf9055622e889502aa21b424184e1060a08241e382be84771acc221823b092e101420181d70c1e1f2c1be83870f8d08ee257827107560d3c0ca82090906121411d84d1079617da1a7c57d0aea0df41d0834e84cb1acc22184af055203b40f481ed03ca099412d849684cb1014368425b84e2107c07681ed038e0ca41d58609017e0bdc18a824104ca19f4317845b08ba2254161836507b621b4241825b03560c1410481670d811a5e14c84ae81db071c1018483086a1224076447587aa11d21e0c3c1090d0d4e1c487dd06a61c4c1c0869687171f2c3ec87dd03a60e2a341c3f903e2105434146f38de6111c0fc88630f9d21e61dd885886a70df41a9487783921a32439c1bf0b71218e0f686dc90c3111c1e98859880a07e424b484f837606fc29a80c90dd51146228840c894707c4251484d832a082220ec1850839128e0f6860a81db080c076830789020c1c18784a288db083c236484b90da0c12423c18d0d4520f60c78208906f0e7c18246e386fa0f322d8c04100ea0884233837888c30bdc020837d08c1060e0c185b0807f110c01f46cf908e0c8a34ac3fd038210322f6c1f10bd917d60f681e90d9d17b60f686e287930d94131434f857e133c1e4414f85ee13bc2758453086a03740a782be86870d0c1a7440786920d5c1f5435186a20d5c20382e089eb0ba40b6447580b217d204fc4f5013d118e17b85ed07cf0bdc05f80da86ff089c231435386fe1a5211dc2f308e902ee01480ba80a3089c028823a868b0d141a983ea84bb01d412e42cd859a0c521b7c3e706dd0dae35984b882270dac089432187f20c8241ac10b035520c6229867c904b07642474083810603d20c4c2ef031221a240bc43509170ff4245436f86de0faa33cc881091d18a633e88970c5110760f78499091d0ebe0c383f9075e07bc20e40f180e607b433c80f09027063410446ef816602e400e46b787fa0fe437742e1841e0aac170451f8552004a208c6b70822059c0ac8816882320940b0881288170ba420642bf88160afc208451d8a3a147c00e4623868a188a167c2d304550a86167822a81570a8405543f387e608aa1f0c2f707c103be0f680ee889f0b942274823882a21fa35ac0250d6913ce17b84f280ab0bac02a480589a20f32231c2a908c51fee139822104b5166e1fc859b10a11d2e106835706921d2a3f9c3550692094c1d4877d841a084414d824e8e9f0ba4232474d85f2223a3a5c3eb111d1d0e14c824e84a70834108825288570ca4155820f080a10aa369c7750efa05743b8442b81920b82213c19107950c16213830508550f2e1d083ca88fb0bbc23e412f80ea1b6a07ec0fd025d1076103841d066501a61af806882331b4c03a85b0822f00bc08c4031806205ec1ba81168b3b02642ce439d85ca0e72393c2ff10dd0ee617f82a684530ecc219419f877208a40cf42ed85da09cc198430d861a096a217c3f9085d1ae642780f28d6f1fcc402815d0ff51ad609f810e821b0dac086411f86ee047a359c2f910dd1ac611a8149046d1abe17b80d88d4b0d9c1f545a3870a08f2217c40d03b210ba03fc5a300fe019234cc1910f7118e614a80ac8c530bc443440ab80b602aa311c35307dd17d615080ac8b47032c07b4493819a124a279c2e905e6188a159c4f30565150605f853f8636218a29bc31b095312a423244f787fa1302278c02909d30dbc0894013800a004c05d44db85de136a272c30510d1138e441833089b70ba417b8628829f00f41bd814e862f0c5c0b640af815e02ea25cc3470fc90c8620a84b906411366206885b06610ad617b82b489830ba418d816c897f0a5c119405d80ba074c0648836856b0c6415a8868896f001403044a390da10a2250c3af066512761088314873b0c5c198406f873a01bc0ab43b183960cee1fc840c856b216c15a42e7867611cc10b428180ea0a0412f422387fa03042604027804e02dc11141d183a20b82111c3b104da1abc35982e70636127431c846509460d9401380c5076209b435782ff04560a243588221052e) (q (ReplayFast.packedGroup 6 0x18ba015c29f0e110036010800d005600e4427829500b20c042b0855f016e1c1418d82e9036e0dec11c823d0426086c16a82d9044e0894159887507f2091c386841b062900e6010800d005602dc38282e906361bf41648833094e135c275848b00761bac3498057004e0c1442883a10e1a1c2c12d8218801b00ac01080e9016e009c3f9807d08fa0b2413884ab1066129c22084d709d60c141cf83a104a20954123824300720164053808f00b2031c006853506f606ec0db403985de122c13880b1016a087c1a5837106c621d402980ad014e00e4040819702a2074c3764081810209cc01d868e810321dc41a868c80fb1fcc05a80b7068e15740548059052a18e4053810b08921c1c41682790e0201f404088748217009c0cb8691021e0724085845f100e200438483d510b20752054c027016e0c6417786fb01520cc425984b510da10d44288305091600ec38483a10dd21a4412d87070167015c10c40a984e21bec13f82730e0e11a4380403b839200ea015c0210056186c17b80210056072c01380a9068e1c1418d805502da166c25584a707ea0ff4386844109d61bac0fc849703560c140d9816702d611241ea8778815300840158027039602a4385824900b502a605c80210056009c0e585610abe0a6c054819703b61a4c08780b281530a6c05680a9007a00cc1f386ef08ba091c436883708ed013e2478865059100ae10a80210056187401383a1060a13bc03380508057144418c82ef0536009c02786190026108416484a91066129c209841509ae13ac30f848b060a0ca4306839f043a07e412a8311064600ac42481e2809f009c14d80b9009e065c0ed85ef021e0724059c10b1002200c1b683d704a9013e05985110a1e0c6405680a9009e00cc30a86ef048e01f410e813d0c2d085617781cb042908660cb80ac809f0a5410c8639009e102400e413d827a0bb2132c39f0da6058c0b4880e83130df40c4424989de13ac229843507ce0afc01e837b06fa1bf414a818a843b0e7c1d084770c39085618c862882ab1394212414f877e093a0a1c37b057d04f642584b281d70a5c11540958f42082202dc3a10609014617780d080770e0415f40218076008410a84470fca02dc1a3403b8042085422384b90042085422381c701da1a0c3e687e503ca07b40eb81db080e0d0c02d860b027a00ec10c82fb01720a4c1c284090d62014411c82dd05b6087201dc2f7017e008410a84470fca1cbc0e38683028600ec3ed814f02aa034425684b1096a12f4187808d112a10e40758379012a08220aac2a90e2a09dc18a82430e35053e15485db0b9e09cc18a82430ba5050e17b80bf038e1a0c138828b0286053c18c80d104ca0cbc25882c3008202341b284d30e21053e38d82490e29050e1a785da827b02fc3e68683028604f410c82fb0172102435880b308da1abc0aa8570827b0bdc05f87e50d060e1c09e87df01a212b425884b3096a12f4187808d10da225421c80eb060a0de41048095078e17720a1c0bf0d0609c40a182870cf61abc161845b02aa02341b285dd08621c720a1c0bf0e5e1a0c15482a5048604f42568413062904f638f871508c2176a02dc021042a111c3f28343038e1f340ed80ed03da1a0c30580bf00b60a6c0cb80ad0292050c09e83e3029e20da02dc1ed056e0aec10c805b0c72051c11c42bb8fb607b42f686e504fe1b6215bc295070e1f7c372837d0db10856010821505630bfc393824d849a08aa10ac26d056213cc10a81c701da07b430580bf0a7e1b82158c4af0d66093614b8444842b071c10a421d827a21240dc421583e20c820dbc31b057e135c419874e8317086411c4189857e139c18240fb85120a841f640ab851208aa034c7cb093e1f1a01dc31307ca08741b3824c8043071c03480ed03ca07b40f48021078611240d987cd0fca13340eb81d5068e10041f5821d06c20b443ef837d0d9500860e3806901da0084179803b01560fd420684df00ce03442fa40e386160c0c21440d1863221a2055c2f303d207b40f284cd092e11242fa83ab07760c6425686cd10d20c2c1108273061900ee20f81c700d203b40f281ed065210140d9825b092e11241d583bb07aa0f3c1e8803b016e0d1c3e587d90fba074c1c0868904e61a2a01dc0ed03da071c0558607007602fc29f86dc81570bcc07681ed063212b4434830b09620d943fd81890c0900ee15486db0a9e153418a8247007609dc2da8255015a1bbc15b80d080771ed43eb86cf0d3e05743d44021838e01a407681e503da07a4074802100761b2c05584cd092e11242fa83bb07aa0bbc18c84ad0d9a21a418784b1096a023421a848901d601c403a87c90b5d02ae18082db07ea100426080ab01f60d1c37a87cb03aa038c2d140fb857608641f58361046902ae13882930dee017618c826480770ca420281b304b6032424b844907760f541db83d101560c0402e80fb068e1cb43e587d90f7a1f7423a803b01161e8c3c2812b0b3903ee064837f0432047411c80e3036d02ae2a4854b0dae0bbc18c84ad10d2106420b84b3096a12f4436843508720c1415f840d04120d6c1fd833f0996131c0c5402180d203b40f681e9004217d41a785fe8043071c03480ed03ca07b420281b304b6125c22483d5079e0f441c5802101f60d1c26d87cb0f7a1f843ee81db06b6048410a8319095a) (ReplayFast.packedGroup 6 0xa8c257406d87fa08d202cc26d00b20bfc03680eb0d7901b602c83c304c1016613680590d7a08ec13686bf00b21af42fb8027039e0bdc07582d3064200840f280f70c75016613685f700b218ec05f8027013e16940ca832d039e03c4088405984da016403686ba80b3016414480fb046608ac21e82d301ed01b602c809f04ae0c94453841f03f60b5c066831500da019202cc02704da17dc19680590d7d027e136800d0c760f0c15a409d8cee10ca02cc1cf02e5012601085de808f01d413b8221017e119c142402f901a04cc4044025838a0a0200fc041013e0a12000c2bb009200041608163005a1d72000c2bb0092000416081630ebe0b040b1839f00b209a2000c2bb0582011c000822d0582057427887bd0d6a1d22000c2c102c605743ac800104260e7c12a81990536066a000c2c102c60aec000801f0ea600940b1813f0e6d00960ae80250e79000615d82c102ba058c00087590ea60dcc01740018582058c0ae875900020b040b1802f05760126160804782c61d4a017c1390ea90006090800101fa0d7c160816302ba0aec39b8025027e051415b8217091a0e540df8114804b1e5401284e90f790006090835f0582058c1c7815d01fe0aec0a9817702f205d4000873702160f0c1e2802f027e1d4a017c77f0f761ecc3da823f04b9000600084c9087e08f2000c02f06be082c117823d050e12341a083f7072a000422a81170092011c06081a3038602740d7847908ad03f6116801f01f90b0615d879309e21eb2087c025021d0aee0b0816b0ead0ade3cb81610f4d0ab6156875702b21d4a156c16502b61e4a152c2a502d2058c3d242a58f56056c3dc42698eb21d840ae8756846308c4142425f85d614da103c185040906ee07a8011002e0222038c6ed00e211240dd81c70f9906ee03882ad0b7e1bb437b82a5097a10e40dd88130d5506ae103867908fd01c615b832b055a16fc37681ab05761be4061841f114e07ec30882d305ae0b7c032849704560c5403883ab04d2073c13882410de208241e0825e85770ab42df86ed057607bc36842bb882a06ac102847f110210cc1d580fb0de20ecc36842b7856e1bb2156c6ed055a0ade0108656855b0ab437b82b5854e0cdc16988a708890ab615686110dda0bc406884bd0872071410486ab02fe1b42156c0b704c2112425c42a581a220bc17886f5016e1842130c7270186111212ec269069908f61ae823c8307072c27a4173875e04420a0c107020a078a061c3b90e4e0a540a0826d07720ab4152829504e21c9c221828910d6060c38186ff0cc2030c24d8833016e0b2438340c38b92088417980c30dda01d413083ab10b1030e18f83fd0186122c26a836502e60c2412e41838306009a156c86b054a0ee41568195030e00842c442ad90d60a9439384430556061415642b38042190a156c0210c9d0aae010859680db01b404442a5816e0d1c3de414982921e520e8c1630fd905263d2815f0eb105061ef819c82231a7c0a086a104da1a6c08885f106fa009c0e781d10d3a1a5c2cf819d0082065442b873d0f621edc0a480f283a304442f881cf04da1a6c0a086a106fa0afc26b883300a9050608885f101d608ec16982f9004e1a8c34e8021039e0fe431b840b10a62092088c0e105fe21bc0138445004221ac31b40e185fe03aa02cc1410221012e025805901c20742128c1e10d9d051e2e282510bb216cc0f7814710ce175211cc2f110d212f421c823884a300842c984a50b7621ac2c08147056a17520a3c1470b260a940764147867a16ec1fe81c10556175c13685cd114a112c15585d7067a16ec1fe81c1064a229426a888104a2176445381fb083e0b4c16b82df00ca03e40a38315045601c41d585d1048209c412f425187fa0942155c33d0b7607040c985cd05e608ec2ec81eb06410a960f685b2852b0bfc115429383ee0a3a128c2510b650a3606780f6850f082c173428585ea1f0a140c4c300a908fe3dd843d0f7d08be1ad8373045e0f141c140fd86ba08fc07e423185820b14118427f8656086208ec39900160472095c7f50ffe04ac3f4426b85520ab41f8425183de1282124c40501f108fe237843f042d08f61168216847307141014235837e08d20ffc021004d07660ec8822816306f40ff408d86ca0234058423585d20c5a113c415037a2152112c0130075087e20486ee843b072c0df860c843707b4076421985561272103c1c7040d08561a4835707dd07261dd8448836f072c30e41838322060a0d5c195031a1aaa0cfc43502db071c206415584860a2c1284151870a08d20a3c3270d0104f613d807506ca0234187830b0509020619382430516067c19a83a7074a0202085c383042e10fc26440b180ea02c2063c2ef01a202d640b84b481630a04162826081530e840c883cc81030d6411f88a280fb05ac3dc4067877a11c201fc28d07fd00ae177847f090e22040338154801b02040158021001a187403e82e90636119425384eb00b6009a006c07d05d20c6c0158021001a00fc30f8465094e13ac428407d80fa02061dc800c80fb00ac01086190d2e0032034c40503f2125c0dc826b03c5014e1b48367111d00ee210808e8057003401580210072072c15382f904da0a6438386fb06fa0d1c03483530fba05240a380ac8073072c2a0402b8396003411d82a3095e02fc010802b07f2)))) (q (q (ReplayFast.packedGroup 6 0x112093c12703e6059c36a412781ea011204dc41507f2217c0b6404f88860ac404d804f0036110c14b81c7095e0d1c19e81d7103e02b409f409b809e064c14b83f9095e00c427981e5091e067c27c404f81c2026c00d84430042013c0908598809f064c04d8443004219a42f5801b0082013c39e409b8036026c090c2a30159026e00d81c7052e12bc1a387bd0e921f6404d817b028d038e1fa84c080eb01d4071404f830a194200dc01b07be0f5c027411b8636060c19e86b681eb0fe40ba848e809f08ac16584af064a009c1a3825100021f82022c61f009e186200dc3df0886006c0228295032612bc279803102fa03d40e781f702330d1c0eb87ca81eb079409b81f70c25011601881e502fa06aa00dc01b07ae01140cb8155011501161ef829507ba110c07a8199108212bc00681730bd619a40e6819b008a076c3a840f5852a05f41fc8199108208ac01084af05c605cc0e6819b081e138421c820103de1784093864a80630b3c07b401b87be0f5c1ea8181032e006c1f9811b00f2009c11582cb064a1e0c1288000803706040cb83df07aa110c14a8031095e064c08d822b05a603d40d18021003617ac02086688037006c02081cf083a1922018c3df052a06040cb83d707aa110c1e184af023608ac16980f5034604843a387410e8a1ce412c838d00621cec09d873f039e20ec302401b8232178400d85e681bb0bdc0e780bf01b9068e04e81470042049c2cc411b8542046a0b9c00d0c6218d40b98632833700341c085e50cd2049c332418187be029c0cc417b86360ba42cd4179801612da08ec377023905de24980f482eb13e421a8086823320e42b9407982ea046403980790b8505d62c6865b00ee191a0a8c58f06fa165a029c05302a1059e20a825e81fb03f4163846082c7106420b81f507f60afc182847b06b61132071c47f0902120c1b2886d086a038c13182bd058605b20b0c2750dc504de0e08136829f091c0a7414d848a103209cc41f027102261418088813b00842b9403184b205ec018401b876607bc0c2814d0036027423f82c306160f220adc1e70c9905660f7864a82a30e4c1d4414d83de081a00dc677003505260bf85b4827f04fc0c28846827f16b40bf85b68087101420f81f9008504e60fd81e2826f0ff42284135914e0b4c153412984ea19aa091c56b0ad20072072c85b0d2901f600483270431012e072804a80bf01f402f879b02ca1d8203ec79500fa1d62078c0f10251044e089810b8246042a094c129026a05ac0e841358ed205843b74131888a08ca096c0b900fd04ae20f81e2825303c43fc881102be1dda093c31b082a073c1fc885f081500ae015820481f30a9413440dd812a0372021c0f907aa010a092c0010ec21eac0af879a81e7126418e402f829a00bc079406785960b32018c3750062019c1da412384ca1b4c0ad88148217099440e40f181e205940b4815b0fe103c6078876d02b21dca078c15d02ce1d9a075c36704d5039e154831481af042c06b87f502b61fba06bc16502be203a062c2ad029102d62448378811f06140c0802681130bcc06b4069883e01a2043c2f703f9017e0b381690ea500be017805f025604a409687f6805f021c0178131026a202a043c7e90fce04dc3f5405f8246049c078405d86560c5416b80f6802f229c16f88908013002407480e706ae005c1a48011011201742b08139027e107c1f4800d010e140c03a8791088a0a5c14a878d00be09dc2ac408980ba002419680e901ce005c008800d010e140c03a878702a2111a02ec0210013022402e8009011e145417b8561016a155413f841f0d2a07642b740b5867a0022044c08905a602d44378139083e111205ac08905a603aa044c009002e004407a87f30111023e004832b018a023c05a82ff067a0d4205ac08f0012031402e832b0ac215bc19e828f0aaa0d440f281c105c60c82047c86b00110176004827f082612b200dc3b303de0cca004c01b0012004400b805d0a3a05dc0ba816301ce14b417780b7024a02d4294405d82ea058c29680e70a42017407381630a5a05d40bb8179002e004412d81b310b207e4215808f0a360f54180852304e620ac3c6816f1041017629983f9024a071c02e4179816e08520bbc16301ce05d4296850706320bbc0928331096a10d41778151076214ca0bac0e702c614b4297827905de0544299831909c60eb20b1c13f0a42058c073417383de013a0b1c52905d204e4209841f0a66071c21783b30a35054e1d4825282a30ca420f8218824b09ec3be84fc80bf21041068009041e004417e8125053a017a0a2c20d04221d0a02fc05f046d04fe17c874a824b083410782fd053a0542073c0e7024a159a09cc3250431039e09c8563082a039c12f85128273083409c84070e9904e6092856701ce144c2b2813385e20344259886d082a0c642144125824a107c13f41258ab6008429240e78ab604cc2b380e70a4a07c407640e7824a159417f8325018a0b8409c8551051a03d40dd81b101cd04e60928565064a0bfc0628133035a0d42099c12501861592092c55b0042149414781e5024a219c2b341258ab600840fd8524822f10541cd41158bba19d403a871c816b02d41ce410b8eea1dac0ac877081ff079443340e785fe039c14a40fd80820df414188a509ba137c4218453046103c6092881a813f) (q (ReplayFast.packedGroup 6 0x9c0148641067a088c354402f8392111a014c21b0221009601280030d8500960ff863f067a031c3534023844e009a00fc79f0fc605ac3b2401d86de1a94078401b80e604ba00bc0030891004602888851025000600087e280070dac008801f002e000c1dc82a70d2e0b4c014801b03ca229c02240038022007c01280c3002e000c011861d0af600f403380270c2e064400e805a804b1114011c011003e005c2218297052a187c00184c50275000e00185e28023009400680250d2e007c0088841002e008c01f80d3015e0a9c1698443007a229c03481cb006e194a008c025001a009414c88410d2e005c011814f02620a9c16580d3003e0c94210802f00c6065c1918027067a08740eb8010805f014c3314025804a034c00f8017007a11140188033004609b4030802f07ea101410e84628067034c00f8017007a00cc0a38047050100ce00b803d003e0094019826d03960242019c0d30e0e06dc1404031802e034c0018025003e19842c681cb04da03f432c4025802e034c0188443003e1314012805301a6049a012c7090072198a00fc01f04c20094019804f088a005c02c8841054e0a640a2869705a60d1c00980230842212401f806903ae071c420800d0bca00ec2f3404f803e111400b804f006501661308445017e013e0fd801a808307e40dc403b84ea20a201bc0c105ee036c01ac4910915009601a80250066210400b82990d2e0d1c011803f108200340e7829f0fb204a43324035806600d400b4025802e007c0198035007a003401286970ce100d60e7803d003607941018483112a0352019c033018600d401d804f006d00ee0e78035006e00ec01080410b0d00ee01d8037006a00cc061804f803e016201dc037002e00f40e2884d090610d444a81c5016900de00f8035055600cc061801f038e00d401b85e901da07940f4841f00ce01c415982490c4e204c1d58074806f00cc061801f038e00d400b803d064a0a04136802107c219c403882a905f212ea01ac0330186005c001c26d000500ce00f8444803b116400e401f81c2007a018c1930005007e221801f002e00f40188033054612bc11582e3006a00343394035863600340e385eb00aa21c40c14033898a00c4221801f002e00f401a862b0ce6051c01986c4806b00f401a802501da128c01ac1c7053e17aa018c443003e005c0c9833d0006075c0e382a30036027c1f981e5014200c436284f70d5900ce0c680dc8063008c00881dd10321dec0b48165104e04343fe401f803e0bfc216824c803f00c4006801f085a11140e382a3045612bc171833b09aa22040bd8159091d00c62168445098a005c216844503260e4401983f9068e13cc14b81c702f61f640a687850132051a017c035006e108a00fc42d056210b42228193002e071c001801b013e079427983208023044c06b4003800600441c84003872205e4001800f006605da00ec27d10b9006e03280a30061005e0178017003a006c14c83b90262029c01d801e808f072c2bd403b894a0872017c01d004e005c00d8261036e072c2bd81910742017200bc0170d2e013c061802f094a0462017c017009e030c00d8088805300342f140178052013c061801b002d00a602780c3003a006c017861d0b92198414f870705f200a437f804701561c0a017c01d004e0e84017826d03121702017c01d004e006c1d0832500760be4017806a80770074013804f01860e840098421060a13b42688085007602340eb88590756109c04b80930e6d024607e829f0df502361a3878480d7067434c405d84da0c1430a84ed05060df4402405382ce197201dc73f0eb602443c0402f8552014a014c2f7005220c426f402982860a440c5401f8d2e00ec153401d8036007c07d801f0036111413081c7002f12940eb841f002e229c0fd807d02820174136806b019a032c0328247023e067400e802902960e24017401f8036098400d808d003d022615382990d2e029c01dc41f00ce211401d4041907a1a1402d401f8036007c0208059813a09b40338049079600840e3883f057e133c05440418036007c0e2826d00ce0104010858702a2163c2c8818f07420afc2678160808307140ca82090902120c4368435092a022402d8058803f006c130811b0036007c04a8041054e0a6436482e3006202b425281e502fa04dc0384041812a007c00d84450bf6129403885ab00b201041f0409580360acc00fc01b003e025407dc1350889025600f801b011b0a6434b80670215007e08d801b003e01c40de808d04da01ac2ee862d0e2e063406080950509023600d801f00e206f40eb826d055602fc39f80410042199a00fc11b00360cf4033801b04da007c15581c7011a02fe01085e8811b204c2418895090221b423f88590756023403481df00020c12046c2d3017a08ac14282710cce0234387401f8bba18b433a8131022a1c5c0c681c5017e09c400f406784860a2405580fb026210dc033411b803610b4222410b844a029a035c41f026a07ec252803100ca017400b81d7049601ac0ce810a809f111400dc04f0886006c08d80e10c3d046e14b81210cc612bc08d870882430a5c01c84af0e11006e070801b0242013c2218155052e00c425781e5008a0a5c01881e501e90556027801b02aa178c2c68647011e064c450865882ab0a5c0278443095e049c09dc60103e6) (ReplayFast.packedGroup 5 0x560048007068e0ae410f400f8e621c8c0b28734800f001c007850f069e0092007c007004a02dc133855c800f009401480070056071c01080b70a62149c071802e800f00ac0e381050032001c00a8107001e02dc09c833d024613dc2ab4029804a00ac0108029006e00c2014c3190a62141401482388063041c0828139004a0cf428681330aad00be00c8007002a040c083800f00da1474064804080570c64177809a8053079408281070255009e3d7879f02be1d92012c003020e04140128027005204e42954029820a041c20f81e303ca03b2013c0030abd0096001855f0ada009c2b6802502fa06ac2af402783e207ac295833d0aa50096011810502020312004c00906aa0d240a9400980120834108828b049d008e011802504ce00a2011c0b7005600a4018802700920bc40e280d1097a10e41048027004600a401085870a32145c047802e806300ac0188033004e071401482f101a212f421c8209040612d421a84b3106612c41b2841f065603a402a802501ce090401a8087011e05c40b78187058616ac13185a7018e21e42d040358052008c29e8539005d00ce0158027005215d402881c7097a10e401a8208806300ac0148027004617f417881c501a212f421c813f041100be0e282f101a212f421c8203096a10d4259886d0632021c21480c702c500ae0118029001a00c40178645067a00aa017c02905e2034425e8439004e071410181e5041212d421a84b3106612c41b2832d0652107c0a08055004a039c03e8241025a021c1fa82c3099a125c31b83ab005e05bc0194031801a009c01180290bfa142c28485df094a07ec2f885f300fe06f40f380b9006100de17780e500a100d604785f08063221c012402b818e1ab2011c02310ce00a2011c02303fe18dc0f78026804700c40128029004609bc20a802b05e203442588881006a020c43d80f700121bbc0f2853b0452150a01ac02900560bc406884b5112a02f406c81c5004d00ae0188025004602e401480b70a16142407f807e8047008c013803500520a4c2ba85f103de023c0154023806a00c40128023016e17ca01ac133005100ce131863c8063045c014c003006200dc01985f9039600a401e82f7017a033c06d80350d5100a601b80cf0d5200cc2fc81cb005213dc0124029819e1aa42a28547005216a401985f904de0bdc05c86ef00fe01ec0f280a502fa04dc013403781ee079401985f901ea229c3634033805216a42a28547115200c63208029001a16a2014c027005219040188111011e03bc1838204806300a4320802703da0442014c0290bf20444047886b0d8e0a3c0f282930d52009c0de80f28053))) (q (ReplayFast.packedGroup 4 0x1e2a004c0230006071c22384490012216405b8347000600840e38447065211241ea83d308760eec1db864d02fe207c399804b01590036003800d0006111c224802310b2010c00c83cf034200d408481c700a200ec259400d801a00840e38023006e00442c5400d838e000c2248009816e0d1c004803c800f00fc00184470892001c05b83470046010c42c825b10f200641e781df0822003403c808b0f121e2c0ae878e801b00e40564007807e000c22480410006001c32f806d0ca5001e00180070dd606fc27b400785ca0c6c006803310d2031c256844f0962084c09e80070dcd01060018041018e02dc3744041816e1c1201fc00310d6111a01ec1d50f9500ee1ed81a88073015c087403583be03c2019c5b9007221cc01980c3006a03041fe8033018618bc01a40398b8e031c2dc40338066172a01ac57b006a15dc19e857903ce000c011858302fe0bbc09b4035813a15ea019c67f0046000c2e38025067a16f40f5882309f610e40a480b0805f0aa415780ba805700ac3e5401b8036193403b866c803307e400c400589d2001401740318eca1f8c0b487be805f0d140ab402b8f3a069c3e040298e4a1cac0d38728804b000c2ca80210b8d006642c8405003204aa004c29b0165001e0038008803303240da81b903a60472004c0090101) (q (ReplayFast.packedGroup 3 0xc0868000800b008c0048005072e001c02683d901be002c00a4005800e0014001801e8013001c006800901d60942006c003000e13c40074009800600c2003c7e50007000c2788003000e00bc08680090f7a1f8401180f902d2078439086ce8007008c0018447001203140f0805f072e001c19486cf0a3e055a004c023002e0f5c0038009001a075c00b80030086111a006c12503c2077c037802b0052039c311801302ad002600b83df07ae00b412a40078006111c4358003000e111c2248021001a00240128023031a004432a815b0042000c09b82e9016e19ba008c0250006010c43c80190116006c0ef81a5003a) (ReplayFast.packedGroup 0 0x50006008c0138023000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13383 : (runProg 6 (evenMask 217) (s13383,get4 s13383 0) p13383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h60 h62 h64 h70 h78 h80 h87 h90 h93 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u26 Z2959 26) 60) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80) u110 110)
  have u94 := (R (R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80) u110 110)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u93 (R u78 Z1548 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1553 78) 93) 94)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s13383 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7451 u58 58),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1647 u30 30) u64 64),(R u107 Z3037 107),(R (R Z4969 u87 87) u96 96)⟩,⟨Z333,Z2067,Z3615,(R Z5321 u86 86)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u107 Z2277 107),(R Z3995 u87 87),(R Z5768 u96 96)⟩,⟨Z1204,(R u60 Z2648 60),Z4745,(R (R Z7058 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7676 u58 58),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u43 Z1789 43),(R u109 (R u93 Z3150 93) 109),Z5022⟩,⟨Z385,Z2094,Z3686,(R (R Z5427 u86 86) u87 87)⟩,⟨Z989,(R u45 (R u43 Z2394 43) 45),(R Z4216 u96 96),(R (R (R Z6040 u16 16) u70 70) u80 80)⟩,⟨Z1254,(R u62 Z2749 62),(R Z4801 u86 86),(R (R Z7310 u16 16) u80 80)⟩⟩,⟨⟨Z159,Z1890,Z3263,(R Z5217 u86 86)⟩,⟨(R u43 Z522 43),(R u43 Z2214 43),Z3767,(R Z5490 u86 86)⟩,⟨Z1028,(R u49 Z2505 49),(R (R Z4332 u86 86) u96 96),(R (R Z6773 u16 16) u80 80)⟩,⟨(R u60 Z1420 60),(R Z2838 u87 87),(R Z4859 u96 96),(R (R (R Z7351 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z189,Z2021,Z3437,(R Z5273 u96 96)⟩,⟨Z599,(R u107 Z2241 107),Z3864,(R Z5576 u87 87)⟩,⟨Z1102,(R u113 Z2550 113),(R Z4572 u96 96),(R (R (R Z6928 u16 16) u70 70) u80 80)⟩,⟨(R u94 (R u93 Z1501 93) 94),Z2889,(R Z4923 u87 87),(R (R (R Z7393 u16 16) u58 58) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7502,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R Z4975 u87 87)⟩,⟨(R Z349 u87 87),(R u102 Z2077 102),Z3619,(R Z5333 u87 87)⟩,⟨Z883,(R u45 Z2306 45),(R Z4062 u86 86),(R Z5778 u96 96)⟩,⟨Z1211,(R Z2679 u124 124),(R Z4770 u87 87),(R Z7105 u58 58)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z7757 u58 58),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u107 Z1827 107),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z5042⟩,⟨(R (R Z403 u70 70) u80 80),(R u109 (R u107 Z2129 107) 109),Z3713,(R Z5449 u86 86)⟩,⟨Z994,(R u109 (R u107 Z2420 107) 109),Z4232,(R (R Z6252 u16 16) u80 80)⟩,⟨(R (R (R u26 Z1329 26) u30 30) u58 58),(R (R Z2782 u86 86) u126 126),(R Z4808 u86 86),(R (R Z7326 u16 16) u80 80)⟩⟩,⟨⟨Z165,(R u102 Z1970 102),(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z5226 u87 87)⟩,⟨(R u107 Z548 107),(R u43 Z2225 43),Z3794,(R Z5505 u86 86)⟩,⟨Z1035,(R u113 Z2509 113),(R Z4385 u87 87),(R (R (R Z6777 u16 16) u58 58) u80 80)⟩,⟨(R u60 (R u26 Z1428 26) 60),(R Z2861 u64 64),(R Z4864 u96 96),(R (R Z7359 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z200 1),Z2032,Z3465,Z5284⟩,⟨Z724,(R u60 (R u43 Z2245 43) 60),Z3875,(R Z5666 u96 96)⟩,⟨Z1111,(R u113 Z2554 113),Z4690,(R Z6934 u70 70)⟩,⟨Z1578,(R (R Z2993 u124 124) u126 126),Z4933,Z7401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7574,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u113 (R u65 Z1723 65) 113),(R (R u60 (R Z3078 u58 58) 60) u64 64),Z4998⟩,⟨Z354,(R u102 Z2086 102),Z3639,(R Z5376 u96 96)⟩,⟨(R (R Z931 u86 86) u90 90),(R u109 Z2322 109),(R Z4084 u96 96),Z5801⟩,⟨Z1217,(R u113 Z2708 113),Z4777,(R (R Z7172 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z100 1),Z1862,(R Z3234 u64 64),(R Z5194 u87 87)⟩,⟨(R u78 (R u74 Z486 74) 78),Z2155,Z3758,(R (R Z5466 u86 86) u96 96)⟩,⟨Z1000,(R Z2457 u16 16),Z4250,(R Z6348 u64 64)⟩,⟨Z1393,Z2797,(R (R Z4816 u87 87) u96 96),(R (R Z7333 u16 16) u80 80)⟩⟩,⟨⟨Z177,(R (R u102 (R Z1993 u70 70) 102) u110 110),Z3337,(R Z5234 u87 87)⟩,⟨(R u107 Z558 107),(R u107 Z2229 107),Z3829,(R Z5528 u87 87)⟩,⟨Z1039,(R u113 Z2513 113),Z4488,Z6843⟩,⟨(R u60 Z1433 60),Z2871,Z4883,(R (R Z7377 u16 16) u80 80)⟩⟩,⟨⟨Z300,Z2049,Z3506,Z5299⟩,⟨(R Z749 u16 16),(R u43 Z2249 43),Z3879,Z5689⟩,⟨Z1157,(R u113 Z2558 113),Z4718,(R Z6961 u70 70)⟩,⟨Z1582,(R (R Z2997 u90 90) u126 126),(R (R Z4952 u86 86) u87 87),Z7419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7644,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u102 Z1768 102),(R u62 (R u45 Z3113 45) 62),(R Z5015 u96 96)⟩,⟨Z363,(R u102 Z2090 102),Z3680,(R (R (R Z5421 u86 86) u87 87) u96 96)⟩,⟨Z960,(R u62 (R u45 Z2332 45) 62),(R Z4195 u86 86),Z5839⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R u113 Z2720 113),Z4783,(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z126 65),Z1886,Z3241,(R (R Z5212 u86 86) u96 96)⟩,⟨(R u78 (R u74 Z503 74) 78),(R u74 Z2201 74),Z3762,(R (R Z5472 u86 86) u96 96)⟩,⟨Z1016,(R Z2482 u110 110),(R (R Z4313 u86 86) u87 87),(R (R Z6732 u16 16) u80 80)⟩,⟨Z1412,Z2819,(R Z4839 u96 96),(R (R Z7339 u16 16) u80 80)⟩⟩,⟨⟨Z185,Z2006,Z3399,(R Z5268 u96 96)⟩,⟨(R (R Z588 u10 10) u16 16),(R u107 Z2235 107),Z3860,(R Z5558 u87 87)⟩,⟨Z1096,(R u113 Z2521 113),(R Z4556 u96 96),(R (R (R Z6920 u16 16) u70 70) u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),Z2882,Z4893,(R (R (R Z7386 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z320,Z2057,Z3575,(R Z5315 u86 86)⟩,⟨(R (R Z774 u77 77) u80 80),(R u107 Z2269 107),Z3883,Z5704⟩,⟨Z1161,(R u113 Z2617 113),Z4739,(R (R Z6980 u58 58) u70 70)⟩,⟨(R u93 Z1611 93),(R u60 (R u43 Z3005 43) 60),(R Z4961 u86 86),Z7430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7452 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u107 Z3042 107),(R Z4970 u87 87)⟩,⟨Z335,Z2068,Z3616,(R Z5322 u86 86)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2299 45),(R Z4012 u96 96),(R Z5770 u96 96)⟩,⟨Z1205,Z2651,Z4746,(R (R Z7064 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z7681 u64 64),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u107 Z1815 107),(R u109 (R u93 Z3151 93) 109),Z5023⟩,⟨Z386,Z2095,Z3707,(R (R Z5430 u86 86) u87 87)⟩,⟨Z990,(R u45 (R u43 Z2395 43) 45),Z4220,(R (R Z6100 u64 64) u70 70)⟩,⟨Z1270,(R Z2757 u38 38),(R (R Z4803 u86 86) u96 96),(R (R (R Z7318 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z160,(R u109 (R u102 Z1918 102) 109),Z3298,(R Z5218 u86 86)⟩,⟨(R u43 Z531 43),(R u43 Z2222 43),Z3769,(R Z5494 u86 86)⟩,⟨Z1029,(R u113 Z2506 113),(R Z4342 u86 86),(R (R Z6774 u16 16) u80 80)⟩,⟨(R u60 Z1423 60),Z2840,(R Z4861 u96 96),(R (R Z7354 u16 16) u80 80)⟩⟩,⟨⟨Z191,Z2022,Z3439,(R Z5276 u96 96)⟩,⟨(R u74 Z605 74),Z2242,Z3866,(R Z5580 u87 87)⟩,⟨Z1105,(R u113 Z2551 113),Z4652,(R (R (R (R Z6930 u16 16) u58 58) u70 70) u80 80)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z2892,(R Z4927 u96 96),(R (R (R Z7394 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7507,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u49 (R u1 Z1688 1) 49),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z4978 u87 87)⟩,⟨(R Z350 u87 87),(R u102 Z2078 102),Z3620,(R Z5335 u87 87)⟩,⟨(R u26 Z894 26),(R u45 Z2309 45),(R Z4064 u86 86),(R Z5779 u96 96)⟩,⟨Z1212,(R Z2680 u124 124),Z4772,(R Z7116 u58 58)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z7806 u58 58),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1833,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z5046⟩,⟨(R Z404 u80 80),(R u109 (R u107 Z2139 107) 109),Z3715,(R Z5450 u86 86)⟩,⟨Z996,(R u109 (R u107 Z2421 107) 109),Z4234,(R (R Z6256 u16 16) u80 80)⟩,⟨(R (R (R u26 (R Z1333 u10 10) 26) u30 30) u58 58),Z2787,(R Z4809 u86 86),(R (R Z7328 u16 16) u80 80)⟩⟩,⟨⟨Z172,(R u102 Z1972 102),Z3317,(R Z5229 u87 87)⟩,⟨(R u107 Z551 107),(R u107 Z2226 107),Z3810,(R Z5523 u87 87)⟩,⟨Z1036,(R u113 Z2510 113),(R Z4387 u87 87),(R (R (R Z6778 u16 16) u64 64) u80 80)⟩,⟨(R u60 (R u26 Z1429 26) 60),(R Z2864 u64 64),(R Z4867 u96 96),(R (R (R Z7360 u16 16) u58 58) u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z2043,Z3495,Z5292⟩,⟨(R Z746 u16 16),(R u43 Z2246 43),Z3876,(R Z5667 u96 96)⟩,⟨Z1114,(R u113 Z2555 113),Z4692,(R Z6936 u70 70)⟩,⟨Z1579,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4936,Z7406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7576 u58 58),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1731,Z3105,Z5001⟩,⟨Z357,(R u102 Z2087 102),Z3641,(R Z5377 u96 96)⟩,⟨(R (R Z934 u86 86) u90 90),(R u109 Z2325 109),Z4096,Z5803⟩,⟨Z1220,(R u113 Z2712 113),Z4778,(R (R Z7294 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z115 65),Z1882,(R Z3235 u64 64),Z5202⟩,⟨(R u78 (R u74 Z492 74) 78),(R Z2177 u10 10),Z3759,(R (R Z5467 u86 86) u96 96)⟩,⟨Z1002,(R (R Z2458 u16 16) u64 64),Z4252,(R Z6486 u58 58)⟩,⟨Z1395,Z2807,(R Z4820 u87 87),(R (R Z7335 u16 16) u80 80)⟩⟩,⟨⟨Z178,(R (R u102 (R Z1994 u70 70) 102) u110 110),Z3339,(R Z5248 u96 96)⟩,⟨Z565,(R u107 Z2230 107),Z3830,(R (R Z5544 u87 87) u96 96)⟩,⟨Z1045,(R u113 Z2515 113),Z4494,(R (R (R Z6917 u16 16) u70 70) u80 80)⟩,⟨Z1447,Z2874,Z4888,(R (R (R Z7381 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z308,Z2054,Z3517,Z5302⟩,⟨Z767,(R u60 (R u43 Z2250 43) 60),Z3880,Z5693⟩,⟨Z1158,(R u49 Z2579 49),Z4734,(R Z6967 u70 70)⟩,⟨Z1592,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4954 u86 86),(R Z7421 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7647,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u102 Z1769 102),(R u109 Z3143 109),(R Z5016 u96 96)⟩,⟨Z372,(R u102 Z2091 102),Z3682,(R (R Z5422 u86 86) u87 87)⟩,⟨(R Z983 u87 87),(R u62 (R u45 Z2335 45) 62),(R Z4200 u87 87),Z5846⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R u113 Z2725 113),(R Z4784 u86 86),(R (R Z7303 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z1887,Z3242,(R Z5213 u86 86)⟩,⟨(R (R u74 Z509 74) u90 90),(R Z2202 u110 110),Z3763,(R Z5474 u86 86)⟩,⟨Z1020,(R (R Z2483 u80 80) u110 110),(R (R Z4314 u86 86) u87 87),(R (R Z6765 u16 16) u80 80)⟩,⟨Z1413,Z2821,Z4843,(R (R Z7340 u16 16) u80 80)⟩⟩,⟨⟨Z186,Z2017,Z3432,(R Z5270 u96 96)⟩,⟨(R Z589 u10 10),(R u107 Z2238 107),Z3861,(R Z5567 u87 87)⟩,⟨Z1098,(R u49 Z2523 49),(R Z4564 u96 96),(R (R (R Z6922 u16 16) u70 70) u80 80)⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),Z2883,Z4897,(R (R (R Z7387 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z328,Z2058,Z3609,(R (R Z5317 u86 86) u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u107 Z2270 107),Z3886,(R Z5755 u96 96)⟩,⟨Z1167,Z2628,(R Z4741 u96 96),(R Z6993 u70 70)⟩,⟨(R u93 Z1614 93),(R u60 (R u43 Z3007 43) 60),(R Z4962 u86 86),(R Z7432 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7484 u58 58),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u107 Z3044 107),(R Z4972 u87 87)⟩,⟨(R Z347 u87 87),Z2069,Z3617,(R Z5323 u86 86)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2300 45),Z4054,(R Z5774 u96 96)⟩,⟨Z1209,Z2673,Z4747,(R (R (R Z7066 u16 16) u58 58) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7683 u58 58),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u107 Z1818 107),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z5025⟩,⟨(R (R Z400 u70 70) u80 80),Z2100,Z3708,(R (R Z5444 u86 86) u96 96)⟩,⟨Z991,(R u109 (R u107 Z2409 107) 109),Z4228,(R (R Z6236 u16 16) u80 80)⟩,⟨(R u93 Z1293 93),(R u102 Z2763 102),(R Z4804 u86 86),(R (R Z7320 u16 16) u80 80)⟩⟩,⟨⟨Z161,(R u109 (R u102 Z1924 102) 109),(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z5221 u86 86)⟩,⟨(R u107 Z545 107),(R u43 Z2223 43),Z3773,(R Z5498 u86 86)⟩,⟨Z1032,(R u113 Z2507 113),(R Z4350 u86 86),(R (R Z6775 u16 16) u80 80)⟩,⟨(R u26 Z1425 26),Z2852,(R Z4862 u96 96),(R (R Z7356 u16 16) u80 80)⟩⟩,⟨⟨Z192,Z2025,Z3460,Z5279⟩,⟨Z611,(R u43 Z2243 43),Z3868,(R Z5583 u87 87)⟩,⟨Z1107,(R u113 Z2552 113),Z4656,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80)⟩,⟨Z1572,(R u113 Z2924 113),Z4928,(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7526,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u113 (R u65 Z1714 65) 113),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z4992 u96 96)⟩,⟨(R Z351 u87 87),(R u102 Z2079 102),Z3632,(R Z5373 u96 96)⟩,⟨Z906,(R u45 Z2310 45),Z4074,(R Z5782 u96 96)⟩,⟨Z1215,(R u49 Z2682 49),(R Z4774 u96 96),(R Z7161 u58 58)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7842 u58 58) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1853,Z3211,Z5053⟩,⟨(R (R Z405 u70 70) u80 80),(R u109 (R u107 Z2140 107) 109),Z3716,(R Z5453 u86 86)⟩,⟨Z998,Z2435,Z4236,(R (R (R Z6286 u16 16) u58 58) u80 80)⟩,⟨Z1360,Z2795,(R Z4812 u86 86),(R (R (R Z7330 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z173,(R (R u102 Z1990 102) u110 110),Z3322,(R Z5230 u87 87)⟩,⟨(R u107 Z556 107),(R u107 Z2227 107),Z3825,(R Z5525 u87 87)⟩,⟨Z1037,(R u113 Z2511 113),(R Z4402 u87 87),Z6824⟩,⟨(R u60 Z1431 60),(R Z2866 u64 64),Z4870,(R (R (R Z7361 u16 16) u64 64) u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z2044,Z3498,Z5293⟩,⟨(R Z747 u16 16),(R u43 Z2247 43),Z3877,(R Z5668 u96 96)⟩,⟨Z1154,(R u113 Z2556 113),Z4706,(R Z6942 u70 70)⟩,⟨Z1580,(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z4937 u86 86),Z7411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7593,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1752 u38 38),(R u62 (R u45 Z3108 45) 62),(R Z5012 u96 96)⟩,⟨Z359,(R u102 Z2088 102),Z3654,Z5384⟩,⟨Z958,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z4104,Z5810⟩,⟨Z1221,(R u113 Z2713 113),Z4779,(R (R Z7295 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z116 65),Z1884,(R Z3236 u64 64),Z5207⟩,⟨(R u78 (R u74 Z496 74) 78),(R (R Z2178 u10 10) u58 58),Z3760,(R (R Z5468 u86 86) u96 96)⟩,⟨Z1004,(R (R Z2460 u16 16) u64 64),(R Z4254 u86 86),(R Z6492 u64 64)⟩,⟨Z1409,Z2810,(R Z4821 u87 87),(R (R Z7337 u16 16) u80 80)⟩⟩,⟨⟨Z179,(R (R u102 (R Z1995 u70 70) 102) u110 110),Z3359,Z5253⟩,⟨(R (R Z586 u10 10) u16 16),(R u107 Z2232 107),Z3858,(R (R Z5545 u87 87) u96 96)⟩,⟨Z1065,(R u113 Z2516 113),Z4496,(R (R (R Z6918 u16 16) u70 70) u80 80)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),Z2875,Z4889,(R (R Z7383 u16 16) u80 80)⟩⟩,⟨⟨Z309,Z2055,Z3564,Z5309⟩,⟨(R (R Z772 u77 77) u80 80),(R u43 Z2251 43),Z3881,Z5694⟩,⟨Z1159,(R u49 Z2588 49),(R Z4736 u86 86),(R Z6972 u70 70)⟩,⟨(R Z1598 u29 29),Z2999,(R (R Z4956 u86 86) u96 96),Z7424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7648,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u102 Z1774 102),(R u109 Z3145 109),(R Z5017 u96 96)⟩,⟨(R Z377 u16 16),Z2092,Z3683,(R (R Z5425 u86 86) u87 87)⟩,⟨(R Z985 u87 87),(R u45 (R u43 Z2383 43) 45),Z4206,Z5849⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R u113 Z2726 113),(R Z4785 u87 87),(R (R (R Z7305 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z141,Z1888,Z3246,(R Z5215 u86 86)⟩,⟨Z512,(R u43 Z2212 43),Z3764,(R Z5477 u86 86)⟩,⟨Z1023,(R (R Z2484 u80 80) u110 110),(R (R Z4315 u86 86) u87 87),(R (R Z6767 u16 16) u80 80)⟩,⟨(R u26 Z1414 26),(R Z2836 u87 87),Z4844,(R (R (R Z7341 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z187,Z2018,Z3433,(R Z5271 u96 96)⟩,⟨(R Z590 u16 16),(R u107 Z2239 107),Z3862,(R Z5572 u87 87)⟩,⟨Z1099,(R u49 Z2525 49),(R Z4566 u96 96),(R (R (R Z6925 u16 16) u70 70) u80 80)⟩,⟨(R u94 (R u93 Z1494 93) 94),Z2884,Z4900,(R (R (R Z7390 u16 16) u58 58) u80 80)⟩⟩,⟨⟨Z330,Z2059,Z3613,(R Z5318 u86 86)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u107 Z2273 107),Z3984,(R Z5756 u96 96)⟩,⟨Z1201,(R u60 Z2645 60),Z4742,(R Z6997 u70 70)⟩,⟨Z1617,(R u60 (R u43 Z3009 43) 60),(R Z4965 u86 86),Z7445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7488 u58 58) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1650 u16 16) u64 64),(R Z3047 u124 124),(R Z4974 u87 87)⟩,⟨Z348,(R u102 Z2076 102),Z3618,(R Z5326 u86 86)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2301 45),Z4056,(R Z5775 u96 96)⟩,⟨Z1210,(R Z2675 u124 124),(R Z4769 u86 86),(R (R (R Z7067 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7744,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u107 Z1819 107),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z5038⟩,⟨(R (R Z401 u70 70) u80 80),(R u45 (R u43 Z2103 43) 45),Z3710,(R Z5448 u86 86)⟩,⟨Z993,(R u109 (R u107 Z2419 107) 109),Z4230,(R (R Z6246 u16 16) u80 80)⟩,⟨(R u26 Z1309 26),(R u102 Z2772 102),(R Z4806 u86 86),(R (R Z7322 u16 16) u80 80)⟩⟩,⟨⟨Z164,(R u109 (R u102 Z1925 102) 109),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R Z5225 u87 87) u96 96)⟩,⟨(R u107 Z547 107),(R u43 Z2224 43),Z3793,(R Z5502 u86 86)⟩,⟨Z1033,(R u113 Z2508 113),(R Z4352 u86 86),(R (R Z6776 u16 16) u80 80)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z2853,(R Z4863 u96 96),(R (R Z7357 u16 16) u80 80)⟩⟩,⟨⟨Z193,Z2026,Z3463,Z5281⟩,⟨(R Z616 u80 80),(R u43 Z2244 43),Z3874,(R Z5665 u96 96)⟩,⟨Z1108,(R u113 Z2553 113),Z4672,(R Z6933 u70 70)⟩,⟨Z1577,(R u113 Z2928 113),Z4930,Z7399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7568,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u113 (R u65 Z1720 65) 113),(R (R u60 Z3077 60) u64 64),Z4993⟩,⟨(R Z352 u87 87),Z2083,Z3633,(R Z5375 u96 96)⟩,⟨(R (R Z930 u86 86) u90 90),(R u45 Z2311 45),(R Z4082 u96 96),Z5798⟩,⟨Z1216,(R u49 Z2688 49),Z4775,(R Z7168 u58 58)⟩⟩,⟨⟨(R u1 Z91 1),Z1856,(R Z3232 u64 64),(R Z5193 u86 86)⟩,⟨(R u74 (R u65 Z440 65) 74),(R u109 (R u107 Z2141 107) 109),Z3756,(R (R Z5464 u86 86) u96 96)⟩,⟨Z999,(R Z2456 u64 64),Z4240,(R (R (R Z6292 u16 16) u64 64) u80 80)⟩,⟨Z1383,Z2796,(R Z4814 u87 87),(R (R (R Z7331 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z174,(R (R u102 (R Z1991 u70 70) 102) u110 110),Z3335,(R Z5231 u87 87)⟩,⟨(R u107 Z557 107),(R u107 Z2228 107),Z3828,(R Z5527 u87 87)⟩,⟨Z1038,(R u113 Z2512 113),(R Z4404 u87 87),(R Z6828 u64 64)⟩,⟨(R u60 Z1432 60),Z2868,Z4875,(R (R (R Z7375 u16 16) u58 58) u80 80)⟩⟩,⟨⟨(R u65 Z239 65),Z2047,Z3500,Z5298⟩,⟨(R Z748 u16 16),(R u60 (R u43 Z2248 43) 60),Z3878,(R Z5671 u96 96)⟩,⟨Z1156,(R u113 Z2557 113),Z4708,(R Z6959 u70 70)⟩,⟨Z1581,(R (R Z2996 u90 90) u124 124),(R Z4942 u96 96),Z7413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7628 u58 58),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1754 u38 38),(R u62 (R u45 Z3111 45) 62),(R Z5014 u96 96)⟩,⟨Z360,(R u102 Z2089 102),Z3656,Z5404⟩,⟨Z959,(R u45 Z2330 45),(R Z4193 u86 86),Z5813⟩,⟨Z1246,(R u113 Z2714 113),Z4780,(R (R Z7297 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z118 65),Z1885,Z3239,(R (R Z5208 u86 86) u87 87)⟩,⟨(R u78 (R u74 Z498 74) 78),(R u74 Z2196 74),Z3761,(R (R Z5469 u86 86) u96 96)⟩,⟨Z1007,Z2478,(R Z4256 u86 86),(R (R (R Z6715 u16 16) u70 70) u80 80)⟩,⟨Z1411,Z2818,(R Z4825 u87 87),(R (R Z7338 u16 16) u80 80)⟩⟩,⟨⟨Z184,Z1996,Z3394,Z5254⟩,⟨(R (R Z587 u10 10) u16 16),(R u107 Z2234 107),Z3859,(R Z5554 u87 87)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u113 Z2518 113),Z4510,(R (R (R Z6919 u16 16) u70 70) u80 80)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),Z2881,Z4890,(R (R Z7384 u16 16) u80 80)⟩⟩,⟨⟨Z310,Z2056,Z3570,(R (R Z5313 u86 86) u87 87)⟩,⟨(R (R Z773 u77 77) u80 80),(R u60 (R u43 Z2252 43) 60),Z3882,Z5698⟩,⟨Z1160,(R u113 Z2614 113),(R Z4737 u87 87),(R Z6978 u70 70)⟩,⟨(R u93 Z1610 93),(R u60 (R u43 Z3002 43) 60),(R Z4957 u86 86),Z7429⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7650 u58 58),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1781,(R u109 (R u93 Z3147 93) 109),(R Z5020 u96 96)⟩,⟨(R Z378 u16 16),Z2093,Z3684,(R (R Z5426 u86 86) u87 87)⟩,⟨(R Z988 u87 87),(R u45 (R u43 Z2393 43) 45),Z4208,Z5865⟩,⟨(R (R Z1253 u86 86) u96 96),Z2734,(R (R Z4799 u86 86) u87 87),(R (R (R Z7306 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z158,Z1889,Z3260,(R Z5216 u86 86)⟩,⟨(R u43 Z519 43),(R u43 Z2213 43),Z3765,(R Z5480 u86 86)⟩,⟨Z1027,(R (R Z2485 u80 80) u110 110),(R (R Z4330 u86 86) u96 96),(R (R Z6769 u16 16) u80 80)⟩,⟨(R u60 (R u26 Z1417 26) 60),(R Z2837 u87 87),Z4845,(R (R (R Z7342 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z188,Z2020,Z3434,(R Z5272 u96 96)⟩,⟨(R (R Z591 u10 10) u16 16),(R u107 Z2240 107),Z3863,(R Z5573 u87 87)⟩,⟨Z1101,(R u49 Z2528 49),(R Z4570 u96 96),(R (R (R Z6927 u16 16) u70 70) u80 80)⟩,⟨(R u94 (R u93 Z1497 93) 94),Z2886,(R Z4922 u86 86),(R (R (R Z7391 u16 16) u64 64) u80 80)⟩⟩,⟨⟨Z331,Z2066,Z3614,(R Z5320 u86 86)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u107 Z2275 107),(R Z3993 u87 87),(R Z5757 u96 96)⟩,⟨Z1203,(R u60 Z2646 60),Z4744,(R (R Z7056 u16 16) u80 80)⟩,⟨(R (R Z1646 u16 16) u30 30),(R u43 Z3018 43),(R Z4967 u87 87),Z7448⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13383 ok13383)
