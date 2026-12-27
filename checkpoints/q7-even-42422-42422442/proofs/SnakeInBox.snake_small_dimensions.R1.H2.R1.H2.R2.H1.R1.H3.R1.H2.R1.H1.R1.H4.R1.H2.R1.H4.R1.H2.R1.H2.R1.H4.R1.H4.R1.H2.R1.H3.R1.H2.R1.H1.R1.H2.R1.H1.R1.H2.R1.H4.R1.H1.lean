import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s34400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 738671706507608084) (lf 57349)) (node (lf 8265006124671624741008) (lf 7527136352371890192400) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1564735) (lf 7600878308063751618604) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 950357388916310052) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 855787294031331388) (lf 79791760605869319544422404)) (node (lf 15771984011) (lf 9150395792063801491480) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1071979318806954034) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764490) (lf 109964249595944) (lf 8707664936990316838954) (lf 927828394321764490)) (node (lf 1369129474180087848) (lf 864791188308672540) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1679505) (lf 136353133035596) (lf 1679505) (lf 1679505)) (node (lf 16712130791) (lf 1044923083607834632) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 7526956208386795044880) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 116558836432926) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 950340894765252622) (lf 16711884953) (lf 16711884953)) (node (lf 3277077) (lf 6936741460621285212172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3408207) (lf 9002776801278559600660) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 116557896908816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117023) (lf 8265096202707324796972) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258149) (lf 950352991003951142) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 900827137522073616) (lf 7010528450110397169700) (lf 2885804043)) (node (lf 7315365933) (lf 112160387203096) (lf 7315365933) (lf 7315365933)) (node (lf 5302231115) (lf 7527136373262611120182) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 950363987596787772) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 139651063988270) (lf 9003083058147849257002) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 13825064988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 1004379691844468744) (lf 134704738771093) (lf 134704738771093)) (node (lf 1121531563521933528) (lf 7010609499510527197192) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969714099905612644488) (lf 1143993478645252112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279136281) (lf 1116991671687872552) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827019) (lf 1004407180038225934) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 1098955282677432332) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9003074038853966594068) (lf 9463472261)) (node (lf 127005875298439) (lf 86871619387416) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421857) (lf 927847081589604398) (lf 106115691421857) (lf 106115691421857)) (node (lf 15369543845) (lf 1071979318001647654) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 1008913529116033048) (lf 1071946878650089508) (lf 80999653353768227677749252)) (node (lf 1062952877763674276) (lf 954849988058529820) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906480325) (lf 139650191573046) (lf 15906480325) (lf 15906480325)) (node (lf 7852679219) (lf 1062977069569114216) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801155093) (lf 1008913531800387648) (lf 1071960072789655608) (lf 46732801155093)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777863) (lf 950362884595482632) (lf 1777863) (lf 1777863)) (node (lf 115457101795695841518534718) (lf 666609714423037964) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164980977407000588) (lf 1116971880478474256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819341467) (lf 12885426216) (lf 12819341467) (lf 12819341467)) (node (lf 6241755165) (lf 950362885400789012) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 855771899660582926) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 801734202898137130) (lf 9597689991)) (node (lf 2751766537) (lf 7822194189957278826520) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115941660810297348) (lf 1144030862041055278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 1071972721200316458) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 139651063988252) (lf 6936777503711955402790) (lf 1171471)) (node (lf 61026049810471) (lf 900814488306286620) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040714383) (lf 9150539929242110165056) (lf 16040714383) (lf 16040714383)) (node (lf 136905641205973) (lf 6936606350433440595976) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954862087049461892) (lf 1008922877850550356) (lf 8781713131959281877052) (lf 954862087049461892)) (node (lf 134702859460757) (lf 7600878300367170224158) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385241) (lf 1004392886252634124) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 6272631652368769122316) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843072142) (lf 9664053264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004373065187482) (lf 14227767336) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 15101304993) (lf 122606956314666) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 8781496933888400261134) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 8707601874500905631764) (lf 155655)) (node (lf 352291) (lf 9371810759746200797200) (lf 352291) (lf 352291)) (node (lf 35738356146207) (lf 7527172396562072010796) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892515) (lf 950362886474530852) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3359103) (lf 1098981673909780540) (lf 110511187370119)) (node (lf 4094009387) (lf 8264961083723387158552) (lf 4094009387) (lf 4094009387)) (node (lf 12101460469257547055112) (lf 109963242962996) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224444023324234301610) (lf 122608163455032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 139651063988264) (lf 1044928579018096682) (lf 9346855575561)) (node (lf 1369129474045837328) (lf 900825483422728220) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1843345) (lf 139651802185806) (lf 1843345) (lf 1843345)) (node (lf 17114783975) (lf 6936714436824497684488) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988180) (lf 711647907975233552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107986125593821334) (lf 11543085096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 1004392886386851854) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 8781415867995595816972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3375445) (lf 7231925398996240449556) (lf 1597587)) (node (lf 810742502000967812) (lf 139647641436176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551833759) (lf 123156845821996) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 116009617260582) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 13087408144) (lf 801730897383931940) (lf 13624254603)) (node (lf 59927477723149) (lf 9371900836136794882072) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 9150449851752004452406) (lf 13893197963) (lf 13893197963)) (node (lf 13503516619794991923246) (lf 1044951124644003900) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1204243) (lf 878307492667850806) (lf 1062947375842525234) (lf 1204243)) (node (lf 31339638579221) (lf 15033171996) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 1004384089891045384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708339416) (lf 8781496930589865377800) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 972865490711117960) (lf 7084261372214724771856) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 31339638497305) (lf 918834384642424872) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 1071972719321268238) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 8707709956493916209164) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 90170691354660) (lf 10000375941)) (node (lf 1035927981061849222) (lf 819738698689347608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624304800) (lf 12885426222) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449927719) (lf 1004400584847409194) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 107212987154460) (lf 8560136017098110894116) (lf 95117487743115)) (node (lf 3154468903) (lf 1144001175226662940) (lf 3154468903) (lf 3154468903)) (node (lf 130306960629957) (lf 8265042170506912530496) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662515) (lf 1099005866588143720) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237060) (lf 1144021520621748288) (lf 1044942872669356088) (lf 83418980840616371656237060)) (node (lf 64325524299797) (lf 9371720695450234617886) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 1044951121154342920) (lf 2023635) (lf 2023635)) (node (lf 1148555359906676926) (lf 9002677717688710758412) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10478164998020038557708) (lf 6715389541134645952528) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16845873331) (lf 1008916274136809512) (lf 16845873331) (lf 16845873331)) (node (lf 123160135106764) (lf 1004410478975811604) (lf 123160135106764) (lf 123160135106764)) (node (lf 3178801) (lf 6936714440123032567822) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 882798996190953514) (lf 11208351879)) (node (lf 57727112224777) (lf 9371720692151699734552) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 16643981358) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016101) (lf 116010422566962) (lf 16712016101) (lf 16712016101))) (node (node (lf 25840603766799) (lf 107212987285534) (lf 1098969576328593446) (lf 25840603766799)) (node (lf 61027123585063) (lf 1116987273641295900) (lf 61027123585063) (lf 61027123585063)) (node (lf 15101190349) (lf 139650862661696) (lf 15101190349) (lf 15101190349)) (node (lf 1117027414004498644) (lf 720654014831771656) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691192343) (lf 15033172035) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675319574676) (lf 7600923336363444011038) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901705) (lf 76971384438796) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 7010501415318493364236) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 8264952072126085890064) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 1144037459110920232) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 14966587448) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 765699907515662356) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 6936723450620822208532) (lf 1138821)) (node (lf 1400995) (lf 9371846788543219826704) (lf 1400995) (lf 1400995)) (node (lf 69823216672815) (lf 7600977387255553949740) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990851) (lf 1044951123033391140) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3277185) (lf 6567788577942053109796) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 7527136356769936703512) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512009) (lf 9371873829932193398836) (lf 13490512009) (lf 13490512009)) (node (lf 1639370194458083372) (lf 127557509644344) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1224988445433233416) (lf 100060054863918) (lf 7231970447087142141994) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 1008911876090232860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 139652204838996) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 6936723444023752441864) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 819734300642738192) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772813353) (lf 112155286683688) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 1004396184921784334) (lf 614427) (lf 614427)) (node (lf 3375389) (lf 8707664920497642422284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 855765297222058004) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 918817891967795224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592317) (lf 918833285130780718) (lf 4362592317) (lf 4362592317)) (node (lf 16443580645) (lf 950363986120392742) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 107212584583192) (lf 8560090981101837107236) (lf 13624500363)) (node (lf 103915460059277) (lf 86864103194652) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551661581) (lf 112162400469046) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718415) (lf 1071972722408276028) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 1008913531129298998) (lf 8560172053591711318066) (lf 10403094675)) (node (lf 64325524299827) (lf 819741997224230942) (lf 64325524299827) (lf 64325524299827)) (node (lf 729159) (lf 1004392885984198664) (lf 729159) (lf 729159)) (node (lf 17114816747) (lf 6936615359831718608908) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946378251) (lf 9371657637358869921808) (lf 1946378251) (lf 1946378251)) (node (lf 66524816023593) (lf 12214255656) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056347) (lf 950349691261059092) (lf 2056347) (lf 2056347)) (node (lf 3326245) (lf 8707745985290935238668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 1062939682751217700) (lf 13221666949)) (node (lf 22542605918217) (lf 927825091356852248) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 13422362670) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 1004406082405629994) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 107215269134364) (lf 8707718976887310499876) (lf 112709673787525)) (node (lf 4228243495) (lf 105557411561500) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 7822338327135587500096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 1099008065611399276) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 13423370312) (lf 8560145037491505184828) (lf 99516071190661)) (node (lf 103915996995749) (lf 10603577374) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 1071972718918615048) (lf 2023623) (lf 2023623)) (node (lf 8523817025) (lf 87970325921804) (lf 8523817025) (lf 8523817025))) (node (node (lf 10551960982613777399822) (lf 94567664025616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819259547) (lf 1008918473160097832) (lf 12819259547) (lf 12819259547)) (node (lf 1040479) (lf 1062972117538930708) (lf 1040479) (lf 1040479)) (node (lf 3309873) (lf 6936741461720796839950) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3211631) (lf 1098971778305130538) (lf 1122313)) (node (lf 57728185999369) (lf 900803493190025240) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 7600878312461798129716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 950363986925699122) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 900827138461597726) (lf 8707709970787567370278) (lf 43432789794823)) (node (lf 3154485265) (lf 112155286683676) (lf 3154485265) (lf 3154485265)) (node (lf 1843407) (lf 116561655005256) (lf 1843407) (lf 1843407)) (node (lf 1103514964915290292) (lf 6051198663690790535176) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893319) (lf 1144050655733727352) (lf 10268893319) (lf 10268893319)) (node (lf 34638441930803) (lf 105563719991326) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368585) (lf 1004406080392364044) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 9002749775282748817420) (lf 3178765) (lf 3178765))) (node (node (lf 106113677861009) (lf 7084369458605781860368) (lf 106113677861009) (lf 106113677861009)) (node (lf 33538661785629) (lf 927836086473179180) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 127558315409512) (lf 942187) (lf 942187)) (node (lf 3277113) (lf 855771900063236116) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 6936741465019331723284) (lf 1138823)) (node (lf 55528894308389) (lf 9371864802941729341456) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 9371864818334892130348) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1071972720797663268) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609028) (lf 107212047712272) (lf 9002758795676143108132) (lf 900803498022609028)) (node (lf 4094009381) (lf 105563317338136) (lf 4094009381) (lf 4094009381)) (node (lf 128106595131529) (lf 123157382692916) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 130856044576824) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520417992841) (lf 112163272884270) (lf 8707718980185845383210) (lf 88520417992841)) (node (lf 12148170899) (lf 13422362652) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 139654620758136) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 7010528434717234380808) (lf 8121032761) (lf 8121032761))) (node (node (lf 119307817394325) (lf 927820693310242832) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953558553) (lf 376872) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 122605076414478) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 882782497342423052) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 1098959680723943444) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 6641539518842936737816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575929) (lf 1144013269854748718) (lf 4362575929) (lf 4362575929)) (node (lf 15906676933) (lf 1044957720237375526) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 878307490654584856) (lf 846766893926121508) (lf 24740957921293)) (node (lf 130304812884133) (lf 864777994168942620) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980237) (lf 9371900852629469298742) (lf 13758980237) (lf 13758980237)) (node (lf 1958121) (lf 1062965523690389572) (lf 1958121) (lf 1958121))) (node (node (lf 46730922074131) (lf 900827140743299136) (lf 855787287454646328) (lf 46730922074131)) (node (lf 33538930286629) (lf 1008893184392364062) (lf 33538930286629) (lf 33538930286629)) (node (lf 974871) (lf 1004396184519131144) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 720657313635139596) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 918813493921382416) (lf 1269907) (lf 1269907)) (node (lf 94300641405253634983526424) (lf 927847081589604392) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321741) (lf 1004396185324437524) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 747685508603494414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 91270202982438) (lf 1006706695)) (node (lf 31338833174537) (lf 10200875032) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 1008919572671741998) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1044951123436044330) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 116561319460892) (lf 6936741474914936373286) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 136347495235612) (lf 7449600047) (lf 7449600047)) (node (lf 12322920488879339945998) (lf 8265069192104676802624) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087123332661300) (lf 720652915320127496) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 810731505810817156) (lf 1144026463994478627) (lf 8707746011679214305340) (lf 810731505810817156)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 1004380791624548364) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1044923083876270092) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282383) (lf 900799095143514128) (lf 105014166282383) (lf 105014166282383)) (node (lf 12013887643) (lf 1117005965339246632) (lf 12013887643) (lf 12013887643)) (node (lf 2089183) (lf 122606553661476) (lf 2089183) (lf 2089183)) (node (lf 3227955) (lf 1062927584633225230) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926016521) (lf 3178869) (lf 104464342564920) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 7379508360984463310872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302198343) (lf 9371765743541136310324) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 1044957721042681906) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124972175) (lf 13087522846) (lf 8781713119864653971494) (lf 113810124972175)) (node (lf 3020234769) (lf 819754091852234780) (lf 3020234769) (lf 3020234769)) (node (lf 1679561) (lf 113263388508236) (lf 1679561) (lf 1679561)) (node (lf 8121147447) (lf 8707529810309797806088) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546503) (lf 684626310882066448) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855638) (lf 112160789856286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 1062965519932293132) (lf 16711950553) (lf 16711950553)) (node (lf 3326221) (lf 8560036924712169029644) (lf 3326221) (lf 3326221))) (node (node (lf 864779649745617040) (lf 9150404794865009737744) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953559213) (lf 7822230229749414133804) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 950350791846445092) (lf 1892581) (lf 1892581)) (node (lf 3277117) (lf 1098966279941685268) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 6936714443421567451156) (lf 90117)) (node (lf 1008911880453030032) (lf 7600923328666862616592) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356211759) (lf 7822239236948668891180) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925351) (lf 1004400584444756004) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 1044938478381236284) (lf 79791760605869320014209030)) (node (lf 1053936882281627786) (lf 98966247473176) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 40136939708425) (lf 9150449850652492824628) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1098994319501459506) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394321764486) (lf 123158389325864) (lf 9002812842170206535722) (lf 927828394321764486)) (node (lf 1369119578441187344) (lf 918834384642424860) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1843401) (lf 139651667968076) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 6125057697579801018376) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 7822104113566684741648) (lf 31337759285257) (lf 31337759285257)) (node (lf 855784546461073558) (lf 123155906297886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761939) (lf 1004384090293698574) (lf 761939) (lf 761939)) (node (lf 3326229) (lf 7010528436916257636364) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3440975) (lf 801722101290909716) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 123154966773776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 9150539918246993887276) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 1004396186532397094) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 918841536031588368) (lf 8560054952304818077732) (lf 9597722763)) (node (lf 7315234829) (lf 113259898847256) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 7600923349557583544374) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324303) (lf 1004407183125233724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715085) (lf 12080930868) (lf 846774590507515954) (lf 10805715085)) (node (lf 1482805) (lf 1117009263874179100) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 950337595827666952) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437736) (lf 7231970428395444469768) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972865490711134356) (lf 711647908646338576) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35737953542185) (lf 12080021544) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 1044957718626762766) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 7010609501709550452748) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 747687708834709540) (lf 10000343173)) (node (lf 100066766635142) (lf 9371657641756916432920) (lf 100066766635142) (lf 100066766635142)) (node (lf 106115624304800) (lf 954868679756480558) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 1098994318696153126) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 10939990040) (lf 1098968476816965668) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 1008893184392282140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758931085) (lf 7527172407557188288576) (lf 13758931085) (lf 13758931085)) (node (lf 8255332403) (lf 1062977070374420584) (lf 8255332403) (lf 8255332403))) (node (node (lf 46732801187861) (lf 12886237248) (lf 1098981670956531768) (lf 46732801187861)) (node (lf 64325255864341) (lf 7600833264370896437278) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023641) (lf 1004406080123928584) (lf 2023641) (lf 2023641)) (node (lf 140204578824383) (lf 6936642381429482881036) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10478164998020038606868) (lf 9664004112) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16845889725) (lf 1144019866924613672) (lf 16845889725) (lf 16845889725)) (node (lf 15101305045) (lf 1004406080929234964) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 882793497424855054) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 93469226237994) (lf 10134560903)) (node (lf 7046766629) (lf 8264916047727113371672) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943859833552900) (lf 1117015860944044078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757367775272) (lf 1071979318270083114) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 17043571204107) (lf 86864103235614) (lf 846767993437749286) (lf 17043571204107)) (node (lf 61027123585067) (lf 918828887084204060) (lf 61027123585067) (lf 61027123585067)) (node (lf 113813078204559) (lf 116561118134336) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641205941) (lf 7010393326728413020168) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087250813060) (lf 14228676692) (lf 9003074060844199149628) (lf 954862087250813060)) (node (lf 134702322458773) (lf 100066161770526) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 1004393985764278284) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 6567779557548658819084) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140077751713934) (lf 1143993478645399568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004373065121946) (lf 1144030862041055272) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 15101272225) (lf 116010423418930) (lf 15101272225) (lf 15101272225)) (node (lf 3424565) (lf 9002866869972572291086) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 8781388850795878055956) (lf 548883)) (node (lf 417827) (lf 7527172381168909221904) (lf 417827) (lf 417827)) (node (lf 69823350956079) (lf 7600959372857044434988) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990891) (lf 1004406082002976804) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3383707) (lf 1062953976402378814) (lf 84122371432581)) (node (lf 3020251149) (lf 9150404799263056248856) (lf 3020251149) (lf 3020251149)) (node (lf 12101532535098123534344) (lf 112162266251316) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941613) (lf 116011227922488) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 11544059948) (lf 1062942977796014122) (lf 1140973581)) (node (lf 1466419) (lf 918839882200645660) (lf 1466419) (lf 1466419)) (node (lf 1008919579920498832) (lf 9150593983432754987092) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114783927) (lf 8560027915313891016712) (lf 17114783927) (lf 17114783927))) (node (node (lf 84628054252196339615170568) (lf 79167521783824) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107989974220062870) (lf 100059182383144) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 950350790370050062) (lf 680011) (lf 680011)) (node (lf 3473689) (lf 9002776796880513089548) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 8707664924895688933396) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 83565568294936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1144019871287656606) (lf 136350985551916) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564517) (lf 122606687027238) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403045515) (lf 1144021517400522768) (lf 6936777502612443775012) (lf 10403045515)) (node (lf 103915460059301) (lf 123155503644696) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 105565330604086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718443) (lf 1044957721713770556) (lf 17114718443) (lf 17114718443))) (node (node (lf 3422724115) (lf 900827140072210486) (lf 1098976173398360114) (lf 3422724115)) (node (lf 64325255864371) (lf 16643981340) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 116009215262728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905574121688) (lf 720654015100207116) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1269787) (lf 8264852992934283558928) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 954863182198259752) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728667) (lf 1071979316391034894) (lf 1728667) (lf 1728667)) (node (lf 3227941) (lf 8781496932788888633356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 846766900637040676) (lf 11074117765)) (node (lf 1035927981061849222) (lf 864774695634141208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953567392) (lf 1144019866924613678) (lf 12953567392) (lf 12953567392)) (node (lf 6912794663) (lf 116009885696042) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 13086605340) (lf 8707709969688055742500) (lf 112709673787531)) (node (lf 4228243499) (lf 3087335452) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 9150485886046581620800) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 1099005867393450088) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 918844288233209928) (lf 1071984262045827128) (lf 99516071190675)) (node (lf 64324987297813) (lf 864777994169073694) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 1044957718224109576) (lf 1728663) (lf 1728663)) (node (lf 1148553160883421374) (lf 738678309214519308) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 7527046280379342618640) (lf 1302559) (lf 1302559)) (node (lf 12684976283) (lf 1117002666804314152) (lf 12684976283) (lf 12684976283)) (node (lf 1826911) (lf 1044951121959649300) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 6936723447322287325198) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 1044928582776586282) (lf 13355835527)) (node (lf 3825541129) (lf 810731499300438040) (lf 3825541129) (lf 3825541129)) (node (lf 117111747289221) (lf 17046683694) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016073) (lf 122607492333618) (lf 16712016073) (lf 16712016073))) (node (node (lf 43432789811215) (lf 819744752982736926) (lf 7010609516003201613862) (lf 43432789811215)) (node (lf 61026049777679) (lf 11543085084) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695949) (lf 112163608428616) (lf 1695949) (lf 1695949)) (node (lf 1117027414004498612) (lf 639585917635510280) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3691241495) (lf 15033983072) (lf 3691241495) (lf 3691241495)) (node (lf 1098977826827436180) (lf 7822284265248361283614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973286937) (lf 116007872430092) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913))) (node (node (lf 106113677910161) (lf 9150395787665754980368) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977645) (lf 16643981352) (lf 35738221977645) (lf 35738221977645)) (node (lf 942181) (lf 116011094507580) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 801728704534691860) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 7231871355800711905300) (lf 1204357)) (node (lf 1466531) (lf 8265060158517142978576) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 7822338316140471222316) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990819) (lf 1044957720103157796) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 878285499884830736) (lf 747687701855387684) (lf 900799099506311300)) (node (lf 33538124898317) (lf 7600923333064909127704) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 9150539922645040398388) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 127558314950712) (lf 15906726093) (lf 15906726093))) (node (node (lf 79724190736521) (lf 107214597963822) (lf 8707709972986590625834) (lf 79724190736521)) (node (lf 11289920812058490978322) (lf 12885426204) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 136354475212896) (lf 1990867) (lf 1990867)) (node (lf 8121131113) (lf 7010510420318724866056) (lf 8121131113) (lf 8121131113))) (node (node (lf 84122774184073) (lf 864770297587531792) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 113254932529192) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007643) (lf 950357387439915022) (lf 1007643) (lf 1007643)) (node (lf 3391773) (lf 9002812825677532119052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 882786895388934164) (lf 4630585349)) (node (lf 1368103) (lf 954846689523630104) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 927840484519739438) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 1004407181648838694) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 107212584632344) (lf 8707664933691781955620) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 86864505847836) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249124504285601153092) (lf 9150512902146787754038) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1144045712696983758) (lf 1071979319478042684) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013707411) (lf 1116992771199623222) (lf 8781695112063214223410) (lf 12013707411)) (node (lf 29140480991253) (lf 864777994169024542) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 950350789967396872) (lf 729111) (lf 729111)) (node (lf 2089211) (lf 8559928838321111941132) (lf 2089211) (lf 2089211))) (node (node (lf 10671579283) (lf 79167924535312) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023577) (lf 1144014369366392872) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956932425629850) (lf 950350790772703252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 8781532961585907662860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 1098968479770247204) (lf 13221798021)) (node (lf 3825541159) (lf 954846689523728408) (lf 3825541159) (lf 3825541159)) (node (lf 1614019) (lf 1008918473160097838) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 950363986388828202) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 109964249595932) (lf 9003056033251550101540) (lf 112711552868493)) (node (lf 3154436111) (lf 112155286634524) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 9150503900445091135552) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 1099008066416705644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108257235077) (lf 1144024269602144328) (lf 8707718990081450033212) (lf 117108257235077)) (node (lf 103915996995733) (lf 6715425577628246376478) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630359) (lf 1071979315988381704) (lf 1630359) (lf 1630359)) (node (lf 8523620417) (lf 846764700271607820) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551960982613777367054) (lf 9371720687753653223440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16845889715) (lf 13690830888) (lf 16845889715) (lf 16845889715)) (node (lf 778271) (lf 1071972719723921428) (lf 778271) (lf 778271)) (node (lf 3326257) (lf 9002812826777043746830) (lf 3326257) (lf 3326257)))) (node (node (node (lf 22541666164743) (lf 3285391) (lf 97867272749106) (lf 22541666164743)) (node (lf 1400875) (lf 10200924184) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 950367285460631602) (lf 7315742763) (lf 7315742763))) (node (node (lf 43433863667727) (lf 918841536971112478) (lf 8781496947082539794470) (lf 43433863667727)) (node (lf 4362461225) (lf 113254932529180) (lf 4362461225) (lf 4362461225)) (node (lf 15101190289) (lf 123158724870216) (lf 15101190289) (lf 15101190289)) (node (lf 1117027413064843444) (lf 6272559592575707807752) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12282175639) (lf 17046986878) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796967) (lf 9371810767442782191646) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885013) (lf 1004410478438940684) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 6272640659568023879692) (lf 3195149) (lf 3195149))) (node (node (lf 123705863905425) (lf 7379517363785671557136) (lf 123705863905425) (lf 123705863905425)) (node (lf 11658630518499183001628) (lf 11543101484) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 876611) (lf 129757338665068) (lf 876611) (lf 876611)) (node (lf 3178813) (lf 882793497827508244) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 7010528441314304147476) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 9150512881256066826256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 7822347323339725979692) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1071979317867429924) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 107212047761424) (lf 6567806592340562624548) (lf 1138699)) (node (lf 3020201997) (lf 7822320290746845429784) (lf 3020201997) (lf 3020201997)) (node (lf 15638143177) (lf 136351522422836) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 130856849883192) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956873) (lf 123158389325870) (lf 8707908131370195288106) (lf 9731956873)) (node (lf 16308936883) (lf 927853678659469340) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 122608163643452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8120901689) (lf 9002812823478508863496) (lf 8120901689) (lf 8120901689))) (node (node (lf 119307280490633) (lf 1008885487810871312) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524816023607) (lf 139646432821288) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 950362884998135822) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 1044912086343680012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 7231970434992514236436) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 6715326495137909162008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575929) (lf 1008906378532012078) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1062965521677123622) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 900827138058944536) (lf 855774093315080228) (lf 42333143965709)) (node (lf 130303739076749) (lf 900806791724777500) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 123157516910646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941737) (lf 1062972120760156228) (lf 1941737) (lf 1941737))) (node (node (lf 46731190509587) (lf 918841539252813888) (lf 882808885621522488) (lf 46731190509587)) (node (lf 33538930286613) (lf 10603528222) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038938879508502) (lf 950357387037261832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833455) (lf 6051198665889813790732) (lf 8523833455) (lf 8523833455))) (node (node (lf 1269899) (lf 927820693310341136) (lf 1269899) (lf 1269899)) (node (lf 94300641436780481642561560) (lf 954868679756480552) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6510321693) (lf 950357387842568212) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 801728704132038670) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 846768000148668454) (lf 2617319431)) (node (lf 57728185999399) (lf 1143997876691861528) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 1117005965339246638) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 1044957720505810986) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401546) (lf 123158389325852) (lf 8560054953404329705510) (lf 918828891648401546)) (node (lf 7449468943) (lf 327708) (lf 7449468943) (lf 7449468943)) (node (lf 12322920488879339913230) (lf 9150512907644345892928) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136905641320661) (lf 6051162634893771505672) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954846693886673028) (lf 1144026463994478659) (lf 8781532987974186729532) (lf 954846693886673028)) (node (lf 134702322573461) (lf 9371756724247253647390) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 1004384090159480844) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 1062937482385784844) (lf 3187075) (lf 3187075))) (node (node (lf 8191075032088930599054) (lf 918813493921431568) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845791403) (lf 13825065000) (lf 16845791403) (lf 16845791403)) (node (lf 1826975) (lf 116009618112550) (lf 1826975) (lf 1826975)) (node (lf 3277107) (lf 7231970431693979353102) (lf 3277107) (lf 3277107)))) (node (node (node (lf 40134926082057) (lf 3228021) (lf 127554087092280) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 7527082313574408159256) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 98531217785703672605851654) (lf 7379562419573154644020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 1062965522482430002) (lf 16846266603) (lf 16846266603))) (node (node (lf 711647915559436422) (lf 1144021518340046878) (lf 9003083055948826001446) (lf 711647915559436422)) (node (lf 4362444817) (lf 864790088797028380) (lf 4362444817) (lf 4362444817)) (node (lf 13758963857) (lf 9371873843126332932172) (lf 13758963857) (lf 13758963857)) (node (lf 8523800631) (lf 738678308946083848) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 6346364587667236257808) (lf 12282224791) (lf 12282224791)) (node (lf 93696104703966975552176150) (lf 8265069173412979130398) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 1062972117002059788) (lf 15101272217) (lf 15101272217)) (node (lf 3375377) (lf 8781397853597086302220) (lf 3375377) (lf 3375377))) (node (node (lf 1008894837821472912) (lf 100065222246416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1004393987374891044) (lf 1925349) (lf 1925349)) (node (lf 3309885) (lf 6125057704176870785044) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 7010501419716539875348) (lf 155653)) (node (lf 303139) (lf 9150449830861283524624) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 100067101294636) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990887) (lf 116009483042852) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 1062952876890751036) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 7084369463003828371480) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 105565196386356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 1099000916571226162) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394254614662) (lf 1335336) (lf 846770192461004842) (lf 927828394254614662)) (node (lf 1369129474180087824) (lf 954863182198259740) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 15101141137) (lf 116562057658446) (lf 15101141137) (lf 15101141137)) (node (lf 17114783987) (lf 6567779555349635563528) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330428896601853558792) (lf 83572547584016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989974220161190) (lf 136350046027806) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 122606285078542) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 7231889365801174908940) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3457359) (lf 6936777493816350752788) (lf 1597579)) (node (lf 99517413499013) (lf 9371954874934276915216) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 116559775957036) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 950357389050527782) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 8707628904894762926116) (lf 10403029131)) (node (lf 33538124849165) (lf 9371873814539030609944) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 7822284278442500816950) (lf 13758980235) (lf 13758980235)) (node (lf 69826438094895) (lf 950367286131720252) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10805715081) (lf 13087703092) (lf 855781789896474674) (lf 10805715081)) (node (lf 33538930286643) (lf 14227767324) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 1004380791356112904) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437720) (lf 8560136001704948105224) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 972861642219094152) (lf 711647909048991760) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542169) (lf 864791188308672552) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 1062965520066510862) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 7231970430594467725324) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 765702107344224292) (lf 11074084997)) (node (lf 126456052375714) (lf 83565971046424) (lf 126456052375714) (lf 126456052375714)) (node (lf 12953567420) (lf 1008911876090232878) (lf 12953567420) (lf 12953567420)) (node (lf 7449944167) (lf 1099000915765919782) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136196747268) (lf 13087473688) (lf 7010609514903689986084) (lf 81000834017453136196747268)) (node (lf 1062952877763674252) (lf 1116979577059786780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832738445) (lf 7600959383852160712768) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 1071984268823871592) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 13087801408) (lf 882809985133166648) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 9150359766565317345310) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 950363984107126792) (lf 1777815) (lf 1777815)) (node (lf 1148555360443678942) (lf 7231790286609372577804) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164998020038606860) (lf 1143993478645350416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685041835) (lf 918844280247222312) (lf 12685041835) (lf 12685041835)) (node (lf 15101305037) (lf 950363984912433172) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 1071944681774759950) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 846770199171924010) (lf 11208302727)) (node (lf 31338833158153) (lf 9150359763266782461976) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 15033172014) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196222757233557544) (lf 1098994318964588586) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 43431850270731) (lf 89620801191966) (lf 855775192826708006) (lf 43431850270731)) (node (lf 61026049810447) (lf 927836086473162780) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717199) (lf 123158187999296) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641074869) (lf 7231754255613330292744) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 846776247694688404) (lf 7379562407478526738462) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967257) (lf 950352989259120652) (lf 8120967257) (lf 8120967257)) (node (lf 3326211) (lf 738667308461096972) (lf 3326211) (lf 3326211))) (node (node (lf 88521357598865) (lf 7084360451406527102992) (lf 88521357598865) (lf 88521357598865)) (node (lf 1126003272882405530) (lf 1117015860944044072) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1013431976714764448) (lf 122607493185586) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506485) (lf 8781713106670514438158) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 9002749779680795328532) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 7822320286348798918672) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 9150485875051465343020) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925315) (lf 950363985986175012) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3473791) (lf 1071961175657136190) (lf 110511187435657)) (node (lf 7315234859) (lf 100065759117336) (lf 7315234859) (lf 7315234859)) (node (lf 12101532535098123517960) (lf 9371864822732938641460) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1639370194860933164) (lf 122608297689144) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1140973577) (lf 13087637548) (lf 1098971775351849002) (lf 1140973577)) (node (lf 11289650596080848748562) (lf 927847081589604380) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 696403) (lf 123159530176596) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 6272640657369000624136) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573028832560988168) (lf 774698303697944592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653868811560468630) (lf 105557411610664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 1004393985898496014) (lf 679963) (lf 679963)) (node (lf 3490073) (lf 801717703244398604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3424597) (lf 9002812830075578630164) (lf 1089541)) (node (lf 1026915284114751620) (lf 774702701744455704) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 139649520484396) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 950362886608748582) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 107212584484888) (lf 7010564478907416199204) (lf 11476787339)) (node (lf 95119232770189) (lf 136349643374616) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 109963377180726) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 1062965523153518652) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422773267) (lf 918841538581725238) (lf 9002857882564526833714) (lf 3422773267)) (node (lf 33538661834789) (lf 17046683676) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 122606285029384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523833451) (lf 6124958620587021942796) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080612379) (lf 9150296708473952649232) (lf 2080612379) (lf 2080612379)) (node (lf 66524279119897) (lf 1008906378532012072) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056395) (lf 1099000914155307022) (lf 2056395) (lf 2056395)) (node (lf 3260709) (lf 9002857861673805905932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 855774099891798052) (lf 13221601413)) (node (lf 2751782949) (lf 900803493189976088) (lf 2751782949) (lf 2751782949)) (node (lf 12953551008) (lf 927851479636181038) (lf 12953551008) (lf 12953551008)) (node (lf 16040927463) (lf 122606955462698) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 100066497314844) (lf 8781496945983028166692) (lf 112711552835723)) (node (lf 3154468879) (lf 98959536488476) (lf 3154468879) (lf 3154468879)) (node (lf 130305886822541) (lf 109964048269376) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 1071986467847127148) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235091) (lf 954873085252239432) (lf 1099005860212703288) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 954849988058660894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023647) (lf 1062965519663857672) (lf 2023647) (lf 2023647)) (node (lf 9408965512754617893054) (lf 765699906978791436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960965571011592206) (lf 7600833256674315042832) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16845873323) (lf 13422362664) (lf 16845873323) (lf 16845873323)) (node (lf 794719) (lf 1044957719029415956) (lf 794719) (lf 794719)) (node (lf 3244337) (lf 7010510423617259749390) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1062942981286101034) (lf 11208417415)) (node (lf 7046897705) (lf 819738698689396760) (lf 7046897705) (lf 7046897705)) (node (lf 125908377182341) (lf 7084369478396991160372) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425608) (lf 950362887414054962) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 43433863553039) (lf 878301993499017246) (lf 7231970444888118886438) (lf 43433863553039)) (node (lf 3154485289) (lf 1144008871808172060) (lf 3154485289) (lf 3154485289)) (node (lf 15101190345) (lf 113263120072776) (lf 15101190345) (lf 15101190345)) (node (lf 1117027414004367540) (lf 6936615357632695353352) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675319459988) (lf 8265006123018195828766) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901657) (lf 122604942196748) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 8707601870102859120652) (lf 3293449) (lf 3293449))) (node (node (lf 123705863954577) (lf 98965710602256) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221977629) (lf 1144050653250650152) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 122608164274236) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 87970862792724) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 6567806583544469602324) (lf 1335429)) (node (lf 1351717) (lf 9150503874056812068880) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 9150503889449974857772) (lf 69823216607263) (lf 69823216607263)) (node (lf 1597603) (lf 1062965521542905892) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 107212047613968) (lf 6936723459416915230756) (lf 900803497552822404)) (node (lf 59927477723179) (lf 7822284261949826400280) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638012101) (lf 116560312827956) (lf 15638012101) (lf 15638012101)) (node (lf 15906726061) (lf 129756532932664) (lf 15906726061) (lf 15906726061))) (node (node (lf 88520417992845) (lf 107215269134382) (lf 8781496949281563050026) (lf 88520417992845)) (node (lf 12282405043) (lf 1144019866924613660) (lf 12282405043) (lf 12282405043)) (node (lf 1728659) (lf 9372063005305799114848) (lf 1728659) (lf 1728659)) (node (lf 8121131065) (lf 8560036922513145774088) (lf 8121131065) (lf 8121131065))) (node (node (lf 88520954929289) (lf 900799095143366672) (lf 88520954929289) (lf 88520954929289)) (node (lf 66524279136309) (lf 116553870065704) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608356753915930) (lf 1004400582968360974) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440925) (lf 846753699786588172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1062930883168108564) (lf 1409392645)) (node (lf 30239724216359) (lf 10200776728) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592313) (lf 1116991671687872558) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 950367284655325222) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 819744752580083736) (lf 8781451909986754379812) (lf 1155085)) (node (lf 130303739125901) (lf 810734797835190300) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249052438445024641036) (lf 113261912113206) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040960233) (lf 1098994320172548156) (lf 16040960233) (lf 16040960233))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 9003056040948131495986) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 927828389891735582) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 1004393985495842824) (lf 680007) (lf 680007)) (node (lf 2056435) (lf 8707502790911056789516) (lf 2056435) (lf 2056435))) (node (node (lf 10671579275) (lf 819734300642836496) (lf 10671579275) (lf 10671579275)) (node (lf 66524279021593) (lf 900825483422728232) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 1004393986301149204) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 9003056020057410568204) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 765703206855852070) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 1008889885857480728) (lf 2751782921) (lf 2751782921)) (node (lf 1630403) (lf 13690830894) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 950367284923760682) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 112163272884252) (lf 9003074047650059616292) (lf 774698310208405636)) (node (lf 7449468967) (lf 113254932480028) (lf 7449468967) (lf 7449468967)) (node (lf 12322920488879339946054) (lf 112163071557696) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724918087124272316468) (lf 1099009165123027054) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 117110136316053) (lf 954875284275494988) (lf 8781505966376422457404) (lf 117110136316053)) (node (lf 134702859460787) (lf 7084360459103108497438) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023575) (lf 1098994316682887176) (lf 2023575) (lf 2023575)) (node (lf 8120967233) (lf 855771899526365196) (lf 8120967233) (lf 8120967233))) (node (node (lf 86441664369572064459407374) (lf 819734300642885648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819194011) (lf 954876376337989672) (lf 12819194011) (lf 12819194011)) (node (lf 1843423) (lf 1098994317488193556) (lf 1843423) (lf 1843423)) (node (lf 3162419) (lf 846754799298215950) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 1098976176351641650) (lf 22541666230281)) (node (lf 10994466657705893576714) (lf 6715425574329711493144) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8412670170696942895236) (lf 9150404814656219037748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960523) (lf 1004410480989077554) (lf 7449960523) (lf 7449960523))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 9002857875967457067046) (lf 87420906365067)) (node (lf 3154452497) (lf 116553870065692) (lf 3154452497) (lf 3154452497)) (node (lf 1695889) (lf 136352864600136) (lf 1695889) (lf 1695889)) (node (lf 2023543) (lf 7010429355525432049672) (lf 2023543) (lf 2023543))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930791) (lf 109961766567966) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 1044951121422778380) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 6936723446222775697420) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454617) (lf 7527091316375616405520) (lf 123708011454617) (lf 123708011454617)) (node (lf 1423172670715232300) (lf 7527082324569524437036) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 942147) (lf 130856044986478) (lf 942147) (lf 942147)) (node (lf 3195197) (lf 1044923084413141012) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 8707628896098669903892) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 113259361976336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691372703) (lf 9150512896649229615148) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852597349) (lf 1098994318561935396) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 878301992559493136) (lf 765702100364902436) (lf 1006739467)) (node (lf 7315234853) (lf 8265042148516679974936) (lf 7315234853) (lf 7315234853)) (node (lf 15638012041) (lf 139650057355316) (lf 15638012041) (lf 15638012041)) (node (lf 15906480301) (lf 134154579509304) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 1335342) (lf 8781695107665167712298) (lf 10805715087)) (node (lf 12282388627) (lf 1117004865827602460) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 630578720192692232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775554793) (lf 846751500763332616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 119307817394313) (lf 1116971880478375952) (lf 119307817394313) (lf 119307817394313)) (node (lf 31339772715033) (lf 954862082686615592) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 1004406080526581774) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 1062926485121597452) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 8707709960891962720276) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 7084261376612771282968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 532541) (lf 1116992771199516718) (lf 532541) (lf 532541)) (node (lf 16443547845) (lf 1062972118746890278) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 918841536568459288) (lf 1044925280483213348) (lf 42334217707533)) (node (lf 130304812884109) (lf 918821190502694940) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 9371954895824997842998) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973843176) (lf 1071972722945146948) (lf 15973843176) (lf 15973843176))) (node (node (lf 29139004497941) (lf 954868685058244672) (lf 1044938474622779448) (lf 29139004497941)) (node (lf 64325524332597) (lf 1144001175226744862) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777875) (lf 116007603994632) (lf 1777875) (lf 1777875)) (node (lf 8523800639) (lf 6272559594774731063308) (lf 8523800639) (lf 8523800639))) (node (node (lf 33537050976269) (lf 954842291477217296) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819341491) (lf 1008911876090232872) (lf 12819341491) (lf 12819341491)) (node (lf 6241820749) (lf 116008409301012) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 87970460139534) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 855775199403425830) (lf 2617368583)) (node (lf 57727112241161) (lf 7527046284777389129752) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 13825065006) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 1062965521945559082) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 1335324) (lf 9002776811174164250662) (lf 918828891447050372)) (node (lf 34637770743847) (lf 94561087356956) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644899552838074382) (lf 113262583201856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905641320629) (lf 6272523563778688778248) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087250813074) (lf 1144026468625399884) (lf 8707908141265799938108) (lf 954862087250813074)) (node (lf 103915996881045) (lf 7379517371482252951582) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 122606285062156) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 1071944681640542220) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104918) (lf 1008885487811018768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295240175770) (lf 1144027563506122792) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 122606687879206) (lf 1843297) (lf 1843297)) (node (lf 3309875) (lf 8560136005003482988558) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79790579942186610048679940) (lf 3277173) (lf 129753110380600) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 7600869289869380583448) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 7527136372163099492404) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 1062972119552196658) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600770206283894702214) (lf 13086605352) (lf 801734195918815274) (lf 7600770206283894702214)) (node (lf 4362412049) (lf 918833285130780700) (lf 4362412049) (lf 4362412049)) (node (lf 1843405) (lf 116561923440716) (lf 1843405) (lf 1843405)) (node (lf 16712130803) (lf 765699906710355976) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 684626311284719632) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 9150512888952648220702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 1071979316256817164) (lf 16711885001) (lf 16711885001)) (node (lf 3522833) (lf 6567806579146423091212) (lf 3522833) (lf 3522833))) (node (node (lf 1008911880453079192) (lf 9371765723749927010320) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557138605) (lf 7379517379178834346028) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990885) (lf 950352990869733412) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 6272631656766815633428) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 7231862348601457147924) (lf 90119)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 105564659515436) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892547) (lf 122606552809508) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432583) (lf 3416479) (lf 1071960076145508412) (lf 84122371432583)) (node (lf 3020251173) (lf 7600878297068635340824) (lf 3020251173) (lf 3020251173)) (node (lf 12101532535098123534404) (lf 7527172400960118521908) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15772246187) (lf 116011093688376) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 1597480) (lf 882798990016839722) (lf 1187857)) (node (lf 1369129474180055056) (lf 12214255644) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1646737) (lf 136353267253326) (lf 1646737) (lf 1646737)) (node (lf 16577880247) (lf 738665109437841416) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573011789929414664) (lf 9371630615761105649680) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220161174) (lf 139648580960286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 950349690858405902) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 8707628891700623392780) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3539279) (lf 7010564470111323176980) (lf 1335443)) (node (lf 125906229502117) (lf 136349106503696) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 1004400584578973734) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 10939924496) (lf 9002776810074652622884) (lf 11476770955)) (node (lf 59926403915789) (lf 116558433779736) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 8265006136212335362102) (lf 15772278987) (lf 15772278987)) (node (lf 13503584176538450182190) (lf 1004410481660166204) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 720655664502898824) (lf 1144021519816441908) (lf 1044932977064607794) (lf 720655664502898824)) (node (lf 31339638579237) (lf 1144030862041055260) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 950340894362599432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 8707709954294892953608) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972865490711134344) (lf 6715326490739862650896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 66524816023605) (lf 900819985864507432) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728715) (lf 1062972117136277518) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 8560136003903971360780) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 801730904363253796) (lf 13221568645)) (node (lf 126455045701766) (lf 810731499300388888) (lf 126455045701766) (lf 126455045701766)) (node (lf 106115624304800) (lf 1116998268757737518) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274535) (lf 950357389318963242) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 1144021517937393688) (lf 7231970443788607258660) (lf 81000834017453136398098436)) (node (lf 1062952877763625100) (lf 10603446300) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480269) (lf 7822320312737077985344) (lf 15906480269) (lf 15906480269)) (node (lf 16846332147) (lf 1071984269629177960) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 1144019869408149568) (lf 1062953972912341048) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 94568603549726) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 950367282642059272) (lf 1728711) (lf 1728711)) (node (lf 1148555360443547838) (lf 8707529812508821061644) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85837127663780156267462668) (lf 774698303832293392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685041819) (lf 954873077803057192) (lf 12685041819) (lf 12685041819)) (node (lf 14832804045) (lf 950367283447365652) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 6567779558648170446862) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 855777398426681386) (lf 13355786375)) (node (lf 57728185999397) (lf 94568200896536) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 1144037459110920238) (lf 125908377215173) (lf 125908377215173)) (node (lf 16712016103) (lf 1099000916034355242) (lf 16712016103) (lf 16712016103))) (node (node (lf 43431850270727) (lf 107212987236382) (lf 1044926379994841126) (lf 43431850270727)) (node (lf 34637770711055) (lf 954857684640038940) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 134705544077493) (lf 8781280757807751200776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080579607) (lf 15033172003) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574692) (lf 7527136360068471586846) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288921) (lf 1004396184787566604) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 6936714439023520940044) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910169) (lf 7527082309176361648144) (lf 106113677910169) (lf 106113677910169)) (node (lf 1126004372394033306) (lf 15033172008) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 843877) (lf 14161281080) (lf 843877) (lf 843877)) (node (lf 3522869) (lf 738678309751390228) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 747678905762365460) (lf 1106053)) (node (lf 1368227) (lf 109960827043856) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 109962706092076) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925283) (lf 950367284521107492) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 3211649) (lf 1099005863165591656) (lf 684626317392527492)) (node (lf 24741897609229) (lf 7379562404179991855128) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 113261777895476) (lf 15638012103) (lf 15638012103)) (node (lf 13429720636300764741676) (lf 116011630624824) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140957193) (lf 107214463729710) (lf 7010609518202224869418) (lf 1140957193)) (node (lf 11289920813158069854242) (lf 954868679756480540) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1745107) (lf 136353669906516) (lf 1745107) (lf 1745107)) (node (lf 9372063017957968363702) (lf 747672308692598792) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028832560971784) (lf 79167924437008) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558581) (lf 109955994992680) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 950352989393338382) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 8560090967907697573900) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3473749) (lf 846758097833099284) (lf 872488965)) (node (lf 1026919682161262724) (lf 864774695634042904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592317) (lf 819754091852234798) (lf 4362592317) (lf 4362592317)) (node (lf 15906709733) (lf 1004406082137194534) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 734173610880778264) (lf 7231925407792333471780) (lf 13624270987)) (node (lf 130303739125925) (lf 139648178307096) (lf 130303739125925) (lf 130303739125925)) (node (lf 42336231399437) (lf 9150503894947532996662) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1062972120223285308) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 954870335600754742) (lf 9002866889763781591090) (lf 10134659219)) (node (lf 33538661834773) (lf 86864505929758) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 950349690455752712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816755) (lf 639588116658765836) (lf 17114816755) (lf 17114816755))) (node (node (lf 1946378259) (lf 86871082516496) (lf 1946378259) (lf 1946378259)) (node (lf 35737953443865) (lf 1116992771199516712) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 116009215361044) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 8707718963693170966540) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1044925284241702948) (lf 11074183301)) (node (lf 31338833174565) (lf 918817891967893528) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 1008916274136809518) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 950362886877184042) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 107214597963804) (lf 9002857874867945439268) (lf 95117487743109)) (node (lf 7449468971) (lf 100059182333980) (lf 7449468971) (lf 7449468971)) (node (lf 130306960629901) (lf 7600977398250670227520) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 1071986468652433516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283283) (lf 1008916280780783688) (lf 1099008059235991608) (lf 117110136283283)) (node (lf 93091568025198314593222676) (lf 1116979577059917854) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1826967) (lf 1062972116733624328) (lf 1826967) (lf 1826967)) (node (lf 8523817057) (lf 801728703997820940) (lf 8523817057) (lf 8523817057))) (node (node (lf 10551960982613777399830) (lf 9150359758868735950864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819259563) (lf 954875276826345512) (lf 12819259563) (lf 12819259563)) (node (lf 778319) (lf 1062965520469164052) (lf 778319) (lf 778319)) (node (lf 3260721) (lf 8707610878401625505806) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 1071950180540858410) (lf 13356032135)) (node (lf 7046766601) (lf 864774695634190360) (lf 7046766601) (lf 7046766601)) (node (lf 8412670172896167502018) (lf 7527091336166825705524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 1004406082942500914) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794827) (lf 864780749256523806) (lf 8560136018197622521894) (lf 43432789794827)) (node (lf 4362461229) (lf 105557411610652) (lf 4362461229) (lf 4362461229)) (node (lf 1695945) (lf 9371873840927309676616) (lf 1695945) (lf 1695945)) (node (lf 9150688575524852891828) (lf 720657313366704136) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671562903) (lf 16644595832) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 9150449838557864919070) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 950362884863918092) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 8781388846397831544844) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454623) (lf 9371756716550672252944) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221912093) (lf 17046683688) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 122608298491966) (lf 942183) (lf 942183)) (node (lf 3227961) (lf 846764700808478740) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 765693304271880212) (lf 1597573)) (node (lf 29140078370853) (lf 112159850332176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 1062972118612672548) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 79167521841168) (lf 8560036937906308562980) (lf 900803498022609030)) (node (lf 59926403964941) (lf 9150449835259330035736) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490495625) (lf 9371900851529957670964) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 129757338239032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956877) (lf 109964249595950) (lf 9002857878166480322602) (lf 9731956877)) (node (lf 133602945179827) (lf 918844280247222300) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 139653010145376) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 6936741458422261956616) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 918813493921284112) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558569) (lf 123151745138728) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 116008006647822) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 855760899175546892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1071938082557067284) (lf 2483134469)) (node (lf 56628540203047) (lf 6346391613663047041048) (lf 56628540203047) (lf 56628540203047)) (node (lf 532543) (lf 12080021550) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1044951123167608870) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559941) (lf 864780748853870616) (lf 9002812838871671652388) (lf 15944059559941)) (node (lf 103915460010125) (lf 819741997224149020) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480331) (lf 116560447045686) (lf 15906480331) (lf 15906480331)) (node (lf 1958125) (lf 1062965523287736382) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 1144021519950659638) (lf 9003074055346641010738) (lf 1220629)) (node (lf 64324987412501) (lf 954849988058611742) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 950352988990685192) (lf 581655) (lf 581655)) (node (lf 2056427) (lf 8781289767206029213708) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 864770297587630096) (lf 1302683) (lf 1302683)) (node (lf 94300641436780481776877608) (lf 918839882200645672) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510321749) (lf 950352989795991572) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 9003074034455920082956) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3228003) (lf 801732003874881574) (lf 1105927)) (node (lf 7046766631) (lf 1116976278524985368) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 954876376337989678) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1004410480452206634) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 116559171977244) (lf 9003083054849314373668) (lf 918813498284261508)) (node (lf 4228243471) (lf 116553870016540) (lf 4228243471) (lf 4228243471)) (node (lf 12322848423038629232654) (lf 7822347334334842257472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 112434528969722038816768052) (lf 5460866824533992112136) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117110136283269) (lf 13691805772) (lf 8560172059089269456956) (lf 117110136283269)) (node (lf 99517816152213) (lf 7600869293167915466782) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 1099000913752653832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 211114286383168) (lf 882793497290637324) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 105014166282391) (lf 864770297587679248) (lf 105014166282391) (lf 105014166282391)) (node (lf 16845889707) (lf 1008919572671741992) (lf 16845889707) (lf 16845889707)) (node (lf 1827023) (lf 1099000914557960212) (lf 1827023) (lf 1827023)) (node (lf 3195187) (lf 855761998687174670) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 103364830920760) (lf 40133852274697)) (node (lf 10994736874783114616866) (lf 7084360455804573614104) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 8412670172895966150788) (lf 100067638165556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960491) (lf 1044951123972915250) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365063) (lf 10940039198) (lf 8781695105466144456742) (lf 87420906365063)) (node (lf 4362461201) (lf 376860) (lf 4362461201) (lf 4362461201)) (node (lf 15101173961) (lf 139651399532616) (lf 15101173961) (lf 15101173961)) (node (lf 8523817079) (lf 7231790284410349322248) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282159251) (lf 684626310076760080) (lf 12282159251) (lf 12282159251)) (node (lf 34638307680295) (lf 9371846796239801221150) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 1044957718492545036) (lf 15101272265) (lf 15101272265)) (node (lf 3293453) (lf 7231871351402665394188) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454609) (lf 8264961079325340647440) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559221) (lf 7600869300864496861228) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 130856850292846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244349) (lf 1062937482922655764) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 8781415872393642328084) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 9371873810140984098832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117047) (lf 113261241024556) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258181) (lf 1099000915631702052) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 878307490117713936) (lf 6936741473815424745508) (lf 2885787659)) (node (lf 4094009357) (lf 109961363914776) (lf 4094009357) (lf 4094009357)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1067481769849749676) (lf 134155384815672) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520417976457) (lf 1597486) (lf 9003074050948594499626) (lf 88520417976457)) (node (lf 16308953267) (lf 13690830876) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 950336496316022792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641238745) (lf 1044909887320424456) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 720660063086346376) (lf 9663905808) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524279136297) (lf 1008905279020367912) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 950363984509779982) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 1071933684510556172) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 9002857866071852417044) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 9150296712871999160344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 532537) (lf 12214255662) (lf 532537) (lf 532537)) (node (lf 16443547813) (lf 1071972720931880998) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 954870333587488792) (lf 1062939679261130788) (lf 42334217805837)) (node (lf 846771849111306380) (lf 927828389891653660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 136351656640566) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 954870336271843392) (lf 1062952873400696888) (lf 46731190542357)) (node (lf 31339638464533) (lf 6715389548831227346974) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827033) (lf 122604673761288) (lf 1827033) (lf 1827033)) (node (lf 8523735103) (lf 6567707499954620760076) (lf 8523735103) (lf 8523735103))) (node (node (lf 10478020865789331144716) (lf 1008885487810969616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819341483) (lf 1116998268757737512) (lf 12819341483) (lf 12819341483)) (node (lf 6241820701) (lf 122605479067668) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 846764700405825550) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 1071947981517602854) (lf 4765048839)) (node (lf 3825541157) (lf 7600833261072361553944) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 14227767342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004648) (lf 1062972119015325738) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 918828891648401540) (lf 1597468) (lf 801731996895559718) (lf 918828891648401540)) (node (lf 25841409253391) (lf 819749693805658140) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165199) (lf 8265096213702441074752) (lf 13893165199) (lf 13893165199)) (node (lf 134706483601589) (lf 630578718380752904) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822230218758660702340) (lf 13826023502) (lf 8781695117560772362300) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 7527091324072197799966) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 950349690724188172) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 1098966279404814348) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104910) (lf 1116971880478523408) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004373065187498) (lf 1117009263874179112) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1585320401457348696) (lf 116009886548010) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326259) (lf 8707709957593427836942) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 134151156957240) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 8486430125394151096454) (lf 7600923348458071916596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 1071972721737187378) (lf 16846282987) (lf 16846282987))) (node (node (lf 927820697673220230) (lf 107215269134376) (lf 8560090984400371990570) (lf 927820697673220230)) (node (lf 11215908652483279650832) (lf 12080021532) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 15101173905) (lf 123158993305676) (lf 15101173905) (lf 15101173905)) (node (lf 17114800375) (lf 846764700003172360) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715326495144419672198) (lf 7084234350616960499728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 113260301500446) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 1099000914021089292) (lf 14564270233) (lf 14564270233)) (node (lf 3227925) (lf 765688906225369100) (lf 3227925) (lf 3227925))) (node (node (lf 1008911880453079184) (lf 7379562399781945344016) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105565801316524) (lf 7527091331768779194412) (lf 105565801316524) (lf 105565801316524)) (node (lf 1876163) (lf 1004396186398179364) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 6567779561946705330196) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0e1c1855507094ae62df813f02ce493a95bc59d0b3e0f8292dc5db24b54ad62ea92aca567138408052678b3e165c933408d811a460a958c08b010e00aa957c50d08b6146a3f4c88b0fd14ab62bd85e4906b222c41a853aa5571c143848616911b2234412c87710494aa603b818ca54f02ec03b8edea54b04fc0c452978842176c39992970e8d320e2ed8427190514ae0aa852aa5470c541b452a18a2616ca94fc7030e494a7629b8186a53701dc0c352998c6a08aa94ac5db2529177e2b185dea52f15342aa92958832320a904c50f24111e963ff87a4a5271e7c1bc87eb91021faa948c8490f1322043c4528f8e021bf430b4d1d817615ac03b84791a3a0634946c53b0f0a222c41a487b90fe21ea935c5d9084207742d887468f3749ac3cd528b8e621cbc30b52898092056401080dca50f144c39786cea50b17342ef51a98a1e46a2941c5d90e66109c3a652818a1e171c295527f8a1e14aa293c4650a4d49f62878526909b213c426527b838649e63c98786a2e306b40b39235039d02668b88188812f025c0078098a47b19a491e52778cba1ca293ac6dd0dc6185a939c13f248b14349225271862a0f82937c6ab0d5e185a936c581034549ae4458844a4d3176c20e926782f6077291dc581247506d60da80f503b5493e2b0850d249d499638192638afa19ac394488991162222930c1090381497e381817b24bb0c541c3525b884605ec6415259884a489292bc0bb00ee3b6292ac48d105720ac929c887102149062c09240905b2204416525186aa0e1a927c51f0312493641588870f0d492e39986ff2493176420d8746a48f20ac443879ca48b147c921c82d11021e540e1524183ce05bc0d1523f8c9a1d1291ec6ff0bb2199c30b87310d561d1291dc17303451e8e42787a28f27221c3c9523982e61c2c1c35237835a45b491ac1c324671e6c4458790a46305bc641522f8dfe48b6372922b8ae61c92914c5670bbd489e0da81dc843f00fc10f5193814e464a32cc6590cae155a912c73324471c2c3a352218c3a1c4c32f4249841e1964124521f8092037290ec6270d1d1e36427878ca437029c06a52198f1e1e9a3dfc7bf110a1f2c1825217857a0ffa90ac57d0e4947268e487a8a40f0dd43249206a42718dc34f40df8e32197a06dc0db0022037a908c5810349468632a86832342092a907c55503494836258868e8f6718f437542df80ba0b7c10287b3047a179c2f6821d2406482a3d9c2050f661ed444188850f4e1efc10e85e924151fe643987f8a417028416f8278a413170c2955207840a093c174823aa40b113c2588462a407469c3d35201801e03ea404c843101147fe8e387a6897f12fc26785b2a3fb04cc8fdc04902b147e63278616a3ef113c28c8460a3db0b3405091eca3eb06f48f751f3840a18ac1a3821ca3e319c434651ef813a042c06051ed840a0a1c13a51eb80a214940b0472b8d2a185a124c06f04911a0602886808e471c8c2a1872aa3d30c0432f87cd10bf21fc42f51e7837606e401551e5841210bc3f951e38f821d7c78c47598eb200328f0c2d90601477e2f8868ca3bb081c1b9830ea3b71ecc44187c905fd476633e82828d0b1a142d951d7a37e0c1a23bc453099a11da8eac44f0c52146423151d3841a013c1ae823089931c5c33144bb899212ec2d947d5850a113c34f86290a3212b43ad84628f1f220c3ea47698ed21e3a8e8c7d910fe1f028e7c45308ed21f60378556900f1c5436a478190e621f23b0c67d0d3d1d6e09586c104162004403875b0ec21f543c0887d06221b5c1d08146a39b083402582b7045121be3398209013e12c443751cb80d2091a3b9c773239322143e5486fa32209e23b3c76710dd471e44187b2a38b027c258919104f51ede10680530c8208ba3afc75f0f6d470e33982768f7b1ef43ad87c90601470618091bf8f66220c3e451bd841a18fc364823100260c828ddc6c90dd546e621e8300a36f1ed48dac8850f7d46ce0078011048e180c14151b182560c323edc7610fb51fce0de809f05260fcc13a91a70fe546be8d38770a35b114c029864108e546ae22980530c8211d28d4c5730a59469e44187bca34b191c32f47d78f6a22143eb51a38f661d6c42d865ea3430064141519f90da1dde4218776a33b1dd4402c87f1009466e10680530c8208b28ccc8690f5721fc3d551978c4e00ec11148578ebe215c2fb5195815a464e3418282a3231a3c3de888310c93c66104805d05be08f2081c88b0f350406080801902050e7e1cf83b515093c4e02d864704793c367898f0d05a23c62789c2c905963c4a8c7c6550cf21aca40ac877102946362ea850f0ade155a8c5c5d50af217928c4c6850505461e39b87350c2d46168b781e3036a00aa340c4530a4a18f423b467f8d0219fc2d951838afe069a8c0c8470ccb221c41546638cca179c331517f8b7e14740e0917d905a22043ca517b8b7607042ef91798f26221c4235177894212d2254c4a909cd45d639987489e433c441688f20a2e706348b8c79b11161e121efc581034d06a634385b2833f06a42a2819e87bb0f7c2d883dca2df05d40d981e2a2db174c0d68c74990706dc0ee4c75880a45aa545ca8b18ea32a41c98c8295172a5c545838f150131d61d2839918e945ae0b581ce8153029405485b2a2d304cc1905167840a087a8b2c04901ad) (ReplayFast.packedGroup 6 0x1d1a9b4c8250f414d9e2e08793103607042c884b4a6cb012406a5363a49a061218bc707062e1b3a29dc53b102a122a9b0c1b703c54d7e0108158a6bb1814374482b9056146a9adc79f104645fa33fc04101b2006404844e58cfe1394255535982d20e840c6535788f2135a41dc65f107621729aac04708e14d4e25185b2a6a3028c06e417782fa05da9a7c167035a07329a6c45b0a3a12cc9a5c81d105d4bfe2de845b25fe14720bac17500554d260db81daa68f197439353458f62210432f52c38c7a11ca379c66510261e2428f81870da214dc96146ed8de617f43765343a2ce4d068e48308a67f164426b533d9056122299dc65504954ce63d59166a66f14bc8d6836ca5bf170409f92a508b64b7a41ec76310794cd63858746a66718cc2395331a49a061a997c0a701b94cb638a851ea657014c320823089ab128426a53298b764c8a98dc31507054c5e2a88728a61b014423953078dca1c8a96fd24d0a394b0e990848aa4e71a2c35e520b8eba1dd2902c7030e4d47962e185e4a38b0e7498b51c38f12212499151b38086011c29451b182fa46860338556a32f11a493e5185809e14b20bbc17700551f5619587d4a2ff173c98d517b8aea4c1a8b8c62523893c4e2c086dc912316fc96f488b8ba645c2443c5bf24e51d6e195875a8fe708243f948858bb64612441c50d22fd22062e6917a90ff1bec961486f852e21ba43bc2cb23c921d61a4930c8bbf17342ef421f8c5a087a439c61b23e1219e103920a90c7189490243b1842246821cfc3b1073d216610591b084bb097478948558412470a429c21123651ffe102919683a3174c0e84239840e08e2188c20b06210c3e105830e8627082c189430d84160c3211ec207047908ee103823a84f3082413c4275841209d213dc20904f509de104827688bf113c22f4461889e1182231c44f08c50876102821c8447081411144d78b9e135a28fc50d0a3d146e286851a83ab174c0ea41cd8ba607320e9c5d303a51d062e8874089bb173c26e44db8b9e136a26ac5cf09a913662e784d884430814110421b840a086a3f3c7ff0fcd1d7643f875c8eff21fc3bf476b90fe1daa3f7c87f0fdd20ee442883a9007221440147f5910a1fd23d4c8850f5120e64428866903b21dc40e476591021d923f1c8810fc520de44388369037221c40d47e1910e1f823fec88b107111ee3fe847a90871ff443a48418ffa218a405c7fd10151db6421876c907f21cc44847f190e61fc22fbc8830bed1d6644187588bef214c2fb483d90b217da41dc8550bed16564208594907320f42ca4837907e165229dc8390a75203641d853a8ecb20dc29d447b901a11ea006c76500191d763ae800ca64f191c11fc207047d4c960b581cf8ba6073a991c5672509149e2b885c70a4d31d62e98c74a47f176491f52ef8b024bba913c5db244d475601e91d4a397083c8e551938422464a8dec359237946261089188a2eb17648ba44a98bae12a2118c20d046108be106822e88df114c237447588a611d2367c5130d9d04d628a813484570834115422d841a08b2114c20d0451092e107824a8bcb17542f24247841e091a122c20f0489090e10782428a5f143c29745298a1e14a2296c50f0a5912ae22b84aa88e3114c238447388a611ca23fc45508fd0a0e108828289cf175c273474d8bb21d323a2c5d90e891d262ec87488643084c1905169842645a21efc17307bd07862ed81e083b7176c0ed41dd8bb607720efc5db03bd1d1e2ec87468e9717643a552bf88464afa943c705250d45be2ed916ea643197439141e38bb6078a98fc40125e94c7623e8556a63707342c884d6a633006c0af531782d248a62b385cd031a4a4491453158cd61c82989c125012d48fe384923ea623193c336530f9dc23dd412e8fa6a61b0d0c1a590b8a6171bfc984c7250e521b6c91e53078346069c0a692b0836b176c0da44938926155a982c42302f60e1a981c6ff0e51494e23c91770912494c40d530182e6069236ec6ff0e4a1ca436e923ca5ff20ac24352fd82de320a97dd27b03094be60f481a2a5ef07a492d52318baa07a491852f58ba6059c0e75299841a4a62979c56b00f645ca409c88110251e663ff87988fb321fc3ec52f18f2a1e240c252ef8e061ca2911c5db0852488a976c81f101d0346068802a8a3b143428e52eb81760712927c13d0b7e1b4c92752e98baa1794973c50903f14b9609f924ea57b170495e52458b7e4912971c5810e494b8639486510aad4b7e0a19244a5bb1bfc39252db8286070a969c36725a60da296cc79f0fd60df23b1c00d10861d8a91cc42524714b5e3178616a5ab059c0c4516b8ba6104c8b552598bb24962969c04f0459213e2e9840f22d520c642788308efb1ffc3be481f9116207a8ecc04101a9063e10891d8830b063c2998184a587104496152ad8baa07a495652d18e424a1c91e45878b26161c0e152cf8a1a157c0a186d30b7e147a293c50f0a4d4b3623c848aa59715142aa8724a5931c043338720a58f155c390866b08fd48e618a9238a32b1c2c8ca9282a54b158495252c582de176c0f281db034e068c07a814b25614b0e11a837ca58304fc0e1452b8a1e14aa8cac733084a06dc95f919507c5053e0ab814f00554afe2ed817b036e078a95ec0bb03814aee0a6802aa44b050c2df86d324890e1620b85d52449)) (q (ReplayFast.packedGroup 6 0x52a60f381dca7d7156c9f554a78c7e08aa3f3c6d30fcd27d605f80b913e95296025822889ef13dc3ce54a3a73e0732a44c6790c76522411854a181524d92a4fc7870f2606fa8bcd28522f207129c6c79327191f9e967814310661f9c1a750d5a14e0a3486a549d9ee20a8c86a549b872208d482c5497a92e0a3414390b2a93300840b05497a2020a7484d54958152519c06a4a6d94da0e841ca8a6a94db29b41d68c2ea05b525481690b706863ffa816c341067e40b2a4ad12b20460d2c8545493a92644d438a9126a9271c64389912aa9230a2c1438f62a44b157c912548f9efa0a6c84d548d8c7608aaa45c04902c1522600a801725554e862e080bf038d072632a93a0837f06fc2c481c8a90f13642c2c5852509521602694838146035aa40c0a701ad51fe27086bca8fb013c297547b809e014c294474d84961c2432a874c86f7081c105837aa8f31e84412879f0ba603ac23c87650b17162c26b5387a70e1e72a3bc79d017617049c3546d8ade170ca3686c922d251baa3ac6c928e718dc3755471836e07eaa37c6eb0c7a14a2a36d27f24fa04cc0288158a8d71964125546985a6417aa33c049009a14a2a12c04b28493f8e2078fe2a8cb028c07f5463a7064a92924c73324915186330945f90821ec2a2ec1b703bd516e2a28553093d4e062b393810f1221249f15459853a4282a2bc401089151561988378a8a74f2422f54518832077aa27c2d50e815136310934290c31db443053398612189c99c87cca897010406b544989421362a23c0bb08b63d120bac17902e9511605d8f38813304fc2b081ad0131510e0b58479081e50daa20c6a51f8950fe0b48167156d50f699885e50a86151493553318b3e16742109331287710843a3453b8b9e11e429d52e58b7e05a49725439835a4bd29acc56d00ee4d62a1bc0f327f34fe40ea409982d6026499247e588f2126a1a6c51f0fca0d3237bc6f90dee3302a19d433050e0a6c14c8f80a86750cc7b0829f213d50d6143829d0532444aa19c28b05123d9aa18c28705363e2a98cc00f263150be027942d8c7e08c2a15c16701324bd2a14c051239d4dee03b9228893701dc9bd448f8936123c2ab464f8ca2193c2ab54278b6e147a54ec55b0ac2157454e54258c760aec118542381f2076a0c4c1690311508665b8b8108263442a0fcd1908262e12a0ec45b0a39506e36989eca83328a43a78a22a82f02841668274a81f0ad40c7483184fe185a3f2c8310fc950263698aa6a36b46d43e54ee99e56043c7744385870a30929fac13d27e90e161c28a668de7105c1fb8315256d13de3c981c4870b301c37981ef03ee2bac6038385168e059c0d68561027e16fc4e8940925ea1e743cf87930f1207040c380bb00ee13daa04c41517e50e16a04838518595026a0794091855503e5a38c0502ce4e043c2810313a24f6c5f953eb8f364f8a59fc3b502c701d40c2415d82c6004c0ae4a6387422cfa379caeb180e503c5338a631852505c60293eb185204fc2df870324c6303c37989d103d62d1ca0d81ad02ce10040e794190f3d1bce03b86f30bbd506e09f85bf168e06b40b3844507d2070c3ca941997121e2403d8186a82f30a40b485bf28224a941ce8b88a82b105ca05541388321112a07ca67281e4964616540f95d6298c2df940f185230ac602938128231e244249284a81f5024603540da47a1c8aa05c3f7088950269258c2ca63f4c7c2225407863e0c54378540580220242a01c579253d49860b381ad0ac204fc2df929d0a3e20a441981030f3249840e6534d8aba4d32a00c1cf248e147a27bcc1709ee303a3fec04b01a912be25787fca7ff105c22253fd8d060a0a9fdc3e908894fe69b484da8de7211c3798848a7ef05049fac39303114fce0538282a7e31fa43c253eda7da30a29f7c63f0dd14fb661693eb8e9e30aa9f4c0f303994f9e2008444a7cb1bfc93153e38b6e4a129f0c103108a177a9efc55503c54f7632686310c2d4f6e20780e903a54f669458744a7af15142a1841724b94f560258230a7a718dc9e8c6790c2d4f3e39983e0a71303ac9c484d8a79b03ac0884c2181d60732531ca6314c2159c6104a638ac2156c53153cb80ea47129e4c80b0f614f1e31c8472a78b116c0a18882a7771d143a386a108024eec26d516b835a45aa9e1c1ad039d4f0623f8556a77f03ac9ab53bd8b7a45dc9a5851aa777209c3d281d0a7731e44081881f27174e2c0e653b78c0a1baa9dac63d08dd4ece36386eaa76305c404953af814603529d6c173034d4eae0d681c2a7531bf436753a7809a11c29d2c55503454e8e31e847489ab11e426a53a180d2092a9b9c47926e54e7e3cd9284a73b1bfc3a2539b863e1b3a9ccc5410aa60692320c641239d4e5e2aa81a6a72b2094425539382de069a9c7d38f0a3d4e4628e938f8cca4e364239284a71714dc26b53898b2207328f2c56f23c94e1e3c981c0a70b17148c55383a5224ca29b3c0bb26cd4e060b483a125494dfe22c84b4a4ab116c2de92550a394df60268472a6f7059c075818726f31e249ad53318aaa0772946c47901d64a349ad529da662147a946c81309151236246848b0a324a722bbc5770bc935a60b483a10df24d646b4928c8fa31d8c3e85377903a1e5a996d32d03094dd60308090a6e703ac8bf5371884e4daa9b7c09126db006c0ac536b8e66) (ReplayFast.packedGroup 6 0x188432294610439355e32286609a53175c2ed82cf05aa0b6c7118d910c3301a40518104800b18ac310862d0bd617a430c8323005a000c00280310076356c16782790f821f646948dc91d7e0d6c1898e749a5313342398d290d023b2ca5e8d569a5334a424c8dcc9ae7081414287cd0f921eac8d3821f043608740018031007618642f486210c56189c6a782b51ab60b3c13c4d5b9cae36e473384cd0a4a50a26a7cd4f1d851ef607882851ae20c8c78c87bd04361ea43e5843d1da51ef63158d7f0c4235dc3168d73006200ec69087bd1ab53b4e2eb85db1da53c666b883230bae176c10e87a90f9610f4769c30106120b6c0838f1885d7017417588729d77189c8f8413b8bb2176c09d842a9be7044c0804dd180ca00aa6a7cd4f1ba23b4c75d87bd8a4a5312078c0e30f7a37cc07851bfa38208ea6f9c3fb11c71aec16048738c9208f2078c0e31c261ef46ff8d61050a0c8c2eb85db11c60604078842d1c0e37cc0808d89059a21ca8dcc67729a137ce2a7853f03e204840d340f18baa176c0788dd890e71c6443983ba91c717542ed94ef1bb121ce18087f10f9d1ef60718d610562382c05382850bae176c43993e31c361ef46fd82d50c92238c6c48101020a041c02b91be91c7017411e91c70f9246e23ded3e31c36539c6c482db0f7a238c4d94873856a385c1588e0b050a384c6f994e71b12520c70d82db29e2041c18187cb107221caa78ce131c36191416d8e170ce2186c2eb85d51c0e10e418087cd0f96217c41c86610d1e1204256850aa907175c2ec87d09be70a142eb85db1be637ec70982d30f7a533a3e8c6830fa14f8e2eb85d90d0619343594df39b12045c08048e382463762071c0e3055a37cc2eb85d50bb6238c5eb8b3929062e5a471c0e3055a37cc13f88e30bae17642ed93e317ba2e6ca41c0f31ab2047408053e3841a1d3c4838b3717d53c660808d5897b306b42dd81c081c7038ca418bd91ace37cc14285d70bb217542ed93e3085a53c40fd810702320b146ac80a1059a534417f85ed0cee1f346be875f1e32463c6b154f19be6038c5ec948327c607c41628d6d0bae15342ea869d0d76142c9318d770e322faa9f1c5d50bb64f8aa41cbd91be617542ed83fd27c704940ff4bd99be617542a785db0a7e2f641fe835d1c912f6607185a50b462f64767c35707c92f666b68d210a9e14fc5ec8d5a9c9306940fe4bd9834a060c52c4bd5908a1e6a09dc5a50b4604ea072c5b909424a1429884d681c7038c07288e2966f153429f89bf937e1ca256ac5d517cd26fe392866724e926ee2ec8bee8f37156c9f140e58baa2f9c15b85a50b46039420083e282770c541f240e58b4a168c2cb853f07ca0c541ab835924fe2ec45f0816b0ab64f8c3cd81d281c7038c6f980e5023e04ec44bc89711c7176c59d48978bae03ac5ed47bd8bae176c59780eb1725039607180a1059a0aec6f982850bae1764072842d0f7a041ca6882ff0cde17b433986770f9a3b3c3af8f191c7a1f4632a86b28f7b37cc07180e5085a028416682bb050a04ec0868d4f0ce61ef413c413b859a26ca077c10d138503962ea85db01e1038e6f985d50bb653c40718d3901ca364408680ef01e3048c0ff40ef83e2270a072c5d70a9a153c2ed853f022a028c07e80691c4639340d283571c920e241b98bb081c753c40c08225050a0c8c2eb85d50bb6047c0cb81ff1c9a03c406680e329e63642071c5d70bb604ec07189a301de26ea071c5d70bb6038c0728b34827710b46dc82850bae176c2cb853f09f2024c02b80651c46081c16987d10986395c2948301089e00f43e688e30eba2b5409d8bd48fa310b414285d90baa27144df82ff0f9a1fbc3a783ba81e3047c06b94830032026c6c880930baa176c0ff842d1b7215342cb853f29aa12749318e570a52396c227803d166e238c4d1898b112e0c244de80f10fa12cde72685d70e322f62471c0eb01ce03b44718ab1166e0c043e8c13b0fa153ce03080fca9e317542ed94ef824607eaa68d4d105fd37ce1428d5d055a0aec15b8de11be637b46f4843929e237dca778ded1bd210e42268b8ca9e319cc16783010f92469c13b54ef859a0b246c28ddd29db19548e554eb806e086aa73c5d70bb6539aa74c5d70bb60b2c16b8e631b56539e056806902095386a708e9304c6381aa72c5810e51538e19d833f219d538612f826d1c25537e8618263229953762be85810129536e0568282a9b300c48b354d3813e534aa6bc03722cd535624b91aca9a719dc167830329a346d413c54cf80ba191c16991bf860646fc11e54cd8bce17b4347476f90161dba811d4cd20460d1485454cd865e0cb480054cb8af607d40d143818aaa1d143a386550702092aa64c6c90641520e02081132905531ea63833f065242caa63d0bf066644a2a62c4990c66011c23a40ab826202ac01554c380d21d32a60c5310a6e4a143cd81cea97f15d404581530341477636091dca97b011c319849908e52e86156804b01b92a0654083910726295a540ca81073a2e82a5dc23508224392a5cd4b9217a425c12c8f0aa97352e412782651e2952e678f825121cd52de131825704de3c0a900d20101ad3dae7b590c905363e9a7b5c29f05323daaa5ac7130a322f7aa59c0110042056aa58c00f0036056aa57c197011d52b602294ab8c7608b29c7c55b271d))) (q (q (ReplayFast.packedGroup 6 0x3a24135826d1a863aac13bc06501bf194c1234005800a0fec06f82770c32175c2ed8b9917b603cc59d427784ee0fec226800507f6037c44b89c302321fbc5d987f90f9e00141fd827701be225c216828506111fbe00283fb04ee037c44b842d050a350c18487cd13761fbc74483230a9a14fc388872507760d8c0c18dc2937717544dd8bb997d61d3c5f34bb384ee10b4142832307e9225e2eb85db020e225c08086199b3a18641b185a11b0518666cc854d0a7e36b4392861881bf09dc2168005050a175c2ed80df0202041c18483230f9a1eaca75811d1bb1037e1fd8005016a0b1c13b82850646037c5d986b7085a386ca75810b26812ece14280b5058e037c5d98b990bae1a945ed4bb38bae17642ed8b3d17ba03cc5cd40df9b1253ac3d888410d76368c35b8dab1b32188432280de966b042c1844907821223f602c807c8d871b0c59e840f17651b0e20a84111661186638a8bea8b4306f456d44af86e62b3a13bc4af07f6001405a8277057e0f3c5e08e570b4112be2578bc08b971b9467144af87f616942d184af0c320f822d0c3fb166912be2d0854d0a9e12bc1c345a187f639bc21d8e6a895f0fec09d836f0b4209dc00282850646172c2a6854f06ca0d9c1c4813729ce23f4083843d1c16346c6ce803729d602743d387af0f1e1ddc187830d01860304361812d095a17040e186810f2212bc75348fd8baa176c0ff45a187f6168230cc5d90bb610aa13bcbb9041a0fec00280b50b4a168c47e83e506ae0c6413b85a19bda10e46f442778b4a16842ea854f0bb614fc0fe81ff0302069408381190166186413b48fd9772089410683fb04fa23f46bb835706320f3c6bf8d8d120e00aa6c6c5d50a9e176c29f81fd03fe021c0d24d7f9bda10bc6f74d778b4a168c2a685d90a9e176c1f08389085523f62d188fd07f60abc13f8bb9044e08342a694831aee1b3c6be86530d7935f6123801f0c2d35de1e78e57166923f65dc820d07f600142d285a30a9a17642a785db06b20d8c1f283e104fa10ac1c494e7290635dc2d2854f026a17542ed853f1afa37b46ce81fd03fe0b6c0d288fd256135f621c8d991b7e0b6c0de8aca9aef36547594bb987f6175c2d285a30a9a17642a785db16662f0c5dc8d7706b20f941f08b8d085603cc352838929ce520c6d54d778baa2ef429f85d9178615343a78725177d1ef621f8e888c33175416fc75317cd09de2ec854f0a7e271452d890925620692078c05b10e5038e1ba823a800b0fec07882df06460a14018821b0f521f2c3d687f90bae176c6e48005020e0bdc086810107ea3672002c285000a0b7c19180f10062086c3d391c70f521f2c07191a704ee37242eb85d90bb6186434194830d66190c184842d0f7a2cd4215836f1d7635ce02d823e9ab317642ea87511a431d5468b4b35887a3a8a3dec5d90bb6102c2048b3c8c330a1400282df064603c4018821b0f521f2c7598d95061109de102828505820afc3de8d210c3209dc35a8b35060604346d1825d1b192cd61428b3484ef390402d823d0bda09da30cc5d70bb6186435b91ed1b5534862eb85d91cc61ad472d825d231e388a3dec5d70bb634840518105020201a408a8ddd0592378216fc00501e2038c19187bd05820b7c15f4d218bae1764690918f1ab236441648d8c9ab30b341698e229a43398c1668daa85bf1adc7318d531ae60a146908dab05be39040208d4f1d8e188410e87a7234e47b26a7c0651a5b12740494d218bae176c6f94b358bae176c181810702011ef600280f1050a0c8c3de82b51afa348435a8d770c4208743d391c7166a34b4a418d629a5b175c2ed8647047a015c02e8d59015a041259ac5d70bb2176c8c78d6305a635640568d7e8f7b001407880e3050a0c8c16380a71a9e1e9c3d687b10f52471c3c787f90ece1f2c3de8da71a5a354c6e68dab1b2a175c2ed830901d203b459a4d9588723a6a696c0a70bae176ca418d951a6a0b4c6928101022a34b26cac6830bae1764359864329060c8c6e68d951b1a38f416b86271c660f3c7138da123be0c3a6d0c5d90bb60dbc215842d07e9365619182d305a236841e78d951bee08fc004830c9bef0dcc6cc4dcd8bae176c6bf4da78bae176c7598d43290638bc1698d9d1aff01840824d4f843a353c3138eae9ae7047c6fb47bd850a0c0414283230bae17642ed842d1cae1ef47578eb31d46189c34194830d6610ac10e8e2f0c860dbc3d391c704751ef62ed842d0a9a17642a784391d1a10ac1e78e9b29060e22002c28501e21ef41918d73000a0ad46e68da71afe39d26a7c205043e086c10e91f3007618843138d4e9d7738bc21c8e2a9ceb0a1407887bd064635cc00282b51b9a369c18085d50bb610b473a843903fe37a273ac5d50bb607fc6f64e57885e10cc7444da786460b5416d8e571b4e189c338821d1ccf1ec43b3868c9caf175c2ed810129ce044c69a4dcd856a0c8c6b982850bae176c6e682d505b6395c7338101020e0c22733c03104361ec43b38ebb1b4d395e72b8d9d0872366272bc5d70bb6040408a94e71bb9373619182851ae637266bf85d70bb60c04181810d087a04046ce4d298ce24872002c32301e21ef40718285058200143d391a71a5136e633b82789a530a146b98d291b7219dc13b4db99ca20c0421c8e4c800b0c8c10d8005043935fe08383029ab7) (ReplayFast.packedGroup 6 0x533e3769038a96f107c22254af8836111aa54c41b0889520e0e680e109cd51860328092a8b718fc3755337a4fe15c499b543d841a0d92a17c00f002203eaa14c4a101d607349b4d36909ad507664286d319c550668858717223d503e22a85110aad500606480cf00554ff618c8134a1ab435414e8287223d4fd62fd86030cd904d60b68134a7d714f42a581a2a74b150c9d253e39e8e0a7479d48ed8426083c1c448d780c2010404948cd91ae2364015482b919e233401540859056121a041c08300020212475c8eb11da00aa9edc8f711f200aa9d5c70b0e0a0c829c8c5bd28392f761078bdc9ab7098c6ad538f84ae533a975c5c125d54d060b493f4a4ab157492a52ff8aba4bfa938c043295d477619591dca45316dc9c7521d8686538a90cc16b27b511ee2dd93aa88a3114423d4ebb8bb23aea292c63d0a4947d60b794a8870301b41c04ba1814e2e8210fc57925b90816102821e90c700e443151f38ab616dc9c84ecb82de3b2a4e6c56f139947c60f7943ca3bf0d8ca174f4586364a1a78cc17329953b4e0fa91e49d97079c94a47098e121c14945926f0e9113962d980af09c93b1e0f2816f034e06d49584ec389424d5a75fc9450eaa25ba75dc51108aa160437f85569d5744fc7ca84b122753a9e49286d312c53a8e2b785c324f93a6e1fe844c9d2702fc4514e8d8b8a1792740c6ff29c939e622986110bfe15d4294927d02aa1baa73ac1930aad39be8169039064e4032731d4b72971397ea2d91829cb701d49144e5787aa16ca726c287053a442a724c799038d388e2df8e229c8b02ec7a24e419fb60b348884e3d9f3a0a347bf4e398ae614a2719c5810a22115438181730aad38ae0b7926c9c4f4fac0e74e23828606b4a004e1387da050c2df92369bf73fac19a8fe69bef160496e493f9276116c49f4df392ba254c22d89649bdb461c1f04bf18d42197435e49cd8b8614a2292c52508e9221e2b08886938f271c5f880e91399271e07980eb138d36b605693fc9b4700145d98da3171123f608688fc9b4734e46a98de11abb357472882991bfd35761448dac9aa7368c14c82a11c2d11de026863908ed186600287bd180e186469c8d531c160a241508dff1bc2385a6a9c0050f7a301c30c8d3905320a1c6d18de11ca1186600287bd180e1864116804b009e01146a98ded053e357230cc54d0a7e18fc30c4df1801e0044082491d923a247c30b4def81da2dfa5dccbb917dd3786053940e9bbb1b3c30b4dcd8d12185a12ec20704b9372690c83129b7f01940474db58c060a0a6d6c2871c15368e757829d1c1535ee02594aa852318d4025822c851f0a3c6b382911af50a3e14782a71cbd36566b08dff052e385a6c1c2a31d2d35fe90194ea9afb194c1224d598d820c4a69ccd391ae20a646b04d3985360a7c7054ad598521d4c61647bd9a721ef456a4be58ea62f9256ac5d915aa1d4c5f747bd8f7a10b42ea85db1ab207f45d980050a9e14fc1ae8d6d03493566216854d0a7e1ca46ac4d6d8c6a352a6a9c5d50a9e176c29f8e489a9701141164d438f5e1db403e4d3f8516534a69cc43f1bd134d66a182611c1534c66988d4b04c2384a698c2631b99349601a91f49a37346c135825f1a61346e70382611a7d2cde4ba874f12d51ef621e87bc912f0e7404c486f8ca6092a35fc6bf1bf6097c71546bf84a6093470346198e4a35622d1c62510dd04ee3298065049504a63398278800b0fec69c8129000a04ec44b82d905a20b2c2d18e2b1c82388c13693e31c71168e16c8dc329d104ee0028d390b4604ec69245a38252176c2ec842b000a186469c8d1b0b46113417a854d0a7e360c3928da30d7e08d40f88e2b0e2a0e7455645a3889a001417a820d0b4a168c1b183591afa0f9413f8d53166e368c35f823503e234d4715839d1469354e45488df03e234d269ccd1b041a16942d18d6d06b20f9413f8dad123e2cda094d3ff025104ee16d82cd0276520c32a8e4d048e09ac0328d3882773a6c09d826b1aa535b62a6853f0e4a36b269ac5d50bb606f46ca8d3503f5358e5958b2d0e9e2ca269acd351c5635b412a811f1a7d34d6129826b1ac6047c69a4d7d9b7e094c6da46bf8bb21754120d419144d04ee763826d1d3504a60028129087a1862094cddd06de346c1138225041a001414283230c3235fc09d83cf04fa09fca4183f50fee1f6409482411afa1afc1878dc91d0104a612386070ca600ac094830d1cd609b473c4ddd8a9a153c1c58389079e04ea6e6c26f1a6135662ec85d51b9a356468c87531a2537362ec85d519d233943a78ce69b93175c2ec8c4919d21a9466e4dc38caa09126d6c5d90baa36ae6358c651b4f1d3c6344da38bb217546d0ccbf19761d3c6604d9d882630fa6a9c2771aa536663fc83f49b2b37741298de89b2301a41214d8d86361b3a6c1ce9f04a63912692cd831b1a368c329824700ca36641358d249b1b09b46cc4d838bae176c08091cb0ca6360c08c8df104da37a26c1cd8d1b06352a6c6c26f04d63a4a6c4cc4101d6275a6c1c26d04de34fa44bce8d04a609ac13688971c6535fe2d285a324e135de02180929a372ecc0024bdd8ca635f25d9d4e117665384703825304d637ec13b8d309767093412f82611c5609dc69f49bb80ca091a44bc2450486194c0328d4a8fdf019412146199d1218641298e2e8c33)) (q (ReplayFast.packedGroup 6 0x46c0d981daabeb07d495a5363a6c64e42af9c81f020606b49c553778b824824751813708b24ddc0df55f181e610240e894c126d157be0b881e501ee076a9d8c1a32762067aaf6c2b7052105160958144abd70d6c8b446eb8c621c7437555e9894e139aaf3c01b004203fa724ce49106557960f8844aabc7170467f4d31aa0e09143298d30a94706b42b285bb294557161fc844cab7f56fcae255e1884e06dc9b591750aaa36b40f1476f8c3e1214041876f08bd49ae13a91b7047502ae9358543034e068c03080430155577e02295dd8c6a08baaedc5150a1e0582aecc74f1939575e74887151d91575620e844aaa1f0d8ca8755c1821e3bfaa61d2cf028620cc3cc81bea7bf004407f4bc7ab822f1a896c4e527bd44ae299853709151d363a694c302f2078a295c5750a55038e12980e2865b0cb485b912d067244aa196c32d219e0c9c8a1432d864a0cb486155d3883a111aa37c5750b8e51bc94055d189de303aae7c019048d57363788e390dd5030601a81bd0181572e02e82d3047957260328094ab8f42f412b9092ab8b4124136904eab87400419b90c2ab830a7414c829b1f512f1eae082a1178d57067b6829f219556fe131825f20f556f632c93c0aa3f10b4a8f8a8aab771bec1be55b9827a222aadbc13102b1223628785130de1164e0f4816f269114e62c681d489bb074c0e885370a7216442c984dd111a1d02adad33f0a6256ce4229486ab631ccc3a255af8026003c1908605049556b615794eeab5740bc81c8347200156a60a183f11e854b1696281b31d8d569e3438282ab4b04fca1553efa7de0da2ad1c13f1115520e0b28553290523b60b9870311d955e667187531a21521e0e981d10a6655e29c4c81f02064e22298c7a1290e209429884daa32f1b842b99196a84f156ca13539b8e0e4e6a9c8c55d2721235e08988d6a58f4b24963448d8ad612326b4c56d1ad11f5601c87d4a92b143ca4a52df8ac24b7a9e2c55d27894a762b0929ca2e308248b855a18ac603ac2c2559f89461a22acec359262f1b2437845418a824c5a62dc0eb01d2316a5ead33f17a9553e075954f09b1566e399939c8b0b11e42c255998cd21c9aacbc0f30b115656666875319ed564e1d28393195545fe67387531a313d9e07585630bbe11e44228585103e45fa5e3c2a31ecd26f64de8077178d56460278230ab1f18dc378558d8a2a144c190558b8bee1b52ac4d39509ad21fe1ce887e98f301d463c55878ae64a028e2c07b238931e61ce818c985f31e420a8c2eab0b19a4391533f903e040c07581d303a214dc99f4c6d98da29dc1ca8a84a7df4fbc1b25583a362024aa1ec213287911ae2358528ab0303cc50e557f8e9e2aba9c4c0eb271214dc26d557d80e24c022c2c7a102062094422858509ad16263a287470d421004a4381d10b121644942939509b155ee2dc9284a543185c8c392a0aaf3162494255778e16107c3a5538b894203ac9c5557580ee0442a43c7a1020620944229486aae70fc49d05571881e06b4992556f87d211ea943d28724dd4e5e2a193968a3f04fc28f524f82ce0eb4927556d815203722b8d27f0a5e15c48d6556b8e121d1a8e7c639239d2f0e5de874f178555a602781608a4b0144292556790861eeaab2c42b256d4b0e29492c324fd4ff6027822890e320e4438414b82964ff2949c30b2525558e109820f0719558614c8d5aaabf06b409e942aaabb0954078555b87de5502425c8151095556634e82c6aaaf11e424455558e8a3d1493755538c7218dc93e52d982d6103c427823525b15546024815aaa9f209c3d281ccaa9b49e496a537f89424dfaaa5c68b054638f28b9c16722e6073218bc6df062d5526030802aaa8f059c0b58a8caa8b2c9458c845b163d550e5108a0f08b6285a9fec1b927f94e9e26193a68bef17dc43c55418b8202fc0e2553f98ba03ac4f0519f8186467c347553d862617ac111553b81720712243c479090d54e603480fa8a37116c28d84d4aa6f519c06b537789424ddc25a446988d23a8aa9ac409080a30fa3d9c5290f6649faa93c4592a4d4ee607584a127720712922c55f0da606b40a183ed2489547e1cd83a7076629d228dd51f0a3554ce22d851b8abe16f428d4c598d623162a97d52f19314c76386931caa5b03ac250952caa630ab406c44258e1610943a5552f8da63432a96d36903a554ae34384aaa77f12849df55298a921d12904c56f241131b61d683a118d9549e09b89ccaa4b15bca339504aa471c2c3a25521881a101465e47b98ec61ee2a8fc825105d547603d818caa37012ca7453b78bf24eda1a2d143068a430a811d0232172448c199902eaa3317fc30886ea8e1f181c308870f281d545e051951580c203ea4c1ca5300f2260a320c0530c81544e35b8744aa230eb41d08c76aa1f013c117550d809e53baa85c0a301f554262fc870eaa0f090c122806d0cb154162b7920925862732239c497236611caa81c20d04220afaa80c16b06f14cce24a9332a9ff18ec11754fd8bf6182c37554fb80c2023a99ac41f266953e62fd860b0dd1539ea738a7f07562952a7bd4c7206a4024a7ac327205553ce385874aa9e314fc2d954498d4a03b4a2454ef8c7608c206cc0a701b153a631f822ea9cf0eb41da8b9ea9c7040c90c54e186f21b441858368a9a711e4a1452738cba49caa68c41b22e9) (q (ReplayFast.packedGroup 6 0x4792b3fc56928f151c66148755185550de36d926ea3ef4a440c45071835a50da2c1c56b08f2160a608c4f1182141ae09e9470a0d30164242807f10c2198a831c3c1078612fa115c28d0455418626193329e9b1c643314efd8c664df272fc04b285a0d7406d80d5098a00840b08159149b15d493e4295a74a5392115d0632d0641a43128a4d09020a74822868b050a0a54838967f20c208a4115804f008a18d47f48efd1cbe41ac1a182710306291a14ac2851e9a18fc830822d00960a5201ec03d23ed4186830835d007a3fa2b41c29d208a5a06142919aacff0a84832506186ba0d7c7f4907120c247daa3ec5c728f941861af90710a320d44830875b20c52936b418efd053a411434582852d0259fc150804b20ca57b48cd822920d641a41ae848504de3fa4831819f03062932b41c29d208a1a2c1428d6d20d6186c1509065050a0114a1690712d0259fc8cd822920d20d441ae90611fd2418c01e85190eb6475425681212d053d7e00c80d49ab304ac6ac4f4d850a18fc9ea96812cfd0a567af8f531e9a0a547ad56918a3200e43ad8862a78f011c9e3568f8e421c0c37e8320a11f182c3784977a11e02f405f8976a11f260405c8a30a0f753f434f4a15942a02e405e8b1c9ebf3d7c836829321093d7e154829720c93d667ac907f0e32423a7acc7150e2641ea2fbd68729563d6402285f705163bf4087899f1ebb02fc50b4a15942a02fc4ce45f7ad0e52ac7ae82850bee3d7cb46c35f294d17deb4394ab1eba3d6402982852d061b442fb948ca95752ac7a682871e9552ae14d828b20893d767ae829f051641927aecf5305123d327acc28529565a0a2fbcf5f06a23d3c360820b0c760a148e98f510d3e3d7c7ab86291e72146422786791eba19bc19186bb1eb21c5432285f6ad170a1431d869ead13182c34f5687850a036ab42c85f0f815a0e142968101b659faa16c35f28595a06151828b20d959fe7ad828d1e9959f68cd852cacf707b492d4bed83ea595a5f2cbe517d94f26316846127920812b3cd2631aed59ceb399390a8fb014ca3e5677840607fc0b79360813310141cc80988ca3143c2b9855707161ca432891caac7705ac37d84132c754b4637f92d0aceb04fc28e5673905259c640f84d4acdf1bfc9b5566b83ee462a9e6c5bf0a3d055e0ab966aa5e304f497881be8ef702ecaf9877b27991d663ac880108c5561e3729586acdb006406b41c18b7e04fc0e0566ba6661c8ab34c6a50e81599e2e080bb22ed599637f9370acc7040c9e141dd836e05bc0f281dcacc305bc0f29348acbf160496252558e464b8c32e9254acbb03a420a81d0acb704dc95e53b9835a02ec9dc5659abe61e42b2bc3f7295d59561518f26aca718cc390565182da49b298fc1ad263d593e85d824d21c952162619484aa1f18fca8743838426083c1c1564d836e1ccc21383e2ac03192433b82e12c01468e8d1823cac9710340b3952cac931c0c2c092ef0e4a18c498b46cdab1a45a436685b2a4ab4e949cb813700e24952b23c3af027e01ec9b15645882e110ab21c109030d5906200936a814b029406b563f864e44dab1ed63916b158eea3c81d4815f02bc07f5639970a1b4c5c0563782e24682a0dca2728362882a0ed41d19cd58d6248806708fd55f609b957cac671ac49ce525f8846497ab18c70324594d1e23c85cf0ad6143409f85bf253a061c36887850f1620d440a86f5268e4b322c1c169268204f41f687850f0e20d43c9858d0b06070ab17c0bb24a5560e1ef817324da010c381857b0baa14248c585030b32560a36bc4d50ac616e436b509fa86a432c146909eab5715840b381ad028656e4a15833d1c4521d691992da868b56ac43a8344868f0d1c854562d86620cb2891d12306560d048555123a1720cd489153f988f203ac9fc52db8b7e4b6ab15c1e525f951c61f685bb246d514635c91828d530b54354531b83de514229dc4790ada14ec40687190ed24aa292ec703070d37b613e802a888f105c92e817326361c0c18a93d707ee4a7c22387290dc651c43298decac5348ec1ef804302c1589e381841702e60e1c2c0929f25de18c4a0356258bf2194c3788726a86f11e4a1b41e18a72135a055c42103ce05bc8fa80ab03c14e560b081a48daf4e5494245f78bee1b5a29cc5d31046209c3b287a50a71588e9a98616ac430b141ae82c2a4bb1c0c92e406f80de091a8c1d23d0e5e4e72044c1710112460ab0fc7630f89587618a83e6a3c71a6430b51b3a3664b0a844c5c32366541283ec62f0e453fbe83b828905420a7c831907d1bc23d42433d1e310cd373637f874a9b9317a42f88dc904452a6e32991ca941b144428985a70b5237324dec9bd1fde42241a19076937b26f47f6833d1ff126f619d834920fd260e4c189bd00f601d4506498393062a6ab0dc63308e9586624a846eac2f469c42a561586de2162b09c333066e414aa9ec7c10f561f64a9e457f82e615fc98e56118ce609ea124c249049601b42ab560f9d7e25aab06cc6918ca1d546245469ac1a51a47e2560d85b60b547dc560b80320044049557faafe2ab2b04c6c10621581e315834b00760882b02c6210441580e12782208f771eec3e39601847a001c13c45b18b62078a0c4c399031157fe079816b03a557f60f992b4a55315ac95455fb8b724c8aafcc06128c957de0b781a71d8e) (ReplayFast.packedGroup 6 0x5a540554a5f895a02ac52f81f51da611c47ab84f108b6306a52fc0ab09e2297a4e7d3bf104e1e944e78c0710421e4c41180eb08f22b7c0d692eb03a20fa49f34adf8156242c2e88a2d1da6589c5738adf0a1a1574600c6fb02d61d925a1c56b2535299623c964a8cff02ac33f850913a119fe33f8a63980e273e17b8bf2938f02ec0df87950f1210fc0c2467f8cfe1c6ead089d08cff273c38d80ab23e2041c532850314c62ba42b494d117e6040433f89c71686297c03b9173035a2b925a1c10714ca298ca6880ab23e21c6c2818ae9139e15a45f98101180219fe350810701562d0c51b847901da01dc26d8eeb104613f435b867f10262d047ec8f2f0962555a600ca6515d21c6c5338b4581d611e40b3937925512ba60558503181d299638d80ab23e207d42788b47020e30024e7c0ab23e21ce44858b452b42273c53281f51da613f42818c2309e230542388c0d08b6316c0808fc294cb1ce448595a1139e02ac8f88b450e36140c5328c0d02ce4aa43c28103103e4dcc5318c1c88e311c49aa819e94c713c4055471b8e3653424e4c0bb1e551c6e055871b03ea5b1238dd5a1015647c435881010e72242c38d8a3714ca25ec4e387190d7213f406d8a2d1e6602ec52e471b8156140c35891f10e72242c38d89cf168a303460e807709fa5a7c574471b8156140c8f886b10e72242c38c871b074249644e48a62ab4314240554c018202271c7de4bfd8ad656824e4c16717fa30044e495a180ee4a32531cb4514c628da63ac5bf258113de2e080bb035a13dc63a53edab4a10ecb4c4c2d83b20402486c4fd182d242e61680ab0af2243448586ff28a21ca21c0c38110fb21f4ade40858aba116c23c8084a5cb0e6497253d78dfe4e7435c8728a6f706b44435309a4123a8c02884fd266543a60b78b4897b306b423d9233039d0cbe0d680bb0df645ac0b584130f3a1e7c3c987eb17b24bac197833b06f130a637e92e2835306a41f340ab815630a286fd0e921260cd486f5293a1260ccc86f4f598d9257aa602c59d0d112b560b989bb034d02ae0558ad5180e3d649f68c2d180a303c94989d12612079c5758b470b7606b42ef8845020659745f95309981e4a4c4e8858124a2242c486844b08024c2497187230aa21bf49d293970cd21ae430b8d7700c257a460f92d31d962d1a984c44b080211345c48c0f00f25a347658b4725a656fc60f865d09d6305c2dc85df108a2124081881315d644ac9e152d381d6568499f95b2a52713d460f81f1089610042808c17121a242c2c095f7168e2fcc35280f309aa209c3d284dca4a31c043338728980b02ac9f6866b0e463d64931855515aa301c6169265180a1204ae88c1f0a0e274427c8c1724a249b48ef95bf171149462dc81e715d62d1c0d6816b08265304a144f59815630a45338ad5180e4fb4b608c2d17f63d646029251168e4a4cb63529d88325afa949c169180e0e140f586e515d6274439185bb0cd62e24607839d26f549467ac8c050df605a44858c0708260fdc22683850dca1c8c5758669171245ac969839d25253d66603870324ca48b46078c250b6e3d649288b4726124a72928c07b17113d66381922d070a301c20e817b2ba649447ac529d82ce4a7436893d7253d49e693c8186ad8302ac6148a6727da2b545c496c10cd6303c03d83a915d616ec09e81850f1221242ef56c194ce5b045c4487f82d221fab60c3a906462bac09e96c10ae61ca4381938318095b061c296c0ad97105c2255383a7065aa23f0c7e10f0d5b26787824d1e0d3d666038703083a48ac7ac56c787ee1132b61c41d08895b060ae8fecad7f07ac225536f80864dbaad1c0a322c951c60f8844c931b07c44c6533182ba40c2384d199040902ae61487090156301ca38933112162434a288722a66330a438480ab180e51c4485890d28a230a438480ab180e51c437f94e514ce1b449149309827e2baa055c42d0a2e02ac1c29309252e2d1a984d30913a249649988c04a61310b428b80ab070a299c2db9309089a100421083e9168e568c57540aba4b23014485890d01562d1c99889d12d43106caf25331820e534435086b117e6271c60f840f2b694c26216844b2bca0e127acc38508951c2692c9309180e30a45758c251216243460296bf168e108405596c114ce48bc61592490a861c2437393311eb207ac4e896a117114cc6319927d17124cc4b5081eb13a14c26612890b121a51c437f857326115b065fd8c0515d616ec485890d0156299c2b39411a8225aa2b5fcc0515d65afcb608bfb2d865b1620d844aad87301c1ff838f07da41dab60caeb1852309491796c0ad7f309460296bf0aea242c486930b15d630a4b60cc2b0aca5af45f956bf839630a457585bb14ce07f4a548bf307d20fdc20795b917f55af62dd81ad273e213ab5dc6ab0d115ae629496b78dca0562b5ac01f005205fca0756b38ae61ca2b58c26321cd57fe20795fead5f0734422853325095ab622d925288e3014423856ab82824d8aa22c13d288956960d685612b495aa62b39340ad4f05a463c56a58fda1e3495256a3848a370c32b874aad4305a42b3938318f15a7e3bd8c14ad3b01d497d4bf9827a2fe2b4dcc2d0ea230aab4cc5bf2b454fe60d693f8a77317049dc4bf9827e2fe2b4bc16900ee4d1ab4ac4f1183d5a4e03b877aad0706b4a1552e7a5ce))))) (q (q (q (ReplayFast.packedGroup 6 0x232874c399255130663a889749163306445850d3939a477c75145b18852488c0bd85b0a187565c48c502d918a306603b895092cb114c09b813f1832259260acc15205a0cac19a95c2a143158cb5e4fd98cd6024a5fccbf921420a2c7b44fc38a9a1c921a3c32d1f060d1c8914f83865a0cf48914f33a73e4f0a78cc33f20e53bae28389509db3005c0148025003e4f6a76bc96b0b76237a4e4c0eb139139e68c581f7115139be27e89569b4f14244544d2182de3aea68ac793108e1e6a615c7932ab5309e00b8029004a007c41588cd112a2354469816907321584954807708b61e2c40a9556984b114c00b80290ae6171cb5c927c984713f445144d780ee135a60fc453002e00a44e696b71d4530760d6927b25a9306e3818c10983315cc372852c8cff1b9433f44db83ea005c0148f1909b6058260bc5c31cf119fe2ba867e982b40b473783290666430a608c5d50af2503a607c1eb2ba9302e0fa844c98131c0c2ed817b281d300e0d6947727852ffe2cb85990c9d2ff62b192cc97f719c4313868d233253625fcc29b050e3e0a5fbc67d29b52fce1fe80aa96932d248bf8d14971f55340df4b499a4233a25a3c16717f92d067d087191f692bb609180da95d72bac3898715217a0a6c7cd4aeb95d61c64861829b1f412bae869829b1f691cae34d872a95d3013c1ae822895cf18fcace4ae5888a113408c8ae183b2545256fc10b1db129c636295090dd129a60b0800f27bd299e030960b01fd297e7b282871efd29762ae84d788f2116c250955725da135a522ca5d148a01dc5c74a5d80ea01e45384a37872604f47f64a2d83d611324e9cda718d5274678482552129272ea63903488e701dc2394817a79a59d4314958a90234afc0db84250e6646546d6961d07fd1c6e383831f070d19fe0aa852c8a3f0144999451d82aa561a27fc6e52411136e1fb9644815702ac57441cd81b63d5a055c0ab039a5a5224dc0770ad2059c94687191689073623c81cd0ad219fc055851f093613fc03b8489101e207c27e8bf301da136c26b86a50942306227fc67f0a3a126c0e680ab0ea2301c57589d103ee479427f8c250b82128423c813f2ce64bfc9a686a124e5126e24d871a8a3b02ac28489d28937204428f81cd0ad219fc055849b026e14742bd881715da170405d966724a62064038881f034a4efc87448178a3e07342b480ab0ea2301cafa81f50b6a067c57580712c5d147640884a10a3e11e40e68569145a170405d966724a6206440f810d09ad126e0e6867f0156126c28e91e5102e29a451b875103de301a40bc0ab23ca073433f8ed303d2301c3a88b488a3b204428f8479039a15a433f89cb0a3a2bb440b8c268a3b07340558751180e57d42da8aeb184a14749a596669397204428f8479039a15a45308a2d102f4bfc05d87132779204640b80aa8937147c055849b1022205e52f881690234efc410881b0cca599c9c88ae6893719fc24d8aed14d206b45318a5e893702ac8f285c30a3e07343a8849b180e4efcafa882126ce28b228fc1cd0156116428f91e50b86273409b89cb10221d4460381f72bea29745338a2d181a25ea533c0ab0a3e47940e688110ea2301c52e81f708b2273409b85690fca274252ec1ef168d20464e580ab0a3e47942e1867f15da14244e98811180e07bcafa8b492d2629a24e5c0ab08b2147c4e6813723ca19fc24d84fd1831126e52f8479039a15a40558751180e07bc0fb84fd14ba2d0424d89ca8a3f02ac533851f15ce116c27e8ae294cf297c22d8c2494bf02ac0e6867f14be07d4603875109fa340a52fc0ab256a171460b451f8156147c530845b102f13f452e451f984a116c28f807709fd20460e687110cfe5a6a28fc51f039913fe05589d109fe305a28fc13f0b7e15a440892cd0e321c4c0c2924d0a3d204640888170cca1da4996490d8b7e15ac99e9674839b073461580ab0a12243457080ab23ca13f42818c1715d6303c4e88c2515be299c92a80bb14bd2b860558509121a07a4533490d95c20604055857909fa140c5728c07121a0e142cf9269012e2bac055857909fa140c5fb8c111812272c609969717fd2fde0558503181e060405584fd0a062b941c28bf700ee27425fbc0db1db202ec4e84ae5982e2bac60789d1184a01dc09f843f26c52b8605584fd0a0647940f781ed09e2301c06d8c1715d6303c4e88c1f0b8202ec2b5807724a6116475186e517f60ffc1f683a51f29297e368845b0aba4ef20e6cc2b039a2d1a486cc0701561794afa8384839b02ac0e6890c939f03acb1d490ba8f21d942c68c20839b073438d48378dca18f69848722839b242c2e880ab139e059c0e6863d01d6140c570856b08f254b4a14935b0e7a16343b2463d815613c45724473874a5aaa0e6c90b139e059c29a80bb035a12b441b879d0f0e45ac0e693c312161034603816708e604dc5a180ab0a0613c46054473820e036c0c080ab0af22fdc79c85e114be2734904863d08e6043476b4bf7815615e409e8bf924121b942788bf697f304fc0c080ab14be2fe460186f30bc920de05d84ad0f264bac95e81c107d204dc09e80ab184a2fec2e186e5266d14d62e081ad0ba21284a148c212a9e14d43ce873b106d273e0558503139d30360d68a63acb24af252fc1f9085a0e124e7cc0f020e12b44e780db15d602ec52f8a6295bf) (ReplayFast.packedGroup 6 0x4bdc38748b1915a23e4765882b01fa25b44a048ad91f220ac213923112d520ae41588f891571be40b48834914b49f41b18528913b0d5c1ac852e9133114c00b802902b254642964895acee5172415c0fd0e223afc07e874f12ea10640db8025003e4a5c9b881eb0aaa03fc0f144d7862a4fba07ec82b1db225bc459895f113a03f426b89490dfe59bcad88c1108021a8428181650a12234449c93f9113d135e07e88b312de257c92588e1035a135c27e850312ba254c23c94291155135e0b2816b183624da07ec4d701fa178445945c59162226207ec8b309ae005c01285c5119a035c00f882b01fa1ce44af88950d4a229444d89c9119522564af88951f8a03ac079889a912b183430386b289af22744a2896f1166257cb3595f5183e135c51088bf02ce13f446c853512a9135e4b788b32bea59ac4af88c7115a22542b080eb1182235428184d711a5231e459896f1cf206b445995f512be23044ab95f301761e440e088c4918313f4459489d918225bc459889d12be17547199259118e140c4a98909075e2d14455c509115523064b788b3113a257c2ea8e330a12140c27e88a9118a255c5328950914b13f448c489d92de22cc4af88a50a0624ac44e89370dfe5904ad88c110d42244c0b29071119d227627e892d0a0624ac284889d081a03ac9df88270f4a233c45dc1ad03a12296459895f11be45b43d088251b4e140c27e8957277e2542415c82b12d62294466896f12be005c01485791812239c0f48c1f02b623a445d88c10af230244af8017004a13f428180d7184e5994229895d1be6249c72248c1acca231a45dc579181207a44748c1f118222b445f84fd0a0616fc45e88bb0176116c2ae902d24a5230660f8579181223ac27e88c091d715e460488e9002e00a460f815b08a60094475892f09fa140c09f80d7125a511c49548eb8af23024474816907321bec60f85cf002e009400f84fd0a06035c04888eb12aa34744a648eb82d20e6437d85cf0a1a15849528785233220d2474cc1f113a2884449889518460e640b4850325be2282473c8a5119a25bc2bc8c0912be239c49a88c509fa140c8c5839902d247944ab895111d24b7c4b148e98b8a170c45688c18a06309a452c8cd12de22942298017004a007c27e850301ae230444f893b1272234405d88e903d222e460f809100ee24fc77248e9913e24ec05d845323ca24fc7ab48c1804a007c07f92c0914b20ac4a084191d96233447493610aaa05942a2882b11b62304452896f12be498c4a780770a164d1c612896091d32334012801f01fd233628488b392d620ae4b7895f0c1a181c41588cd116623a447588f12cca1acc47988f5a4b6047495f48f38b72599428389530ac6181c00f8937049623d40f29285118e23cc47048f5acca16e428389530ac624849428845103e3b0c070946891e7249c8fb48f1acca4a744a448eb919a22cc39c929d12c923a6474966512b923a64af860d0c0e1ce43a9893b0d66246435281eb0832496c8468919082224b2459ced912be25bc41588cd11d222ccacd89649167492c28388f10ac623ccabd8845108e040c40f87931d8603cc4758921119622cc8b595e5082e244a475c167119623ac9e1890f0802502a479c95d09ba2462478c95309ba245a474c50712be1a8447488f30dae23c2474c50711d2252c2b1895f0c1a181c47a87390d6523d64ae86ff0e66430a474c8e912bd23ae09e956f263d23a635086d71dd523364b7895f1152233447486a112be23ec76c48e98c1a184430385ff11f2566c4ba84dd1239233641588e912ae3b2c46284190b724c8c4248789119a24d4a0589252d52237a474c96f2cca2592473c16f004a007c48048cd804a007c47a48c987f2111226ec0f30d4a105429884dc90571404454895f12de14042ee88c9119a20ac47388e91dae23ac303801f09f2254c9698f67080205940b589370e06091c1c548eb91d2257c27c88eb11f74a6c46f48eb8e7e4b4c4a848e9919a3b62473d24b03fd20ae00f8501004a233407e895f002e00a43038c211b0a38cc1258fb918f21554474882b11d608d4473482b92be23a4610801f0a02009407e860704963ee430688fb10561acca2089369057177400b8029004a007c925873312523b5c41584091ddd23ee90c85310d4256c447d48e99842177447489131d7624849258733122a3b5c46584051ddf06b4a6093ba9d77104c96984f9122d31e64af88cd1842007c280802501fa181c3068ebb0d6631e47e248fb8d4a0ba447d92d309f2254a63cc9750d4a247a610c0eb22fd240607f9348919b34847658964919323144b784f90a02007c4648025119a23d607f92be919b257c61288c9126a159c2ee8ed7250a21243c488450b9e005c0148025003e05a447a88cd11a6143423c9665106a1bec47048f58ace23d409f896291eb05a463c8b431201232628085dd12be3b5c61284f90ace4a144228103002e00a40ad85dd03f6007c04888c902ce30847b381ad11a5232647888c911ea01dc09f8eeea65b10049e153098b8e38e20c4c13f031125964a2875312e9249e09e8965124d4bb61fb8448a59b059c0d693e8a58306dc98d52bd8832502a94dc5bb035a03ac29893892d5d4a3619083e6a4e707dc8f252558b764b028ccc47912a1465609f8ff2a2ff03b4474496d8ea225b2046c1e502de)) (q (ReplayFast.packedGroup 6 0x20472a803f0f5e1db43d68781049e143c69b805b021e094403e8db7030223a40ae836106a6399472386c1100d23a605a82151c9e0a9415f8b888cc3047451040818f5e1db40408d650cc21ec4420824f0a1e23a469b94c5092e39649d1864724423992474c037049e143c28a805b021e094403e8db70302056a330c04700a234dc6db805b021e0942040c7b110821ebc3b6824f0a1e01343308e59298a586c69b84810062016c04088e9030236146db46618a1e013432386610cbe120438b93a31cc9394e729824f0a1e39e22f3c24f0466143c2a4854b0716395c2f387b50f5239bc73cc62d0c4e395472e84771aca0a6ca754e6f8bce1ed43d485490a9608cc1c58e571ca7580c0168031007634dc6db8e459be6377a2f3c5490a9608cc1c58e571ca60dd4127850f1c8a1e3c3d38e6f264e08fc72c85e72c0600fc0188e55298a34da737c24f0a1e000402d96032c0a34dc3168e59298a3952173c05d05ce08e272bc323064e56347234e459ca60dd41278e4505a208ea722ce451c9e394c1ba824f0bde395c7238311001239ba72bc6471cb2394c9038e6106ea15242a582330716093c289851504260c841a983551b6e399435a96071cba1ebc4048e571cdf0b4411c4e578a1e017402d8d8f1a6e531471e8e551aca12c48ea4e458b5616a41f483e29c7b01042888515014655226f9c50f0a2a369e0cb815a9b0b143c28a95509a8b37140c18d449af737040c18d409a8714f4a78425184a200c419f81831a86580a6acc2891f513476aa58e3d0516442a63ccc7905360a8c14590a498f331e47b682871f0d31e6146829d1ec1309e14d82a31c2930968d6950f24f9308e1a0963e984318dc4464c1b803e009407d4b498e222d24570874f19c930661a283bd1829305e2ae92ae982304dc9c84bed95c2339a271c5d70a8e138c2d94ae1969229963a987511a25297e64d875119390d161a28a5f243a400c1a0903e94c7333422d8ce2868f1d44596432d868e448c1964347ac5a0d1a52fc345243a0ce419e900c9393081446c915892db12c447340f18cee0b8407891b704f1258e1eb8e568e0f1c1c8fc496194be0a6c145909c92bf06dc9e7495daa7e03a4ac0495788de4ed4b2944e18146045c270806901fd25562df95aa8edf00cc3b748e7807e239a483c02f120d254e0568ae0810b16f404247e58ad61f92398c7312d75254601f93c8929f1584b3a494d8ade422248dc0eb2b690a5e14b891a922718b448940a1851a02824a5c3371ab1252608b9484927f044ca8b493b8ac24f3201ec629007924e602295c88dd71b1437549378b76578a15dc2bb1af502c6058952a926302c4ad3492f8b8e465a496c4f501f924ae17b82f1180d24a68e5860329b5249e07e92c692431cccaaa491b8ce645c248cc0d32ab1245e2e19524922b0d740278158922700fc231490fa4664baa486c7010ca65392484d6b30de1240e2dd8f3287df0fbca9d49018e6a4e6a47dcbc711e70b1c05548f18082029c09080d491d710dc8f048e983060202473c62d28a6081246cc62722cd028616680a10251235614e82a31e95233646988cd2085234e12a82532d9111ae2e3846a919f0a6c05548cd84be4162465d0bf05463d92463c8c7119609b41358f149197231c787826f21cd231e129825504ae3c7a462c8c5049a094cae348c5918a097cb5848c5a12609b484b48c18cfa484a45fc5fb211d22f679d9009054602aa458cf411e920cac79f48a38c4e5362450c54b0b65227e44f90f905b63f3a44fc2d505a63f9244dc2a311360b541698f3691373dec16d8f2c91330ccc78c4893a086415c1939058905720ac82f82cf20a920ae16a82c920dd1d9664185552505135e2c081e7272504160b0802b02e245ea07ec0fd0e22041475f84d689b703cc20481d089af25ac0828509128a22a40ebc2f7123d041607e84db166e106c92c860703ae072c4af8025003e135c49881050496246c079840f1f9a08d448144d781fa136c59b94d10d42106c92c84d711be075c0e5895f0c1a184401286070bfe007c94d8935123a22a408280f3081e07c47e044d789b6075c46f80fd0e22135c59b92490a8622641fb94a9166d135e26b882b0eca2312415d259166d1d964b1882b1269135e00b802902b61c443088ea7118a25ac26b8963270224d226bc3f709ad136e07e87110c2217fc26d86e924e618442ff80fd0e22136c3748c1703ae237c4af8453139a04dc27e85030eca15b445184a1181a228444d847901e64da49664765835a224c53188bc89b7140c2298ea312c6114c75188df12be03f40eb889f09b6173c286855f12a211e449a86f902d620d43b288290f3e4b3c8b5892517da25d244fc9511cde114c75184ad002e00a40ad845312c6116c44f88c503ee4652451c8a3117a1f944a548ad81723a4a0f0c16b094203cc23c856903c120ae1d092b883af075c415896a913f231445488df12c6255c4a8902d08f2116c48641d78a1203f447c88ad036e22c42a281d7117e3a34012801f0a06227c07f931a913f005c00f8091004a035c45c893b11a2227c92b8938917f03f460c88f9116222ce2aa937083af15540eb88b326d63062458c8f9004a007c458842719064d840f680fe916323e445888b3252a2512459c1ef128922c660c80fc915b23e42ed80fd0e2205bc45688b10af6) (q (ReplayFast.packedGroup 6 0x16ac2d385110a2a36dc0de8e4b087228bc0c18ad11a6e377c1298e2100ca00ac047811901650ee67278d65077236dc0de829f007637f410685130a22392c21c8c07058a2b4413682531cb2118671083bb8ca61caa1dcc8e91c9e392c21c8d3704d62f021dbc03b1bfa143c28a95691c9e145428985a90b560f94190836f07c6105c1bf8e21076e359472584391b6e0cec0de8afa876f392c21c8253007637f410694251cba0a841db95df1c7a39646c7864705a646fa1dbc03b1bfa012c72584390a1e145469b83b702be36dc0c1833b14ed0ede28785150a9614f49ca430d8a1e151c29e849f0986190217fc6472b9508ee09082c2843b0b54aae40818c9a08ea028c50f076d011e28c84b1182500fe5a48bec8077392c10a80811c42083c01d8e4f08720a6412f80470ca600fc3d487cb043a0bfc54d8d8f05b63984028823b8a26144431793d0843b04e454d8d8e8273041c085810d1aca34dc0208d4e807f097c01d8e4f053208ec10d821d007e189c72e40478076393c14c8215008e014616080aa808f011c6ef403f8a1e00fc01b8e5508ee3592023c0511a6e097c11d803b1c9e0a6472c8621043a1ec442087670272125c023413980a234dc01d8e4f0532396410a8e550272093e15f80aa82730204710806504be08ec01d8e4f0532188410e87ad0fe2010408f8df31b6e04e4240809103020eea09cc25f047600ec72782990c4208743d788090102388410785130a22558401e8e611cca19549e940519cb2097c01d8e4f053208542878b89061a0afc24284771ca900ee6ef80510272047c01d8285053a036c2638e5c807709446db803b023e0204710804100ca097c11d821b0f62210412783b91a5a39621dcc25f1e99093e0408e2100ca010408f8481012504e6028850f1a6e093c09c8e59061a0ede2408485274e3952186c0310476097c10d87af0eda02047108d5b00fe3984a768d8e849f0a741868e5c827334dc018825f04760204710821b0f5e20243b6813900fe363c2888515041e01a4051802b009236dc329830d1cba189c4a484e11caa283423086310a32399203fc059021a01fa09ccd37006208ec12f821b0f5e1db40408e21027236dc6c28181061a39745fd8e6109c20eda09ccd3704be0204710824f0a9614f409b8183034a149472a8139021a363c2708e61061a2fec72e430d857a131c57641398246143c510897b08b60ff44c084fd0405014612f80811c4201443298d650536083c10a85130a222e2439582c280a3359401b823b04be0a6c10d87ad0fe2396402883ba808f011c28793a326aa11d473284ad0c721c5c72e94cd0cbd014672c825f049e143c28a85470a9214f40c081391a6e060c6db836102b6399439380510e2e395424f8485179504e60c08d650102388410785ab0b4e144428a806502720c3472a8047005602cc08c849726e90c363108d65006e08ec12f829b04361ebc404850f12a2118c24084ad024a288405d9544827309446db81810c4200dc11d825f0536086c3d888410f5e1ddc3d3878f049e0204710813f027247bc6c781190772011c72a85191cca0d5472385ef1cc2191432f83a1061917be2a4854b03920e1c2f3c1d9285d0ee601b823b04be0a6c10d87af0eee47bc6c780811c42019410785110a2a00ac9ba809b090203146ad8e61092e1adc72a84b11cb9093e1278db70772097c11d850f173a04fc56643b98bce34dc1278db7007608ec0408e210a26143c12f85ef298a04ec5ce8e5506de18b428c82211cca1eb431887f107721bba2f7c24f04be36dc01d823b1cb258143d687f11cb20eee38c843f0775179e1278db70476152c29e807104ca060c0d28a468a4b013483043b791fa363a188c2c30155093e2878515054a058402883111842093c73243119caa08ec6b282150b4e166472e84d1054e12c41618bf4849f08ec287815d0302152c29e851502c2010c0d38d3704ca014472a862d054a359401b82210f5a1fc418887af0eda1ddc12783fe862310b438a83ba849f241c6c7850f050a043c03e8083000e030c22d866084770c8c19f8341064e36dc7328e470476396413382a51aca14548f58e791caa093c69b42a58092576a127cc211cba08ec72c8485054e25b211dc631111902062f3808106720c9c72783bd1c8d0206127850f1ca61ebc3b680810c5a189c31586211caa39747328e5908ee53146b28d37006e016c087807f00fa12040c185251b6d020612780811aca08ec1b98e47054a045c05185e7077a393c10a82991712377c16081d9098e4802152c24f1ca6363c2f3823b06e6391c1de8e4f0f521f2c21c829905a60c0211dc0811aca394c3d3878f238e179c127823b1a6e016c6b982390c92398415282d31b1d0a9608b82a5256508ee1db823b047217bc004805d0622363c72382131c790ede1698d8f127e0a960ec8dde8103394c3d687f10f4e1e3c2f3824f01021e041528e651b4e0dbc21d8715076d369e6ef80810bce394c3d3878f0f020fa410a82a50a2a144c7378e4706420db4021850f1b4d0a962f38e530f4e1e3c04087ad0f020a947378e470ff239e46db8e8d837a10ec1f94e798a1e1454021835b02c139be1f485ab0b520c2c1f24e5782b623a60cb8dde8f03393c3c08dde87731c441dc478184a236dc1de8e4706e62162128c50f0a2a010c6d340819ca6) (ReplayFast.packedGroup 6 0x1c5c32f400b8516027c13983230a1e09443e087ab00160d746e083b91b620d7c6ea805108ea371a1dcc03704be086a1aec7d90f560a2c04f8209064600d4095894b10b20c4c1b783730bd617d4111875d00ae21bc0a4ce2d1c860d7c6fc400b85160b3c04f8251234e1f2421f80b30f821f643d5867704120c8c0058dcb1d523b2401a812b06be0c4c70885eb04be459a059c26d0601002e360894b0626372c005826d0c8a187438b883a80e702d42cc84590b4e1344287851914c2304c0c184b11d29011e05a859908b2169c268850f1a9a011c69340518166116405a86350076169c2878599051601cc26881491a9a12c4028822d1826013c28c8d2680a3353425880b50b3211642d384d1007200ec04f82c52c420d441fe8d2700a234ea0a4c0b500760a2c314850f0a9614f40878149058a58841a883fd034a0d7413583b91b9e118628c818314a50ee61458039013e12c4339919e86bb02d42cc84590b4e134401c809f1d2a36f473484b100a314640284149816a166422c85a709a2143c1168b89009e09ac6de80471d2904a614580aa80e70834040803b051602cc314844f013e18d410485130a2201cc0a48dbd1d32013c1ab867704a208b40948e68829302cc01d828b041a02040398149013e0d741bf810f07720d5c6e08dd308720eea1dcc0b3041a020401d8073051605241dc43bb859e46e21bfc5ab0b523b3c693435d841a18d4289851104d6094c6938d33009e194c395822c82930d7415c8dbd1a4e09ac5c4407385161b4401c844f013e143c2a5853d026e14640d2814906a20ae45308b8900e609ac1d783851a5501ce1048d3d1cd23a64039812b2c3e09420a4c53d0a9604dc0d2828b013e0c8c2878369029206f443b8ad714660dfc69e8e99021e09448d780c086ff143c1358d4504a60e74699837f1609052629e854b034a143c7438d411af609ac529403d8a3200e401d809f0a1e06f41dd880b007a120423080c10eea1dc43bf91a7029209440c093131be9118656b82f515e90eee04f87790f061f1c8f7814904a237d46d4830d8302118a059c6bb016509461678db88273041c085809300c23602094c6c10f82215c321872a816702cc6b680b5058902ce6b68459016a169c287859906ba0d4415c83fd09a209dc0598e691cf636ec71284b10a32094c5e740b38a92152c13b8389016a166422c85a709a202cc28c8dbd1b9e12c46d9825306e62ea2059c0b50b3211642d384d11ada0a1401c803b013e143c0598bcf19a201446e782f30b4502ce28785490a9612c474a8277071238ec129837317550146314850f179e475466888010eb6469c74a82f3025100ee287803b1bfa02cc02881391ada577ca6282b705720d7c1ae83511caa359472e8e651c9636dc72386292d2104e601d8dfd0a26143c2a4853d077604e4732863f0e521bba09cc1391caa01446ef82511b6e146436883bb1cb2143c2a4853d1c961c9c18643bb80a202cc6ef82511b6e04e472a8e59007637f428785490a7a0d7c7328e4b0e4e14641dbc26d0e2e2f7a186c3430e2e324a09cc03b1bfa0144287846080a3392c69b80b3007637f42a5853d076e36dc0d28183027239641dd849f1aca012c15b830d00a250b453c83431cc9127e01d8dfd0a1e127c32084f92355127e69b810f077604e472c803b1bfa02cc1db8db7030614f42a581a504d6151c72a849f0ede12142588a791cba0d0c6108e64877704e472c8d37007637f405983b71b6e060c29e854b034a09ac2a4835f1cca1c9c38b8a56827334dc01d8dfd01660edc6db81830a7a152c0d2826b0a1e04e452983bb06be399428c8e5508eb12548d543bb9aca02cc01d8dfd0b4e166494c87b7057239542688e5d0962293a1dbc50f0a2a013c1ae8160827300ec6fe95ed016700ec6fe83b701660d5c1dc40b3877602cc72784751cba0a847258439180e00ec6fe820d0a2214545e0826d04a609ac72c8e211a6e019471e94011b1e04e45034477895a190223ac0b300760aec6fe43bb9b6e00ec6fe83b707720d64732842d077611d472a851901660834287854b0a7a2a9c0d293eb03ce07c471e8b811442363c0748c5e88eb00ec6fe83b706b2399405983231c9e143c3208477095a397415086230d22366443543bb9c9600ec6fe850f030634dc1dd8e5508c3125c8d543bb9bbe02cc0c18d37023e0604732803b1bfa012c2878519011e2f8403282531c410ee62d485ab07c902ce01d8dfd0166393c6b2829f041a144c2888e4b07720b141dd847504a6118223ac0b30a1e0eeca628e551c9635941db8e4f007637f42a4854b095e36dc0de8ad70a3239941ac84751c8d12be01d8dfd01660114722447584ee38841c484ae877700ec6fe80b3008a143c28a8e571c9639641368d651c9e152429e8db7037a1ca438c8ad8877300ec6fe8d6d171209b472c40b39aca34dc08780b3085a393c14f83b7007637f428785150a9214f41dc82c5044a392c135847506c639941dd8e590e4e1c5c6ef89c103e2056a1ddc26b077511d669b8e4b04d6393c6b2854b0a7a36dc0d281bd030628aa1ddc03b1bfa083435a83bb1cc2388410e82d523b50eee289851107750ee65c4826b1c9502ce7278d65053e0edc01d8dfd0166089460384391c9502ce28785150772056c0594463823253ea059c3b91c9e359401d8dfd041a)))) (q (q (ReplayFast.packedGroup 6 0xabc112827d0056015c06080610252051c6e08dcb1b9e349c21c861b021e00bc18487cd10be1d7c3b5865f047e0e8403e41478a7a152c0d281bd1a8235ec6f5810f023a25e2094c53d0a9606942a48acb14560b446a283cf07122b3c1b98dbb030634ea060c2b902523a340de87f70ff62b2c3af877705a208fc060836f079e051a094cd9b02523aa215ccd810252372a0a3cacf15960dcc1698d9281c7094c1368e3681833a846e28d251b3d002e004803b0d06084405a80c1050a051c1b682c70016168c3218655118a0d94004803b06460c541e780e3077238246d88df91c1a06f41ba8ace81c71e9c3d691c70ff209d40718ea11d1a3712071c2d101c509d67168e8d1b6509ce0de83f2844710fc5e0414787f60302094c10b271d03c66e784b11b8d0306004803b0d0608442a4854b1b5a01441e2836b018203161d883bf070d030600580c5118a0a6c0608d8705a637e2060cdf90a92152c1aa8e0107120dcc5c54051801200ec341821106ca0db418a83b10016031414d829f1c11002e289851127b9002605a800b001209cc06081288017002c0288008818b23145c4405186a20a2c139805081831adc1624083806e00d46d8403d84da3812005c00b1b76002401e828b04e602d435b85ea807b09cc04f828b007a014605a86b7062100f628785490a7a0d7c7348e83007a39cc02885190e4e0edc73b403d806a143c32091ab095a120401e80c30eea217c3b580c11a7609ac0c180828183120428794c51cee09b4264403d821e125c69d400980160a2c04f83230a1e0304111803d07d20d441af8e7f1b7638947348e83059e19dc12880350c92094c3e080f110ce1d7c3bf8d3b1b26038c4398e710012378c220811903b207e40c081470a3239cca628463171100f6060800b0516027c01e8e7f1cda38941678251234e1f24734843904a60c0201ec22301820a2c04f82730646143c1ac8129044a09d415c8dbd1d3238a474e8035037a09443e087c50ebe1ddc10e80c51a7a12b401e86411d1d0ae6060822304ea0ae46e98e3f037a0b241298aca85730304111827508720d64145809f04e6143c16782510f8a469c3bb87c901660ae46d98e431c6e00d40de805108ee031215cc28b0182088c13a8439059e027c12891a70f9202cc3e0875f02520894139832304a608741dd8873020e015c3f98dcb1a5a0dfa13ac3590516027c139850f1c5a3ac475a8e8704a617c40788ea91a820144a628ea4849f3a7428c8e8e84470304005828b04e602d419182750446093a13ac28b013e39fc7128e0104a209346bf42238516027c19182231c3238146fc82cf04a219243e0875f01c60ef47064223851600dc11187a7077217a410d42238516027c8d382511c7e0b2413a40c180160a2c04f83230182088c6e08dbb1ba636f41a882510be636c2111c00b01820ae4145809f0646088c2f7861d06aa3b5474e85f51c391876145809f1d623a1c70485f584a217ce90183b88bdf0d641a88eb48447002c06082b9041e09cc28985110a1e088c2f783511d52194c31a8051141a185c75286410d2e466a2f7c6d106da0a2c2f6c3fb0155088e01a82b90516027c19185f106a2088c74c8e1904da0ee43d387b1234e210491085ed04f5088e30e82510f821eac42f82230bde38122f8c61d1d623a1c12896850bdd0ae6145809f04e60c8c73f8e6d04a21f043d5885f1cd20ee4700835f1d060ae473b835d8c8a18741ae42b986be3a0c10786530c6a01445068e730572466a2f7c64506b9030600585ef087236f473484391d3206f401a843907d20a2c04f8273016a0c8c28782cf04a21f143bb80c1018a043c25685f106b2190469e8e9d1d1e011401e45f1857e2b722f7c28b013e17bc32985f11ba6372c1678251234e1f240598dbc8be30fa413983230b5616a43f983e5062a0b3c1668d911b5117be2d583e904e60c8c2d485ef07ca0c543f982cf059a092c0348da88bdf002c6dd83150489002e13985ab0b520c2c00583e907c917ae16280aa8bd3093471445a38a2614449e9447788ee38d2231c2270d42083413985470a92196c23182b91419118e04f828b04a2469c3e482cf1d5210fc059430f8b5254a2104c2571c21002e145809f001608241878e051b7a3a1c714835f05923a744a591d104e90c3e005828b013e0c8c01b830f025636f2104c00b0516027c19182091b7a381401a812b061f3724a9e827a8413002c6de821500160a2c04f8035025608243ed87c304a2168c74c4209825600d4145809f04120c8c18988590bea17c413d87c10eba0dbc02b824280170a2c04f82090646002c23187a707720c3c01a812b0b46252c18988590bea17c41b7837304f61f043ae8057267605222d1c2090fba1f6c3e1961104f609d42f982c90ec6015c2578e2d1bf238ec270c2b9015512be32a8246861f0c8c145809f0016118c3d383b90a2614446e08db1041a0d7c18787db0f86584413d82751b9e19bc164863b1b66127e32a8616861f3754360832323ba0c3c6d9836f1b85118e8d3878f04f609d4a0b85f105920c3c189836f025636040e48db28017002c145809f0646374c758812b08c638641dc87a7234e1e3c13d85f10625118e145809f0a261444106835f1daa252c3ef87db10821f0cb08827b04ea3b3433785e90bda0b2431d86171c7e194c762835d84da) (ReplayFast.packedGroup 6 0x16629e854b034a03042878dcf1a9a3ae476884611d29015e05a85990d76169c06084d1007a015c7568ea509622f4a02bc0570d76030401e807d1ada0a1402280b50b321aec2d380c109a200f40058ad3037a374c6e78dc71b5e1894023803910d221b4402877708be120409c89b90186046404e8d8080af02d42cc86bb0b4e0304268803d0016015c02c8d271a8e35340de84b115a5016635d80c1007a016403ec5a101e1016614f80b50b321aec2d380c109a200f40058ad3037a374c6e780591b8e01ce312804680b300bc087886510da471c3bb821d018636cc04e86532396360202bcead1a8237047588ea50546043c01786250962011c434886d100a1dac3bb88630186031c003813f00f900f6004803b00ae01cc02c803c81030acc055403d807a09341298e0480e700f412682531c0a00f412b8253001602d42d3859900e636f474c8e951d2206f416a80c109a204ac7474073807a095c12a8253001200ec69e8e87055635b47484057807a094c1518e95050a00f412a824d04a63814a568d3c807b00f4004803b1b66015c10a8073050a0a7c151919b1c5a052471d8e35078a19f431d8e250faa38a2039c057007a143c03991ab018238dc24b826f1a6501ce01e80731c76015c10a8db3006a002c71f80b50646169c2cc8e3509a21894258804710d221b4402877f0eee47540a48e43037a0d648f780c715c638946c5810f044a0514699830d1bb501ce02b80090076016615780aa80af00f46fc825f1c51011e338920c807b002c004803b0646143c02b8035008e00f454d865300a2309c02c825f04c234f4a628e950ffe01cc3d78da91d7a1ddc04e810b0962030a039c50f298a0c8c31387ff0ce21ec43b3868f09623a3a02cc65300a2309c54d850f1c32361c039886d1c2a19c40408e0f298a0162040c0810c4a1a3a028c2110a26144402840738216027401a82110a2614443bb880900e6383c04091d50186387461386370cfa185a040c4b10d763852039c7770216027410885130a22143c31986170cfa309c06184ad2c3100f60238073007a3842039c25f04c63a4202ccd2f04d63812023c08113760164004803b0102026c07180731a8235346aa82ab0546466c0238d4680e7016407180090076020404d80570a9614f41358e870556466c74e81a51d2a3a3c151807281c70d7c6a0826b1d0d0166004803b0102015c005805901c504ae2588af081c706f410895cf01c635448e58af705b6348a071c5110a2a01146e84059813609ac13780e3037a0a7c01a83591cd23a44105812b153603046cb8e8f013a01648f7844f2415038e2cc80b50b4e143c74880c109a23a3c74a824f096233f2060c50f08e9026e10885130a2219f431d86168103194c040826b04de3a42040c653010235241368d3c8103002401d85f9008a08b42888515042201946f6405780ae194c6e5826d1b79015e4dd8d2704d636f2028c67d25ad002e028800b1b7901460058009007601446d683fb1d0e01440de843d00ae002401d82111b5a02d41fd82c70102002c04182850182026c0a3832307e6038c3fb4147849a082204dc323013637e410d87ad0ff210f41f940c18caa168c1b6409ba9da09d2028c09b07d206f4060814700ae002401d80b505720b1c02842b9842202041b685a30caa09d66fc82631c6d051e14f80570106002c1918d9723de1dd4071c7ab29d63812060c00b00ae020c14f800900760844071824d0646086c3d487cb0182365a071c29f016a361c8f787750ebe038c708825705fd038e1f4808111e5030608582d30605026e04d800b07f63a1a04dc0570016233c7024057801200ec1088683028e002c1918dbd1d22015c745809b1d0e0aac1e2835f1b5a03047348e9d1b2e38a4095837704ae0bfc3eb96088137002c02b8e8b1b7a002401d850f07d20a7c0de842f013636b46038d970886042c4c683848137084434181471d22144c28882270c2e1954714825705a22b2a02bc00900760844341814700163a446de85130a2214541df8e87053e06f402b8227044a185c32a8e2904ae2b2c1698d97015a00ac0308d3d021e262c08e8de680af0efc34182110a2614446d68add1b2e0f3c16983691c5218fc24f400b801200ec34182110a92152c0058057050a0a7c6d6814701c60a0c1df83cf0032026c6e08d9b1d5239b4257803504da082c0958e2d07120b4c02e82ff06e624443dc40e3801616ac2d480e306be0d641f041478a26144432686350c2d038e2a4854b001200ec0058057050a0a7c15180e304660e2c129853d087e1c940a38eb51d42111438a83751951051e6d683c50d6e051a103c7192bad051e2a4853d0e4a152c119838b040e3adc6d28dcf1da239ec1ba82e7013a017401a8715025624cc3dc412987ee00fa071cdad042a15242a5853d01c60f1406083870292389471887250e2a0dc46c582d71879038e1b48e2d062a0ec202bc00b001200ec02b80c5855602aa060c5490a96031202bc00b001200ec34182110a26144402b86550c2e18fc9518dc280af002c004803b0d060844289851100ae185c113863501c62e2202bc00b001200ec10883230a22145432680e300ae38b46d98275087206f401a87fb0ff21ddc3e791ef1b1602b46d6822500560184184810f1a65015e3268643001602ac07180090076084419185110a2a)) (q (ReplayFast.packedGroup 6 0x412a06ec00f00320372467c11f0899223688a82db1fa121de78b911510db087486c486b9dc23eac10e8f7490cf048c22648638156217e84f943505120a8485247fb8ff602aa42cc859053e0a847ce48599f2a0a8c89f47d78fae02aa42bc167127620a422281032659214e2de8c16907720ec85c8287220920ee14482992139202e00a802702b650f2404c93b248e50e2400c8011f5a0a2c88b4801853e0a247c547ff8ffe394414f8d668fff0a2c1448d708ff71fec3ff828b1ab11ffe3fd9113053e3e1a3fdc2a105460a347c04127a84a049ca7747738042004c06e45f58bea0a1c3b947f785a643623f9c34320a51fc6a5580aa824f0114093419b8336576c73a47df828616fc72492ce8fb742a414e91288fb301240258c14811708a4574808a845708ac3ec87da8fbb1af428393f48fb708ac83647d9850e41423ebc8d520a20a6c7ad47d58faa405c886833721f91f563ea90210652440a3eac343065640523e2c32b0f873e2c151911e8f830a2c1468f468f73150c93e47ad8e064b2c1c547819c9a1e023c1cf710516429a3c0d09d051a42fa3b9c5f5051a4022153c2a70ee635823bfc29d298e53d44e54775853a3e441938f9c8ee70a7473e83271d2d0a9e6c182a70546385a153c327054e39f23b8c5810da24a7a327c64f0cd9193609e864c8edf1dbc7b282611dbd1dbe12f826b1db51db6010801301a91dae93180968ec70044a4c475d814e487a3adc32b1c011d0e0cb872180860562377c17324b91ba615190be8d870a2c7fe469786960a1c80b46918c6a474a330c1410c9b0ea480046418c82434414391188c830a34a2c421b8c82086c8134641864e0ca4802461d808a08a230dc45b23e517d680e829d1ff917ce1d6813d0ada2e3a2f8cfaf053a3da22f7c5f926b917ae1fc80aa85270a4c1fc94ae852702ac20d8733050a17ac84585ef041a18ec149867d2ad6009414142938bde106c2f5908b050a419c2f88f550526420492494d107ee52222f8c41b25da50922f7c41b209a17bc14390668bdf106c82685eb2116378414d8f548bd7106c1158285053a0a8c150904d1eaa420405383f7050617ec9ea45e994e630fc5a88c5f112e2bda2d1cb3b173210545f7400b8d86002c5c5408b83e2022c0cf45a18b5a1d0c273454b84d6098485e4545921e45aa299c16b29a51446399956a8993579c53444c1883247d2257c1a5033e05bc0ff449f8e660f9a24bc87d071111de1418931037616ca23ac1ad2449118e054921e88c31524896445f8afa1bfc98a444388324bb221ccea3261a4822217c1e91c550fce1f6814325b60f868be93908777109c4af43b98c4a00e422f43b7815a03fa1d8c62104d2459a1bfc211079e37721bbc28d021a0dd616680a106e746d4181435f8dce49fa186c395147d0bfe9d7800f28c90b9e3c885332cc50b5e007936c857f04f41d4969c81e3543c07842b9828604f454a42ab80224d7a13ac659071909ce22a80fd125a306c35884e6849f05045874225875a050436990388273151409c92ca844714c40e8421b867e42b2105d29b04131ac468241bd8026024a0a4c1fb0895051e0b38567120505162dd85de80bb017432382d3234504e63188728825718fc94540f18f6e18fcae640e3809e577204dd3b91969020e15f8059a86602aa02bc2c1213e02aa01ec581253d00d60ec811d03fd002e5cd8413165d002604d800b0b5215243a28323007a00d4041805700b2086c3d487cb0f4e1e3c004803b01e210b421e84371b823ac47508deb0256038c6cd412b83b20f3c21596151cd903c6191803d006a020c02b805904361ea43e5800b001200ec0788dd311d60c2459a8dc5020e043c6c08d2712a636ba078c323007a00d4041805700b2086c3d487cb0f5a1fe4005800900762cd41398eb11b3623ac1848ea1020e043c6a089531bd5026e02b85ec80fb199c01f405980ae002c004803b00fa02ac02c82b30d79016602b8035001638646d88083007a38240de809b1b0e10f402c8ad11bf250546c840e38216030e16d83028137042c061407d806a015c03e809b007a02ac1fe82231c09030621f8ad0813702d4479407d806a002c6d88057007a002401d80510ca637e40408e09037a016670c82d51595015e01a8c270d76002401d8035184e19f4005829b1c3236c4142803d0422144c28885470a92015c707807d0c2e016432d89291b0e042c16d8501136501f614d8035001200ec005803d050a309c02b8e0f1b62143c31b8e1d0a321a645e780bf15ad0166708850f0a9214f44608e1d0e4252d202bc67d0422144c28885470a9218e430b865b0a1e214c26091ce806b002c01e805700b201f4004803b006a2e2415786bc806b151c2a48285053e02748cd8dc11d5218ec04d8ea5006a08b432d8045125235046cd810f20d101f602c80570016002401d85470a9201f414280c1013901f601e8b89044e1c4402c80570a26143c374807d1b96375438b8dbc80fb1c4428785130dd2168403e40c385b647bc3b98302813b0a7c1518eac80fb3aa474387171d69016602b800b001200ec1af8059013a030c03e8ec081870aac2a38549018318ec04d822d10a6196a04ec53d00ae0d7c2a48727007a2faa03eced10e2e3a5202cc2a3001200ec155803d1711015e01e800900761aec02b82ab06be35b402c82a31711) (q (ReplayFast.packedGroup 6 0x344a685ccbf080631a2682c47925fd33464ef82f313812bee92c8095155a0254668809515f622cc0f68cdf98d20bdc5134cd1970a026465f4afb812a2ab457d809519a210049f68b8499a310b40fe843f19a12bee2ec842d0e6606dc9b88b5f11662d742a482030a2e140457d4cd1886e41e265cc5bf254a49344a74c97850600441164c9580c20eda649c20311652d7e213917496bb4dc4213855526c12d4e21381b707cd2cc6020960b01ad025653a8094951312e426285b294ff0b0415c82c494eb1ccc9ce86ff0d725392535c01b02da4f02524c43f20ed257e0ff93b090c70b0443148e598f20c4204ac095119b1ccc405d39d0af21ae4981442996622d74b238b5e812b025421492590a2e0574b378401085a072c0fe93ed0dfe498c54e880b0286384c7f6895f1491202e53f8a6b2d7a29d2214c0952cde202c214842d03fa290428b815d027e10fc7f6480b812a59941b5c51702ba10b40fe836b147628e40a1838f1fd90dae09f8fed074a0e645a9409586d602522c2c0f30b0a136a1b5c80b06d5230e4668a8890171b440e585172b361aac357827324ea202c1f4937b11850dae0e585171e8a09cc1b5940c84e7115c13948cd872e29521b5c213002a009c106815b06d50256acd86b101fa1bfc216937103fa1abc35580950e4623dc93a40958dfe498cacd86b101fa1abc355925926e219a46e1809524ea248204ac01d002a083447280951199123e247887c85cf06b496d82e71121315e4f68e1313f5310e945939c987b1ccc9114b9f872e0e3c5cf4c258b56076a57dc5c909c92b761f68c9895af343c5538add15ae2bec62f925907662e0465b81ad0df24b645f04bab8a12288256bcd0f15ba082c56b8afb116607b45a6ca21164b0bdc62f4aa99552342a2c5c5cf0ada4d6423c8785103e162c4554b05874a557a42ac6732322215257dc7511a212b761058ce295af2aa468645359552337a105c20b1649129e25386888417082c56b8ecb1701082e5a68ad7175633f4582820b15ba28849258cb702d606b467e85c11a2214d462f8d051692309256ecb05196e06b40f8844d08960fa41fc840101564c94919954084172b5c5a68b0515ba534457d86a1052607c41054b05ac4e2c125a6cad71d9634340fa84f10a122e042268a2115ae3b2c0808bab19fa02ec1f483f9169a036c0748f2a984b13bc6784b4d969a4ee462b4bfb83e23a6a56bcb25154e2b5c5fd8c13883207bc2254bfb98262b5c2818bab144233f4678807709e22fea609c50915ad2fee682877b17012fd6007966c97db13c49dc8d0495af2c9456b8aa697cb0ea40b14ad7975633f42e48d0d15ae1064230929d144202ecafd884910a21e243be8be5196e5aa4a058c9497cb2b7495f926501c255d46784ad79a1a2b5c2b38b8102ce2bec4814ad795ae34325efc6fb25b12f3eb5393f110fd2f2e3999334978703ac23c93ba975713f425683851a192ea62ed88ed1c66597a5c5cb8b0036091a105c20b14412e6e0fd844c870b0e145924b49a7c259721c2c38516922e6a5cec69323c52e2e2c0925117152e6e55495792cca2e025c7d649070d2d261c28aa915ea2d225c5c2471376003c9ca4b8987da32525a4d5792cde566c20086a10d622c9c0d68ca51886335c992853181e614c2593cc5f05e62f8248dc6fb07224b62221c4e701f90e1667e83851236110c582d25915b9246eb1384439d96110c56e94d10d421ac45c08afb052607c4510891b1a092bee65b840f18bd110e9258d111d9616ec65b8b8122d6040c42285df09f233c21c2cb25070a110c57acaf50e7255e2571c13d074a40c21c2c443070a2b8a57ad2591a210e1692d81eb144210b49ff83f9070a0bc462f4ae98bf2501c3914ae388862a9c56bc41728162b5a56ecd110e9e343a56bd259082e34442dd8b81192a317c20a93fb2b71110e2218cfc81a3032c06844438bba110c56b81fd2af259945544ad987f2578256bc443196e2c945539383192a0fdca0985dd0a0207ea566d5e12c9929863c496a8946f4a3c931444394c2110c4599578888729842218a61159a057494b8a36959b32dc20c8443164a2a9c0ae8c95027a3fc42088c5e94d302e40df4a6194c22a9c5348aa99a1e1d546714a69aaf259bc2008b81028e2c92530ca6114d2595c6884a699a225b145538ce3170232dc592906b192928de5548cb9164e28dc64b4a618e722e04aa39579284232dc5928aa727861e7c3c496a92d8e3252459c8b31905118639984608fcb04f43f24461836e176c213937108c245d252bc5790db922962b5942a8ae322942b84a538162258a452d1ad1149293e00882ab2a09291e1e683cb147f02c42d94571a8f63094a74857089c715ec0f4816f034102be03585470b66138c0574a2b898627324e5c24d21c50ae602595dc849f0ae41278a2e931b1c8c01f42df97820b7c5f7498193020e941c78a4893032e941c98a4a92bf0e5c1d1895e92f74a4c807496d8ea632724afc3af14e90cce81890bb066644924a5c94b17c9254e5e18bbe92971d543a88be8927f24fc14c829b1f5924fe867829f1ee124ce4948911053a308a494c32706565272361c6c31e7524467b182a32165241e4839496921f5244a4748f3a1aa23cca4b49078f020ca42fa48fd92c20c9c195878291e70cac3c048e99f6e0cdc7c848d58246) (ReplayFast.packedGroup 6 0x588a51dd66514512866380928f230e4d4a509c509109b10c442649f385e62f9a4b4c739085a21e6abc8d0c909b59942034809909a55ea0a6c8ed1c6645ea09ac14d02691146283845089c73154658823517a5114662e8c550dae31421f9d32b23090e5e1cc83af17590b9e1f68c9c82c716fc659400d82c6003466f41f389da33d20d9c69d0155058e284845082a302ec9e2409981ee07cc0b781b509e603f4958802b02a2138a04ac42d15c100360b1800d012a0e5c04c84fd0a1206cc206880907da0b9c368803d07da06b496d8791103e040c7098c5719624e2c1f98cb509da32b2404c1b30a2e20241f78c769013142437d916d02d627b42818c890aba51e42788c8e836706cc5ac43efac920fba0d9c3ed0286142427e8b79135e02ec1f0850316e9026604a8163001a0e5c04c8753036511be30b827f14fd06ce2068add08de06cc64c446f90f232621f7c58124a205cc3818b8b07110e5e00680950b02058c22884fd0a12494440483970e0605cc18a803d25de11bc1c443978a120fbc1f48969081a13f428185bf0df645b40b5879d0f3e19943f58397136b0bf417b8b98872f283c50b8c11072d0fbe27e85030a1225a420685bf0df645b40b5923707de1e743cf8137015619943f583fb072e13dc4c3c2fd17a50e5e50789c3142e0e5ca708c1692d327ec4b3c2f7187d0fbe0d6916d07de1e746158a16901313f428185090b7e26bc5bc8b750176157422d84fd16f214244d7850316ea2cec03c925309e22dfa04ac095080d0e1e1df83c5070d11be12389bb001e006490880d706c20d8c214c6bb11f50df694789be86d71c0437e872a825b4ed4ac2846e81331d4c5c1400d82c602544b38753012a058c4b3800d0e0602642bc84fd0a061ca4392865d0da204b42068809153e2a84042837c825b29045ba8b3b2c8e2de204ccb83081a2aacad283af17cd003604a816312ce145c09684fd0a0600340d6840d01322a3452c86fb072e4b642f44099813256941d78bb0801b0dac520800d16f10dae2148a3a825b04b4191836a92cf2e1c55781a7827e069a1b5c36b025a21e67098cba825b04b465d405f89fa140c284898700be286241ec0bb07c1205e5cf8bad074631ca3c7c4b121d91a8e05f8a1282c7058c35184508e83132453384e28d4705bc0f492ad0b3e076c28185090b0210bc9c9864b80c235da314c7530b0f288c17b8c64892f27f420189e288e728a422ec2f718d5114604a844f880e10c63a9840b97ce0bcc632440797de0bcc635437b9a061d4c67f4237997a2fa411a8c66801b00341f6837a82c7058c203823687c30f840df44078a0613f42848aa10b7e261454f8a590176157422d807924a60df62788aa282c708dc1be850324be04fc28484fd28061b4449d88330ed21e640b1840b07da101c0df80bb141d102e5d196471911058e6458bd3142e0e940b14407ac8e11cc4e1437d846e13f404a850306fa101c20583ed06f631da205c4fd0a12140c205440786460dec6588cad2c8e2ec21bdc5d10ac21434972816903120e6437d840719721e143c38789106a113c31487e911121994add837b08620de2205c13f081632c422880bb037e1e543c4882d27222e9c1d7816288a327ccb2389b4881700345e982fd142d0df65c78cc080bf27f457d8a10801b158409f85d10b7e1434972816903120e6437d840715f632e43c287870ed22034227862908ba1fa4444879306f256ec1bd81c30b0e1b0402f864b036206bc3a0800d107a1a8c2284237812a0df411b84970e5a145c0ae813f0ee21d4c2118c9918ca0e942059030892f145c0ae8aaf198232742118496846f0df404a878f0ea62aac64c823718c91e3e2df8aaf0ac206243c48849250a345a1bed25f012a1dc404a832306fa1e3c2df8a29155e05a41cc8bef1cb6345a1bec09506460df43c7c753025b31940968aaa86fb2abc972816903120e6436887850fd231ac5f78403046a0df428086f5242a2e3a096c96912ce04b23b8ccc10ea632ea396c75315551b561cc839714b519d625c80da815f4afc057855681f303e4b304237874a0fb409f840b0df606240b487850f0e1fa444487932b76161ca27412d88161bec0c4839925ca05a43c287870f1232e43f488890cca18a4add8379046e04b224bc43715c506ce3b882e6811b05bc2ed858103ca3b1c04681b3284510d603783888863192c09641a7a7da10c40d685bf03861e543c48561111610d496a408782e2021c0d3448d902644aa189c65d091901be2ab865900dd04b636085610ba216fc28688170daa1cb443c87410f1e19d4189812d0b2902360b785810e062ea491d9629011a145409984969967490c9c84b8f9a062abc57d8cf6831315840c44afb82d20e6496f49f9871248444f5c90d1375136e3818173171d02564f583ed19662bec26d8caf012a13c427e92591a1e384c4fc4d0f935a0bdc5a749eb9966343c04a89eb05ee30d2659c50909b7136c6918095085a30f617b960c89b7343c04a842d196630f45c28c9b2c1a06b41f692db09ea1e4408184da9a571284af84d0f95f648e46874d2589ea341a691c095144d136e26d8d0687df06b48b6923307dd343e659809519bd32ce2848d0e995f07a497e49f9996627e49dc8cae9a1f343c04a8d23197e2e140d6816b080a389a691c09515f658ac66f4d0f812a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55437386df23664b0c00a926f241e56c204dc5090a0613c427e835303d249640068443080a54d44ae809b11760fb43d08c89191e322c4128ec28137003404d86f909ee45b40b58cf92cfe33aa04dcb63013632c2221c9af13f6285c50e8a0f2a6a257437c816b08f215a429c8ec286a713c427e800d0e2210b41a992e687c71d4400643538a1e17542e183e3036e1ccc2d9842701620d4ca368b52884b4cac86943e3836e1ccc95f84e508490d4e2e1850f0baa16cc05883e706a60f8a1d2cc5b169e03b45be439988c24b9a1a9c35306aa482215fc6e708d100360138c69001a0bdc2848027144d0036013842d001a05e692c803e812b1ab413f84a6801b00340138a64801b0034013842d02f1003604a800d004e0e6415f83a50886009c0d685bb085a58346958d248887009c2dd8cbf1a0213ec8b693e119e90e960138b84857f15d42ed816f036e0794b1581b5057e1c3caf794bf12e24aea006c027001a10b45544179987a289a04ac179004e02520bcd25902f2009c1cc8d0b07490ebe2fb80aa82f30ebc206842d004e342c0bc440d916604745ae417984061ccc21381b7112a1d94641874d0d6205e482e83b70592419a1d7c027085a58321d2cb85028e2ab21ccc0271a250e1622a845708850afe0b781e50345039e37f86d50db60e62013c00d01ce009c2ea857909fa0e1428483a50a1e170c28184f10c7a0afc381817325de123c1c48571035e0e2c007801901ae0f3c1de8082857f13c428183970a1213f41d7840d035a114415f89ed13861bec1c792d913c111460d6845107da322c63b8c8f0a663222228c1ad130e151404d440d8a1226bc202c2f716a10ebe1d7857908090ebe20684f1072e14242bc8101085a0ebc215849708a1117e34584b288a327f44f789e3143e0e3c0798fd6881b14242bc89af080b11741d7c73327ad0e962848b4c870b10b49738385085a4b9c1d28c6105e62f8a1d2c579085a4ba42ce880a873349bcacd4385970210342818aa717c233c40b39439075e4bca173d1870352185a15fc5c32bfa27ea11bd1e714cd08262e195fc804f039c006842d041207fc0138703070a0e641d2850f0ae6496411b8405057e48ec1ef81530ea625b49318bef01260e8c6f491b0857f06b42dd875312da2abc17382bf17dd101600680e70412009c1cc9259091108de1cc9259046d0e961cc842d15e90e661c28703085a07fc686850f0ae62e0c92c8c991a2e0e94555923b07be2f9c1d18de92c6e59e21c2d631169908de3a98a28804f0824073800d004e08dc2c385bb07320fb45c48925124631dc8b68103108a177c644896d0dfe566c1c2845e8733161c11b842d03fe0e643a984728733566cb3786b10802040440a895d11763efc3ce83bd0f263eec23d83291f7908de11b8b830ae61d4c5c38ed911ee4c2a1c2c6d5286d08de5c483851701009e073842d041207fc006802708622d32013c027080a1ce411b89690ae61b943a99547035a10340e7879f0fd61e2439c83e9085a288c5558cbb07321bec954837919e60c2c2938cff180604dcab2927e880b1144aa38b4d245e2abc6608d170ace101448140278c5211441c284d50b76009c6608a29246e13dc09b95871a05009e37285730a1e1ef437f96b50daa248400e802702fe249c358939d1b9a1674200927f026e222c91b88b489ab48bc68b4385944234341c284f7196d11465c08b870dca15cc3de86ff2d6a1b5447b89208863160437281550a3a19fc0cf93a515c1082607384d5041210c438181ad08a2205c9318c6b19ee158c2c284f51a11205e2288c6705e62fa2104c4d5041221343a981ad102e2f9c65d8bdf18c921360738451080d1b562b986e12b311356073845117061d4c0738b86874b103456e8c992b722c1449b856b09f233ca11bc489170508261049631041208dc1cbc6e5074908de10480e708a208dc1cb87530ee22abc202916d0daa159c0819683108a04dcac3957b1a050e5e2288488846f039c21681fd04121ef422885730a1e2e0c0d6952108561dc4a83839720ba08dc37d8c6525b22f9a1cbc3971185114692c875909aa566c35886a10b7606b442682f30a021142426cb9917b634ac2808bd2902b30dc1798ba289ab13543c5cbad05e630ea26ad59b0d621a848b687a1104a14043c582f317ae2f4426a850717911e2e3508c5918a613542838c4e8eb32d441798b3a8b07054c235448b880256e2244c753170d0e969658a7e8413039c006842d1a1a16ecabc83852b362e0462f8209035a34aa073c00d142621345a685c3255a2d34073883709fa140c27883a50e0605ec95f918d00d6293c07f43a58912259c24583a50df6174417b8c5d0b063142245c2f7186d12262e8898513f627b450e8a0f0df6160a1d2c2f714e506c6af3916e835f13c4281871d0cce11fc8c640e7acca039c0f491e514420bdc63040e7acca2abc5718a3b2cca13f428184f11a06039c67b85c1193a0fb409e80b681cf1b9490481571d4502de03b89c70ad601dc646895b12b233ec1d28479030a4bec3c287870f1616440d881af103e1e4c40a9357037e122424580e7016e187c3ac4afb9a0633dc68485c1017601dc2b5925295c7599468840af836e176c0574a7f8dca29fa570d4bd0e4d02be38180ae94ff14740aa867f242252f43914a678a1e24bc2e38a5ba30e) (ReplayFast.packedGroup 6 0x47fc1024685a1da3f2c10282db0f521f2c180843f21c510de29288171e463bb410282db0f521f2c180843f1e390bfe3388e668067218447d84c50972130c21b868501560bfc45a88112192431c0198fc890230a74490915d00664562342c8fb098a12e426184ad050a23548af90cd22b61214473443790c223ec26284b9086e02ac45a82ff0d0a3f240868fc905b614044c746858156248447d80ab053a248c16d810d131d0bfe0558d5300ae23ec05381171022382434282ff212920460558d5300ae23ec053829d1d5a1a1487882ff9022134c17f4685a9b654e40db8684886f218447d84c50972130c2568057050a23548b090cd22b6228c3d487cb086e43cc54d88ab1fc110de7588eb3086e258c8aa48d5850a015c46a88eb9c16382486590c70ce2189434787670fa623ac4b190c491ab0a1402b803113921ec43d487670f9623ac6948ead1d5e258c8a94033890a00ca430c6bd10c223ea45ad161053a433244ac525112a245a430c861116a23524a6c211230d23564a680ab053a2352408c0ab00ae256c8b088110cde0a0a4adc29d219a25663388810916b149444ac285129e22d40618fe1219a0b4c44a803123922722061c21d0f6a471c3d487c91146030c7e4494fa2c2432c10e803123fe272245ac285116a431c86686250ce208743da88390d1922d61428057006227243d387a9238e1f2c10e843722aa22d48434437886e0b4418048f791ee4252430c861129e235646a80da929f2184055829d129b036c491c1232109248614e8fde922f045c06d48f7853a43c2430c28511822184461d09521e243cc7e588a32392030a44ac10d0605218643090cd1f920b6c5654861850a194c123852510c22254007948100ad230614280571536425487890f311461ea43e588eb21d6416c45ac117014e07649004895820e048c44a8fbe90c300c48ac913b1fb6189c21f88609157043444ac2050f521f2c316803101864d0c445c43f228121860869342901b0184406481780ca205a11ec2c9047921368d3825080ff12548d640338066187c03f88611aad205e02081211a591eee42087ba90230874ab3852a81870434061403980720a8c25883b9233a031a406c11b0125202e31c937c8f7b2bc458d80f315791e966538c45046a2ef23b2c9d900f626ca3aec75d1b1203a40798a028ebb26a45b480ed16951d363a6899901e6263a3a6c0e901d62bca387cb7508b62e0237bc0b91eb91ba600685c119a91b7e3b695508d5315ec0b792f88d4700344d480bb16cd1a2e25182828ca30a6c825464985361ba230ec61d0452013c0cf43f3a94e0fcc11445cf976601ba2c6c5fd2d11161ea048aac89ab4ee466b44978266522a065c0cb22f605b40b880d088c348d49a74237894e08da15fc50f057d1176503883d1999110e9dc8cda880b57047a94403880626dc03d89fe880701dc03a8bb487db04fc10543e38a460b9a1cdc3a907262eb21bcc13f10790d361fc93fe85ef1b4c68c41cf853642e2013c6f902d2009a0d3d08705c24192013c40306f1003624b800d004e10b44f9960c831319dc02d864905c208f4ab386a682c702e4351409b81b6171ca4a40998b7e170467e405f827e058a006c00d0ea2142400682f700be026432881ad069a27b44f0923913f61be41cd92d9138502661a6805f05ee026465786a8813328a45c38973193a02642c9405f801a026c2af850d00be174c0d681a7155e496427895352a8e2a3455181cf0df21e9440684790a062a7a02fc2f70136143400683ed00be13c41f1814b14822d8c5bf81890b9e1e1422184790a0e2dd21f1c3e3135d017e17b805f01350fb62c692592cf62e1a0a5c1ed116502660a5809885ef0fb417b843d09e2317427e93b918a90fb622e840507c722cc27e85e108c1026e04d8bab01362c921a6c09b069a13542848a2101360d3426a83ed09fa2fb467e434d87c6161c1a6868b0b0e1aa628489ae8d1732bc328c509145118a60ae94ce8b1b49645144587801a1d4427e834d07da00342c394c30176340c6578b788b0f026c5c0809b195e34421a6c00d074e0fb404d802715ae157c2df81430da61f9c1a6830b042a0c8c0ae86ed182916169bf89cc8b074dbc4a6453b8ade170ca3380d70556245a299c1ad285114ae32486a88a531ccc5a9451d85621d721d8c03107610ee625883b889f71cd46c641398aaa04e2159c2b3118113de2df894e89ab491400644b384162c3a253c5750b05125e3aa800c804f1c4401344898d5e1aac35880fd0c2d11ce381865088d3108c40844678c0a5892228c0ad15c9110e2b688aa86a70adc72f42c78c6e41ea04dc09b23c90826774810d15bd02de2e1856f058e0b040539536813700343a8843d013602dc0f48b87041228a427e84f11a064ee468442bf815254da05bc00d0ea210b497383530136170c2b7800d03da28a405b86f7198205a427e850309e2340c67b8afb1a1201dc9ac84590b9e14ec3c385290b1a1e4cb2d40b7813607b4514897506a602dc18b86e7057e3a8c22c846709e22bea1a9c00d01360d4a18bc1b70b8615bc2ea850f062a05ec211838304ea1cd418b43538ea22aba05bc42d25ce07b427e809b0a2e00343888a5f0ea2140c1f68aaf1452340c2788cf7027a170405b427585ce1c3413a409b8b8615bc27e84f10a0603f404d83530a56)) (q (ReplayFast.packedGroup 6 0x26d44cf499395de2b4417a8992939b2c4c59587551651272e35c802e8dc71b8c126825721911b8e84a826321dd08a61488229045a1b8c39149c9a106416c9c78fbe892b125475549c78afa49424cbc63f251d261e10692752a3525b64b2896a92b70ab48c9417582ea078a02ec62700b90dfe35880fd0d5e1aac955837f0a212186430960c92b3006414148d591aa281a1c0c6b101fa1abc35585d909124aac94585130701239e7d382571ee922ae3fb8fd105923f2a3fbc2cd0fed223677682cd1e2d21c64738fbe90c32184179888c90c3281c3fdc2f500651a260228dbe82ef05dc1c4437b804a24b406b40cd86f63352019c88d178100be01784fd0a021af4019820d09d603f43fd91830cce267c06384f9089a111406682c5185a25c40228d6d2bbe025c0239635032e067400286890e3a1de42ab4689879e0da2066c6bd0066083401784eb01fa1fec8c184fd0c6a199c0638445089a140427c804b05720a4400280cd055a283420c81fb0b021a2438e950f14d600ac0b8963724211a2601986bd005e13f427587fb041a18d407e86672306031c222844d05220ab420c850103f612e4971928f230e1a22029c04b00a613423fdc0330d7a18d4017850109f213ac27e87fb088a19b43298d63084204040608af68ff700bc27e85010ff630f4589478f970a1d3c5c3402f805e1af2312cfab05aa3dd22d3c7290e4615cc31f83630de10bf632d93d884ff02b4a9c404780c6023c0ca844c805f00cc0178d6d2bbe00140228635041a011c13f81251d3509fe24e880d070a024c04b844d00ce018c0ce81f50a1657a427385a72c6e4a3c3274047806622ac01780452bbe35b431a820d008e04944b64047893a20341c28005297a01c4049809700c6011c8c18397018e13c417e859304fd0bf64cb8b0b05fa2b4a13fceab087e264c2598ab916122c340758a5c808f127404b866d2622011c2bd864f17fe35bc2f281970011011ead8803e80733dd43c790f0805f00e42848047006622ac31a820d125a0b1428391ad0c4a2c7ca388a3509ea041c0178445092a013ca8795dd045a001413f85c902b61454529427fa45609fc9474779801235ba312d4d11ac5011e01980390a0e1424496820d008e460c063cb1316521d4c5964047806618d4336865316262484446402f9f2a216478e9141227e3aac89d802f018e18943bc8767008d125624a81831365125681e8f43096240ea060c86121e60b4c7f040398182125401c452b92b23b847938f29130e3c8c78886710c4a14ac4388046818300cc8d68039915600e4222844d0182256c4dcc4171af903064b88a9b0181256e4c5895b04d62722060c971185a134c4ac89211dc23c9c7948f231e2212c416a8b90807300e433580c0933b43d487685192021030601991ad115626748d68971153603044e3499d933a3b847938f1d1e4610fc2588a00933b273421f8eab13720bcc4ed4039806622ac01c47fb933a264c3aa899a807318d410687fb01fa272c24084950a0600e44b88a9b138e043c7ba8f951ea6095421f8c2d0a22254a01cc039087e264a01ccf95227e00e489d49cd936e28041358eaa939718d48d6866d0ca6271c06089c904d610fc4db49c9a1c63aac12a89b88183043c7ba8f9504aa03023fdc63509a613bc8d6866d0ca6271c4ac898b04d61fea4e3cee11e4e3c4478e8f2304a610fc2588bb693673b8479384b11e4525660878fab1f5225647ba497192e23b840858eec9333043c7d247fb9f2a3c74755810f132d0b1616287fa930f59547704971821a043c7984909821e3ca2455c8ab0d791cbe391939d0dfe1cbc48448ab91560484455849d166125a604980970b0258da455c8ab00662e84091811712d125b65248b1292d31c242268a4915dd22ae019804b2a6222ac06b80a30e122484565496784de095487749219242256e788892384a63c72490c255122f09ac871488d911a2faa478cf171e523c4416483010f9a1f243af91a72c0123ae10e82d5238122ae019804b1156035c00c80df1169239e0868efe91ab289c3aa8a22916b22d4792826b227922d6137826d1e3922ae019804b2a62035c0518709159522363aa8be691173c5c79380a11dd9204659789b3172e2e4c5ea8b948c8b0b3c3224709911a0b3c1668fe0806700cc47d88110e1221ce439909504a642e2439c25f1395204601988111e1209ac85c481180660984342c25f1e3903664e88261049a3c42019c03311f6036425684c30d0a458486688b51e52456c31380ab040a1ec43b38841299a20447f0888b22be197c38c9140902323ec02b84eb11551a1647d803300ae1a14142881111e23c22408c28511f6015c14e88f11e4d1a1647d80d9098a12e426184ad00ae1a144754709902e1af2342c0d900660baa17fcd2910ca21a48e387ab040a2364876800105aa21ca175c4ad11f6130c38480ab00ae1af4275881711561a1440886271a520bfc4328205238e0bac7ed48ab81a63252384cf271e461c2469440d98066015c47d80a701b23ca4020812101ad222e292881722b643cc10282d30f521f2c445830081b300cc47d80d90246048477f40d98066015c47d80a701b20a1406b802d008201347848f27139219c43138e6681b302ac06c804111473c2414e8f2690c30b5416d8fca8c8b191438c843f23d120467ef915905d6) (q (ReplayFast.packedGroup 6 0xdbc24a84e285d73c8478b895b1366105c27142d191f6045c0918fbe80bb1a34292924b0d1a019c01682b90a4a1c444e18b9900ba3c44877810f021a3dd47e5947f09a5017616482d100ba0ec408782ff12b60bac2548fa285ff22ac83282ff221d0ec61698f211dda0bfc175405d85a20bc402b805d0d060baca3f82ff0d663c8486291510c860ec202ec05d021a3f247ee8fdf053a254a02ecf271e123c9402e8eec8d1b019c017866f801a2f022f3d065006a443a20fc41f08422cec5f58be7176205aca51452b91f6048ca57452580ce2ee4a54803289a72524a3290ed17ea121427c8bcc895325c417fd47f18590bae438844908324aca15cc6bd005b1ae401640efa1e223dc2f39094805b019c01782eb09521c4415c8067005a3c4407782fe89530bac36080670cdd0bfe87990f111f623dc84a85250156230c17f84ad11810bae0338039005e003436c8067006500b635c868d0e22019c01c802f005a24b48c182df057351c452c8221820e00342268445023a07ac20080c1060e1f3c41f8b3b028e1d5a016c02d01df1a34033802f001a00e436c844d088a270c077897103b230b4a1784d309d64ccc29540ef888a1004226800d016a012c14882b904420ab4086841903f60e5c10580ef026e06fc3c887930206211c45d879b167103be908939902e205b4254802b0187035c018c4eb01f900b63468067007223ec016892d0246460c22682de805b019c346802f001a00e436c88fb00ae029c2268445005a00c417580ef01850bae47d889509d630b2061cfc91fc20a74061402d91f6015c053802f001a3c9c45182eb005a035a36cc8ff23060b7a346c68d0d721b060338033089a04740608b988d1b019c34644a9814612a445588108c5b0b245cc422185220a1415688f08063432c018802f22c2149410e9159129e1ed431682850f52200c06d9365044212b481e81431225179e0189338805b00b478488a30c4e459c3d487cb06020b4c2f38eec8d1b00cc337c445005e2fac4e18be70aca16ec3a7928517de2114a5b842102062ec459d921917310bae78482eb1e51193e877826d21c5095e12b82532279124e38e871f092625a224cc28501a9042e12b82551e49019e033810b0932049482d44998216245c78843b9991604f4550410b9246019c129812520ed0366092844c80cf21cc03380d91e2201147178e2d21e200e4871826d21de18d46b695df050a0c8c08587110cd6025c0498969072e007c38e928f298a43d433786230d1a21a443d88070db21b044ce835721c1042e439806701b23c44871826d21de21847168e2f0c6a0114023844d093a025c0ce864e81b3245c033c87300ce0364491825704a601142268e871d1244f4aef866b012e25a41cb81970e3a082ca62902f2286146489d40d980ce21cc49180d904ae094c89e82c5008a011c31a8d6d2bbe0a14002802f001a11142268f95227e3a1c2288fd505a6042c20c830503f61f340ce88050c9e120424c83b922750366033892310e6095c129913d008a011c148863505720014222844d1d0e10640fd819d093a193a033c873005e0034033892301b2095c129913d008a19ac04980611f2a3f540858a0681b3019c43989230072095c129913d008a0a4415c866b055a235c04b80931156160400f86dd130d019e439892304ae094c89e80450c6a35b4aef849d000a025c049931100ce3a1c06c9076924709544914a6b8dfe3a044f74a658c7e1c8a52fcf751f2a09647704a4f849e29da524c16f03c529162ec804527ca25a251dc66b06fd1daea72876a943f1274b054a13a4b2370a4f7c7290afa025a4e8cd7b1d0d25f603483b685c73c5c1718f28825708340954765948a1d944be49cb9396191c1d88ee092a7191c1d8427184ce42ac194900284cf0c9c19f902484cb09948648f0904e242e2132c95304ca099c7924953a27a09a478e494b9296254a32dc245048617e4007822c8a833eac7ba82e11f0104ae37f939d0e46150432d812a8333066403749cb8c8e188432f945f29ad27261218245003236d24e3c95d16a10ec63108269268a0ec22d0c50b0126019c2d042e59e2e3ca41728eec930f3124632875318d50b8e1708f10834f069c82d42dd930e0b8c87982dd2229261e887915505c243aa3a5c30f0bb253cc3a585432a0d0ba646b84ef2bf10b8e17482e321b1238622d887891a315bc2b845efa9f217bc3594347868e2caa467ca07144e1d445144867938e13bc359437fab2a33ca0cac8e10ea6234206cc19d032a155a01cc20d0422015a017c9ef13a200bc28480d90072272c29e403981b227bc1bf802f0a0e13d428091ad0072219c162403995b6256c3e88501163e3aac129803881b327bc1bf802f11f62b6c22284171b86233c06c437f93de14244f789d1005e031c1bf8a130a7b083449686af0d621aac2ec87232606261c073853d058a2724b374a13841a24b435886ff0bb219a491e85110a26284c48c89c89427083449686af247a1aac16289871e8a0ae24e4c5010b92294a48cc6db24550dfe4f780c7125a00bc08389d100ae23ec8c99259050a24646e1837f0246045c4e4437f8d6202c4b3783d50e66084435786ab0bb219a491e837f25421b6c2e449f3858a045c45549d193de14244e849ef95b6276657b82f5133d27466b194a9139a26d628489939326) (ReplayFast.packedGroup 6 0x95e02e82eb0a0200b4222844d08021aec0f581f109ea049445a8a5916762e645dc8adb04ae03cc0a38bd685c7455c13190c685bb004401086e502b50ab60068ada8227044cafc405d80ba097635b802c84af07ac56d893716764d3c0d6879d0f26070c09e813f17464c1c10541a781764bc206cc24105e236aa02ec0d929a2017401681a70c760364110c2212b36583a110c67d042212c20d3c02d01b2566c1d8803281b3017401680d902570abc31d867d192d042e00c940481b300b406c869d07be131c27580fd09f21404371869900ba19f41088bb913864a3ca72809717ee25c206cc3df0dc60b7c06c947107be1b8c52c8bb90e220b7c1108ada81b300b4085805d056a0a141ef86e317721c4416f842d1386036410884510ed60e141b540d98dc60364095810f11d63dd2095cf091e22272c792410b87be1b8c5dc802d00ba19f425440679c120a6c6b7405d87be069c016806702560174022863b041a08b422681250ed60dac00f80fd09de024a033c02d034e04ac15d842d0216041c12b828507be019a12bc2bb085a02ac4908306821700b40d382bb07be042c4e182e31731062602282ac8257069c0c4805d041a095c12e892d230604aa12ec6ff061e291212bc1a7031201740168257023601844b680451fb2011431d820d045a53741b58728831301740d383df0216062212bc8ab130d062616f8adb001a23fc09540678216097403340d992123eaa02ec05d031203640c483df034e017412b820d005a18ec496851102162e6456d87f7083d042e08589671e21062601681a704ae062435d80450c760834116869d0d2a0b74406847d09de03f216ec3850a224aac17e8745092216820c4c49500ba095c39c842d07be137c0c482dd021e3c5c14588f085bb095c02e802d034e12541ef84df0a4a10b44f0830705ba02ac210827308f9137e08584df21e6436416789e08a4b22ac4b889e0892b00b415d81a684bb0c2447887cd0ebe1254879911522be0b2412e450b9e863e9428c8fac892b34fc4364307892a0c1c3e6875f10d60a2c43b44e3848202e46b142e38a82043c171425787be2ee412b864e89bf042c987810f1e21134e34a84b1a55656c20c4cfab1eea3e040c48ee088fb18ec106869d0d2a4aac17e874509be4a2c23e850a80bb069c02e84b12c1a134c08c882a89a7583401982e307be259a258c02d00660aec46a84b10d3a27340068cd501761aec47344b185f202aa24ac54105161252033c0671ee9125686c82d522290bf695582fc87bf1aec01641a7892a0f7c0d38082892b020c1ef8495005a1a745cc88ab05ba20ac0ec8bf52a1512561ef8494895310dc34f4495973202ac17889c2886f18dc83e43df805a0ec635d86e2834f2e644558115034d0dee17982f5140d00be08a802e86c7000c12842ff8d8a516a175ca1329a100be03481d92a1500b601682eb0caa09149ff802e85d700bc35e802d13721112172c1d904fd04ee5dc805784820bd46d5402f805a04ec509802d027653b432a802f001a015c16287d1137613d41bd4057805a04ec32a80570fa2091c27584f517e9015e016813b29da195402b804b05ca13d42838501235a091435985fb045e00fc4c3837f019a58c44708e4085cb00b409d94ed0caa00bc00689bb048e2fd4175888d130d092638f803e827700bc006802d041e1af4329824911f618d417282ff0a0e1404336807f0db204ec0668eab04d626ca09dc6530c6a19b409d95df024a24e491d836300790bfe01688fb153600bc00682ff06f725c450342ff893a0114a30424984921af401692591af9092635e82ff0492045c0918507005a205c329802f001a083c33686d91afa0f7c1bf8987153201ec79482db1dd90926124802d0d7a205c1078a9b070a514446a887103fe16c46be42e595360e14329820f2516548c6be42498d7a0924016802f001a0b941758bf501bd0bfe334803e85d713e416f82eb140d0b9654d80ef102e228c7848f290d0a10da124c02d0d7a205c329802f001a083c02b804b052218d4aee8285141a18641728107125a141c09181170cda460c36c837f04922a6403d888d05fd09261ef8581272e092217fc7bf11150b9635e802d00ae012c31a82e505fe03f4275837a85ff194c107928b00c6548c5fa886e85cb1af401688170ca600bc00680df23962fd450384f9130e0b7c1bf807905c90bae03c837e839349640e442d3a5de27ba168c5f90bf6256412342b9808a0194344857f01250ab6a6e8728847f4bbc486824a843b003c7af40ef814e0ab43fe40c18ac6240a033c62523ae3b8410e8faa80c71d14acf92aa80bb22acb06403980c64682016c02d0d1a036402e8525005a29ac02e86bd0a4a00b40338039018201145cc80ef0d06219c04b809329ca007c4cb872281df0b1417488aa81831af447d8057014e512c34184f909d6025c359870129c9017635c8525005a019c01c802f001a1b6406c866b143e025c22681e717325454060405b808a53a2016c2b9005a019c017800d0a4a1a3402e81070a0e140411f8b9900b627cc8788f1121de03bc4ad91ad1eea43b424284b1178908fe29e852a80b7019c01682b90a4a017408385070a021a34a3884f5005e003452c8b9905920b4c16891ad05d6016c4f9868312b61acc2fc86050c861c0464b85a7050a0c243e6875f047e)))) (q (q (ReplayFast.packedGroup 6 0x145c2818a0f07ee1bb4a0d9533105a0b9427881c9143a26bc250851b035a1cec2ca42e593da145c1728984862f017428488ce844b0574376822483e701740c4c509133d017627e8317031247940f7844100ba15fc1fc85c30ade041c06d8425015628540f98b851a321054634410d89e2324202ec05d0afe0c5c0c491e5088207bc2e1856f1da6143c08384fd07f2036c21280ab017207cc1f480ab017213f420e810d277213c464785f31545043605c83e909fa17545ac8a41170e0eb439f92f112c23d947cf810d079a0f2c14e84e50d6e3cd220ecaa1191617cc5bc41f397f217c4aa9876080bb2cac18b81890afe3b4c51a8aff075a13f42e1850f020e17541fc80db084a02ac4b083cb09e201720c4c189062e13f41f48b2b0416107468083f7193607cc7658b8483e702ec9dc81ad278a07cc683441d862e062459584fd07d215fc1058aad1a02326c09f8561017606fc41e879519ea1e244169341127632fc22f963d03de1074933857688bf04fc41e8cf5277213b468341c98b2605bc26494ca831307241f4857f062e0624105845f020e13042c9816f299613c426444c18176157c28184f108e24ee4a618c8e88e358f438793bd16fd117eafa859f09fa340c1fb8c8b259e13c44148cf9098212145bc41c9862e062410595f50b6a13f458f81c915fe1b4c28184f11632551459095330942021428d882f0cba1a8440e845f0d79072627e8b1f03ea082c2af810707fa036c05580bd0a0613c4aa2847116423e6438a93bc831306240e480bb15ae0fa42bf85a10b4f2b5ca618a828b4302ec1f4813f037e530c3ca8789167e2e8a2bfc3f7062d072618b820b03120c5c0e4855f07fa28d405580bd0a0614f658c807700a212462788b20831314f427e8cfd062e0fa40c481ad244a0fdc645418989fa14f467e8317085a041c1f48aa116f204fc0f7850319d601dc24881ab24d232c41fc83a1031202aa29ec4fd163d101605d8791103206fca939666868f33f463e847516cd0c5e1a3831709fa0fa420291e503d22c4c29e8cd48a8306b42a244058a060d1c18b84fd07d22c4c66a84050a7b2dc49dc84f119b9101627e8593008e13c40708071080912460168099027e221c38a92fa862f0d1c673834715320d1c27e83e9062e2c4c66a8c8501760eb424892f0862f0c5c1d8c4f109610c5e1a38ce90ba213f466a8b130176041c1fd80db128a0fa49dc84a9076200b49bb85030dce333418b847900ee35a465543b1962602ec1d8449180ee140c248448f82e6123c1c4452b8e0614960b9838889bf11e42b485d302d61be4485935a89a72b5c59144b39656003467344b19642003466e44a98eb22dc224ad277168d12466668cf70ea233d2242d3890e7e4cfa23ec0b90bd5114628b81412661107e5ac951102750c3e0d68167061d0726376815d03910e7e0b4839e868f00341a3440599c6333466e8a5d19a90f8621583e687bf26bc5c08b7516f22dfc2af80bd00a10ec654c8b13027e0f842818ccc873f158409f9279037d0e162b0813f030d0c3e2b08c75027e49e2183cb6b001a2b0217ec9a9001a2622175cb65001a2aea174c9ff001a2652168d51105a10b960ae822485a73214ac98a9885a32a0c1ca8a8c857731b454542b983020e7c1ce8ca8855f2ad41ca8ab684cb584c83a834b208d08fe5b8841319550886a0e862883932bfc1128a34833b2a6409d8b708313060405c8f510dbe3fb209dc167035a16fc09f927b254904ae09f949f254901761e68a3e808f07a402340518b7a5ab2023c57b272500b656b84b2800b01740288069005a04ec6c880df000a011c08d82e9010607244be92ef09de025a023d1cb0cae01a406f8d9129da01140c494ff0c3200fc187811b057100168e58d9100d2113408c9271025617e415d80451a961a24a7f9461008e06740028779263904ee02e805129da01a409d80df04420994019959b05bd088602e805129da01a406f813b005a0aec11f82210e96100445a80350bce10147a98d3f210d088602e805100d2037c17e813b80ba01442268445005e0174028844d29da01a406f811d05ca30b445a808309d613bc5cc89c3235a0bc409d8221179909762dc91c4844308840878fa6844312144cc41c997ee1a6c01f81c90441095e12b80cc847f0abc5fb413b9e4a3c5c7948f1d1e46187c322412b888a1144226802f0105048601f960f0a210146028805d0fde04ac0bc805d00a226ec32b806501be1fbc09082d28257017402889bb0caa1fbc0909577027626ec32b806501be08fc4f7405184ba00b4095802d0242097402882d100ba0bac46a42d19b560c1c120420f8bf20ec2028c25d00ba00b40908051025725c46f086bb0e120b445cc4051870a083c4e189e10e1219f40958d3504ca194c31780df1afa2f74028870700da01bc38f8900860f25c46f0870885c710dc51b42d192e20aec132425791c20dfa090c02d04ae0aec12e8de10e120f7c09082651731095e12e805d005a140412b82d105c6020c92c89c885c718ec32d869f0cf6548a168c25d00ba095c016820f070a1a6c2694257805a017435d850104ae0b8c18380830cfa0b4434f43b18c061a7a183c02d0c7608b402282fd916a0b7a171c25704ba0e1402e820f005a1a7401f82df019a0dac931837f07be539445a872912724f1c2b988e105c5) (ReplayFast.packedGroup 6 0x4041ca840f08363f5a08dc051050a10b41ff410d948226bc5ba8b8500ee0f7a035c0bd133d0146284805080bb0bcc56d405187f60fdc4cf80ab05f62c4a004c50900ba13f40048051021a071c0358d0323ca082c08d81ad1452054464e411b823601445c341c780a2071c2828cf6821b0174028811b001213f41f481f7039201ac51481f51a0607349dc810d09e22a92086c0bb0b8206b40e287950f124ee40b38b43027a04320e6c0bb03ea290c5ad807725e20ea459e41c9801207dc0e3c05d00a2046c1f481c90a062ddc50893b909e233ba02ecb2d00a3071c02e8009039a4794105827505a606b403580510a1227b40a1939110661e64ab985ea85a7014428182d2839b071c0e6800903ee07d4035805d0b8201441f4898513da56e4174c41513c1073600481f70399017e0d6805e85a7142450742758a12073608d8051135d017602884fd0a12285a028c107038e140c02e800907d209d405d82d305d24794278820b08b60de402881ad277215149e281cd18e2560c53e405187d2071c13a82d300120ba48f2820b06f2116c2ae84f10176041c281811b107a04dc0a181cd14722d5c0cf807100a107368f2805d001213f41fe812d03990ba616981c704ea02ec083850300ba002427e83e903ea0ba40d693b90a8a0c3c18b820b0b8620dc2c1853b09e223443b78a50862f4bac3ca882d0af2214c368929f09e22a1a187c1c705d206b413a83e925d61e44081965d0f2a1e249dc800905a601741bc816704162d0c41b813d09e230ca174c00903ea046c5208009088207d416981c704ea02ec0838503023601742bc84fd07d201dc1bc820b106e160c29d84f11dc63b7c39f8ee70d721ca438182e916ae0e4c5b042e9ace21012169c275038e140c1f482d3035a4ee49758791020659742788c4c85a7140c08d8b7484eb071c0e4800900ba0b4c8f2820b04ea157427e82e9035a13c467c8aa1139e560c65842e989fa046c5bc42d3801213f40fa8aa1001201740e482d3041613c441b81c7023613f467c8b790fca322a169c00903ea071c27e8aa104eb046c27e83e900ee0c3c5bc41c98a0613f467541c783120724004805d038e47941058503023613f413a84f10a1a174458c8a35158e2c842ae958308f24efc5838c01104509d62788a31162e2af458d95830aba03ac23c8b030df605ac20989cf0a7216449ab41c9839213f40048503038e4794105856109e22c64aa28b2100ee09d20e4c11b158d071e281805d1632046c56381c70af2072457f8491092a2d143818393160d072602e8009163215ac27e8b1f07fa20dc055820b017a14f20e3c00903ea28d20d7c1ad08c1046e609800880d70fdc0044047801a31fc9dc8b54801326d40068ce9008e26d4004805d0a120ffc27e83e90a06021403581c70392046c31e84f10b86143c2bc84fd0baa1c0c977817311a206bc35d848f17ea0f1416141c987de117a0e3c51707de046a035c3e909fa021400692e709e201ac18381a789aa2882035c3e909fa0214281806a815f20bc419881d0f3212d42c881c6808f002428480470b264ab428184f10b861d02023c009008e14244da84fd07d2140c042806b09fa02141ff8285001a0fa427880af140e003454c80bb00ee003464282d325e102be057800d05d22a3c63d8c9f198a02ec09e8393037e4ddc97887950f2e1b4403a87e3103a0d3c4a89666815f00346528c81152a2884663839300ee069a035c2e50839011e02e8509136a15e427e83e90e06108c97b8c0902f6558c2818085008e01ac2e180ae80d700346408a951442260c5dd80bb07524bc2023c42302f61c0c2bc92f7257e142400685d50a2e0b940ae8957008e13c40354047812e349c6e3840308b62a3a004c9b500120e7c02384fd07d21424042811b823606b40068a070a8a32aa08dc00d16e1011e02e8593008e072408d831688ff0e74a8e445f801a0c1c5108cfd0a82329222ecbc108730e74655439f801213f44da86e9001a017428488370a060e7c4bf8a9101762a3c548897f152a157422d8a4b00f2494c2788a92873f20dc284800d073e338a217c3fb180d0e7e27e83e9001a100c09f8085073e20f49b189b7073a27c21cfc00d05d2327c05d839e883b003422e4085801a3352004c05d0af21c0c392835506c200240b9930113d60e22004c05d136a002427e87030af21c941aa86d10e521974b18800d0baa4ba493285990b36107445b88b9147a2a545488a8f137e06b4429808510522a4c08186ad290610d220ed6310af21c0c1f487250da2003467181ed801a4dec5b8400980ba1c0c2bc872506aa17540bd8389001213cc28181ed10fa16642f2400980ba1c0c2bc872506c20d544da800d09fa1c0c0bd83890af21c9436887290cba58c42ea9265012e10d406f8bf509e200242018983151e2a440428a928013002468f418d873a01ec43f93f10319072602381c9085d09d6242880f2aad02be36a84390db6108c2878579036e17540bd8275079202ba035c7030aae21f4035838d124e11fc2fc9406862f164c354864b008d07261b0849d0e45017628481c900ba289a172c517001a04fc52741c98a1207220f9c81922ed072602e8a2900ba0c5c0f984fd07d2285c2e081c91442479476981ef130a26bc2b683f713da04f41d68c1c839307cc02e84fd142e17042e883170a1a)) (q (ReplayFast.packedGroup 6 0x50c43c142258466234a0c3c56b18ea1e443ca8789105a143409f84f7106a120c0c3401d801200741fb813a8253002401f401d803a04a41fb819d880e33a20a8c5011a0504a63a983f7003a002401f83f7162604a45b88c4902a20e5c0ce8ce31956156cb5e4129803a0024094815107f60fdc4a289432cbe02ac50382f1189105463a9815083ab1d3c65f415182a20fdc6248a991626159c00e8009007e2a6465581691782117443f818d0fda33343c6866b254a172c391415182a21d3c1fb84b282a317b41f4925f07ee2a646248b1316e206b40a8841503a90886563813f1481087e46d800d1281084e3c58ca683db002406341d5a4664bd20cec17303390736564800d16e507265fe884b2645068e5b6800d1585067601e870306c20d544fc401d803a00341fd80ab05de2bda06dc00d085a043200ec3f701b6067400485810dfe498c9718361003a068c4af892d12863c4a0d1c015002e3c4a00ec6ff24c616040b78d210346069478981e5003a005404941c784260844294419d87ee49640ce41bf8a1e15cc037419d9532036c37f83e908ba2c4c9178ce326e2067207ac885005603d41019226834f1224acd4181888208aa06dc0db19cd05460d6847b24aa550409b8ce32b0e335206dc71101b617b209dc40b19c904ae0048ce481b7036c1fb800d0219036e1fb894300120a14589812b08d204ecb1580db153104ee1428a0712565832095c3f7162600246728b710aca4964624811bad7a32aa086c0091399036e1fb8285001a00244598b5d2bc20454294835100660ae44b0405f8a022de2023c047027501462ce8bc28013002402f85ea808f493c20f400980a2002406d873300be13c400684fd0baa0fa4603810d0af6142409581510236011c0d3850f0b86140c15f81bf05f61bfcb37951311a2294c1614047808e1424278800d03020becb3784010eba06be0d692db246622ea0c0c509001a0bf45a582f516650546086812b0012142402884f109fa0fa40c081af034e140c0df84f1001a49643ae81c7140627fc4f889d70ad211e4761816b0df205420e3c1ad001a4ee49758ca31882538c3c841bf8a0613c40068b6905fa0bac202881f0eba3b0a0d7c73309e200346678a0116ce03ac0d6850319862f0c26f870b1941060606d810d0256142402884fd07d2145c0c0804702864b3c419879908ea1a8c0df4181801a0d1a095ccaf0011043606d8051001a00241f4811b0b82043409592e70302134c54a83071902122cb37418180a204ac973810d0236036c00484f1001a0fa40c085792cde100492c92dd0da207b451e804715262a1453781ad02d603cc43a81d4830300345b78a97283a4dea095c10d02360144006800901b61ccc27e85d52446060454b812b0576134c2b785c30a06142415f8ccb140a160c9534181acca0022086c051001a002427e8711021a0734016410d8e22046c02880db00120fa4095810d035a4894023410d8012014406d800d0e2204ac5aa810d147904ae28b82e50e66003491182bb0441043638881c681b7017c5f98051001a10bc02fc009035e492c0d7812b001213c402884fd07d2072402f80db021904ee09d9699197e103c1c98c3481b706b405f91f101b63b4c284820b0fbe082c26089ec81b706b405f8733266a47c406d820b0fbe107c2d340dba9a21aac92485490e660a142ea82ae80bf00240d791f1170a01440e480bf001206bc8f8812b09e213f41f49249083653442a1854900be036c769820b0a06157c23840db8d5602fc39991f1050a13c407e85d5115e28e428894c30416170c93984250a0614ecaa9822480bf1aac39982850baa06041698181017e47c4142851700be04fc376963d02ba141406d8f48839313f40e48d01001201440958733035e4cd427884fd07d24924a6885490d42087c5508ed30a12082c2818cf9035a0c3c3ef8c3118de279c64380f309bd0c3e0d680b913ea276ca218a0a843f1aac39982850baa060410f82d384160abe2e19273084a140c29d86b7044b11dc63c421fa49e322a0e4c009035e47c427e8b78838f060428b8224835f04ac14283fe808f13c400680470a122792086c5091a0e4ee4513405f8b8213c409f810d00be06bc67680f318a104ae1fb812a821b47c427885090a2e0604388810c825704ac02881c900120fa410f81c7195e0abc16942fb801a110c50241c780a2003445b81c7152d087e0958051001a002427e8181039a087c269893d038d087e004812b039213c4028800d07d204fc13a82d3035a4dec9d086d10f22087c0818cdb259a311a169c051001a23bc0e38b6e84eb599425941a7834e0c1a095c05103920fa4157812a834f00340d3412b82560024028800d04e90abe278800d09624ee42848a0684eb12a46578a988257060438881c900a2003400484fd07d2073401680bf24b200346558169074204aa0e6c5c3073107261fb811a838f002427880fd14ad046e028800d09fa3352028c50900a102f692c8b0680a3264c2f580510012071c9258b2a80a3267c00481c709e2106c92c844b023602f400491f1020213f414280db00a207d40e4874d1e5e0bc453641c9957e2acc15780ed1e5d071e142805107fd05462078538823713f414280510012046c58e966f08360ffa08dc00909e213f40288afd0e66046c58591f1266a2af45818af10f7a) (q (ReplayFast.packedGroup 6 0x261417489548117011c02fc055135d011e105804700be022c0d68151030e07c4b65822b08360a4c22483e9244a32fc2078c68845706b42ad82f700ee22440b583e928ae388a0c3c20b008e017c0458151035a08ac92c841b030e32fc9278a8c84573464927957e82a3050c2ad873902a255fc0f896cb00ee05de8b584130df605ac3cf8e23080e2f620a8c73912aa177420a8daa8117017c02a878f2d42082c023814300aa017cb1c942710661da43c7925904421bb40ae83fd2d520c3481c405f8416011c0a1924b00be022c0a88cc102d605dc55794712bca0fa42008bd882ef05ac18c41518416011c045924b24ca33dc0e381508117017c0d6820b008e050c110855b02ee0d9c0f894710b02579404383e907f2494420083bf04962244055808b17b206bc368822b02d6038439186b528d230fa1b3c1430ab6551c1b383df22d6104c37d879f1c46101e3f5833d28a90f7e1f483df151a0cf442b43679a2a11ea0bbc20b0286105c0bb870302ba11141f483f9112202ac36892cb0e460e1c94c82bf0bea401435a873f2015017e023820b00aa017c5b1836728e20fe45a880ab05da2cea1b3c055148205a418cc39328c5017e105804700aa499402f8b74830f082c9fd855b25b622443ca8a6106cd011e110805516b2061c92c804703e20a4c63b840f186d011e925925900aa08845ac820b29520fa40238a82830f061c1108c9c830f08841058187150651c41fc8c3701560bb45d141878e7203dc02a8b590b9a061c63b8413112e2e8a0c3c167035a105c9328c89088a0fa4b4c873d030d08862ee801d06320884a548240880b29cc54692d914b1100e20a814687ff103c44b43fd80aa2d8a18cc20b249608845148055135e156c2ee831913f605ac1c1c41312050c6620b83831152111a110c01d2816105c110820b28e210042ad83188443015400e947104160884280850723e61c3c5bc43fb98ee5af461b43dfaa8e518c546439f8f3646044294319aa8e240a189c0c1153d017e0e3805e8587543c02d819e855f0d047f341778b0207c404388ed2c521c0c91d8021002600a40998177055e091a034c8c5006501560a785dd00aa01a43fd960c80ab01a40a780550bba0b0cb1588d480d30c4c0a7800d2cca251c03443138e720b0e0a7800d128601a20eac143073d071e0a1861a80d317740a7803f029e003403485dd130e07545034069801a071c0a78c850bba01542c0816f03ca023416f80691956526c4c341c7829e17740e3827d930e075617a82de81eb03b4352879b108a207c44484d90b1e03d20e3c00d00aa053c5038581125a4b120dac397007d0536b398bf11a0902360b781e5036a176c0a68e330119053e7658054820b003c00d810480d3176c6c88c252a0d01560348055029e07542dd81c683ab00340348a98829f17740a780690406496a034c14f00aa01a43998421063104462a187050f6501de0ea8cc080d301a418980770832044409e856705861e1c3c9827c858704f49a08be517610446034831300ee159c0a785bb282227ea034c31300ee04f40a78055022201a416189d280d34afc0bd84190bb61c0c1c5925d08e601a48e580df15d1044695f817b0832176c2ee824108e6177412087030716082c0ae8a2913860f7c1d4873f08a101de1898567029e01544f680f700ee31dc64e8c37179e2e8a03bc5bb257e49940708c8900ee177c428877d2d8611f408843df938653b41d4903684f719cc8c8827a84fb09f41cfc3f114d10c6699a943b0e921c1435881b1064214a456c83ba8627053c4c28a7305871064178827d919202aa113c57306aa494453341bf837e0e2a0e3d1c30ace003464293411955053e0068055253a321454c88f50ace16ec0069411195504661f8800481ef576464d40f58df61044b344085aa0e091428782ae80ab4af402a85dd040622cc2ee803f0bba003454c8a07010a16ec16f93cb195502162dd85dd2c62499443c837f027e01dc2ef922910921b44409878906261c8a02ac2c307be02141cf85dd257a0fec56b892d003a109c1dd964d26e22d74459827d038e0c642aa80f7022a046428880f5029e089c236805487f700342808cd5027e186c28383f687bf021495e85dd007d02161cf92bd07be1bfc280808507f648b40068ce287f71bfc09f861b24c60fde0068ccc87bf0e7c95e85dd001a0f7cabc963105be1404066850706fe097465543df8bba04fc28080cd0c36141c1bf42c3803a2b3495e85dd007e4af41cf925f036e176c2b385dd001a25944c3894319d232ac1ef95790dca15cc96482df058621fc06688090fd90b0e372850f0b8e24bc16184fb14b50f7e2ee83de87df1b4491443df801a32ac0b48ce905be1174b52887e873f003495e8a988733007451643799b8635f435e436d997e31a45138bcf17d50da6252868a8453012c11443678a2e161a1b2c01d242d0aeea8f82ba8673170c46842678672099a04ac737012901ce1518072858f00741634361801211321aac6fd12310d4600e8368868f00741b64317803a0d9a187c01d06c90c1e00e83fe85fb133440542fb803a3082152c01d05490bbe00e91cc85cb00746d142d3803a1862082c10502b10b0e2a48a18829b05cc0a6408d91da02320cdc0430335022e00e808a83531cdc0d442bf86821a5a15cc70125c10abe38084668467) (ReplayFast.packedGroup 6 0x541fe8b29037a502c200839917060074a388aab28721e7c3c48167044233cc65d8be70ad611fa0a2c34d07fa01dc00a8d1319761be46328b29037a00741918107050a10b40a28b83035a00145fd83f515561fe41d087cf25b20c2203bc1bd002a0e640de801d002a01dca0594710802074402384170dca48b428087230dea19ac1158149028e2cec5b1825d16f105266568c5116ea2f340d6814884572904aa383128443141c00a4077837a00741fe80152952358c3c7834d00ee2fec18681472afd06fe2098146837b06f41fe8c9904420ff40de83ef17ce06fc110926517960ffc0de83fd165231945558d1719e60e0c5c14221837a0ff45f383ff037a0ff45948c65155632ec18c8d17028a21fc2088b8306ce1fb20dec3ff0632088402a834d037a2d6463b8ba3150632741ce822a837b08844648401069a01541ff826114b22ec40de8b3a84c306fc110834d008e15cc92882451192100402a831907fe0d7c33582610ace0ea4aaf8b51170e2d8c5ba818d82d20632130c055155e2a345208391045508860a281d1869a0c641ff81d0837f0ba41fe801504c20c641ff8d131932319468b8aab29ce15b40df8221181e2e0a0dfc3fd155632640df83f928262e0a130c34d05d20fe4a54805507fe098403b8d19170a2fac540822a84c301542b282d100ee55fc07b82610f1d0ffe00a83f928e10ba617483fd802a0fee0fb8360837b04f41c981bc87df303c00a43df8b8e29321dac1ad270e50e21cbc6db12010e0e0d6813d082a0ea4452436d838e23121b3c7a32871099e811826706760c947ff40b79346262c42b897880eb02dc03a43398aea1edca3d94e914990cc64868244865f26840238a2485eb54bc68942e98632358a130c30d2abd053e0048c0a816f02dc4d2841104c101d64fe89b1081e278a011c34702660c5a00ac34d0046571456d89c3176201d400481f503de111452c8b3b080205a49e1879f0f12053c5f584fd002a2f4c105813f1805053e9ac8503179901d6ae2802315b62ec44e18be7008e16ec02a831903f62cec5f78bb9173206b41cb8b4917462f3419784f917a5005628184fd00120054198807480af079c0a78a5480470d34ae2805703de07d400485dd13b20a142168445063210041b3820b05d21c4417a87570046223c1d4839d0fea2d8c1fa969885eb261417a85e885d30ce417480230ac20ed41b64339867226121b3c009088a1754287856f0b86541c27e85030ae213c452988e311890ce617a8a7280af571402b81fb028b0fe4a094057869a0c64ae281e713b20fe400a8057028a288c17a8c64828b1604928824507f211142008047072e0d541af86690cd6051447c872b08dd05162dd81ad067205146608c3f169232b21afc723118e016c4624145835a4c940818845028a0bd46358c3718a20cbc27c8c54867328a44fd89ed12362782198c57924a2307c1aa872a86330fe4a54430d881e104c63542c18b020b0c39187252bbe4e5a06bc235081e439205bc41304c101d619c80b68047158409f82e9061a01d200ac023002a0834108950301ae1a7416041c1813e49aa0c5c1c11df609bc8274075935e2d8c5a8807502d221fc9f8818a861b569417bc4151b390ba66608c6b07fe2e1a075c0eb09bd0a4e955936a84870914121860500360c82130c9d5082a269a115c1ad0456159c1308c77044230fa130c1ad08261becaaf92d9186d08ae54686fb0809074656d8a35287e28d42b38b07165a2bdc0e8818d0a0e2c62110c4152abd0746583899f165a2bdc5e78a34838f1fbc69841c184c6098478041bf8ada32ec632840f2abd06f62b39682835f0c8419641878e0606fa0aac1550aea0c543799301061e0d7c6a5417782aa15d437280f5868e03d41a84149873a4b6207ac3572cf9022e82383292091017e00d81bc808f0154105804700be0c8c0a1808b01ea1bb4083814902ee106ca6886a10d624a6c080895d1a0e317465a86d31fc505de2ad85dd038201da0a4c0550416011c02f83230286022c07a81ad0bba105c92c8dab01d24fec91281af082a346207ad63d2451022e105805f028648a40bb85bb0416011c07a8149035a017c2ee86d125c61c8c37a865d0cd6061c05583f911920014200833d0662022c07481d10f3e040c3f588450bbe54046564187835a050c2ad80b9110105de105855b008e492c07a814900be050c191810700aa17740fd815d02ee551c9308e23151a104c55741779fda0c8c36883410e4626f47f383f9253103d69258055170e082c02f8143008e2d440a48b6301ea2dfc1f780550e4619ac2758b75038e2de20a4c047020e01542ee84172c4e05220a8c41709b5017e105855b00aa017c0a88b5907f64964b1380f682a30074a548047041616eca0a8151035a061c0bb41c1ad7a36aa0c3c20b0ab6061cb5e8c6a830f05ac105855b070505de6608c3f082a2d245ea8cad09de32d20a8c04700aa2d4417a8b3a81172e6462880790bbe21242468e2680bf011c105855b0116017c541932910921e244238793108a040c0d6813f02ce4d3cb2181c0811701545ac805f808e00742ee8055020e2e6a023c08b008e088410585dd2836017c0d681510286509c120882924b2040c4fd884f13c10546110804713d9022e045924b008e0884105855b13da050c51481512c4e05dc4fd41519452))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc2838937008e15cc9288123020a2d6423d8793108e4ca4942856314f104161e283cb077e007400a80ab02d6041446540f7810e03dc6b141d7810e0054055801d04c212120cdc3bf003a021c00a80ab2cde5344355819b05060aac0eb88bc890b31e494485f48907120c1fd8be6890700741fd808715560054055808707f62ca464c82170752193494488ca85a34a741fd8b82802f005c1684227802e089a171c01705c5018e00b806288ff005c4a64175802e05d223ec01718850df600b837c846f005c11b42e7802e0b9a073c01701cd0dae00b836a88eb005c53340d1802e0342239c017250d11c600b8b9c88df005c288446d802e1c1a234c0170e55119e00b92d088c7005c8c14461802e5142223c017088d117e00b92a088bb005ca004457802e3b1a22ac01723cd114e00b92748887005c91e42c1802e4aaa0f8c0172515051600b91868197005c30b402b802e00aa043d6a1002e0514284808703e200545f3890517de2b6c02385750e9e2facb63925106aa18740658b9d0fad05162838509010e3b2ca388adb07d200540a280aa84e70efc1de8906828b24dc5f38bd3179a2cec05f8563035a45e2043c145010e110caf24261877e112a0cdc2611bc2464c3ee4087a8e257941df83c303e25b1c1608581010e494412586bf0a120054055819b0aa615442a3926d0e4a114413990630301114600a87f0833757940cd81f108935b1c00f419b83e25b1c1608581010e49441259471002a02ac10b88c50d7e0ef41df84492122424c195832904d642647fd8f030dd6066a224c8c504a61aec3c044438a120054055841b05da36aa21ec391075632a21f5c3eb162510c64c0839107460ea4542434b802a1a7a19fc1ff044308841a5833f0fe50d2e83f834b2091022e2188899011510c67f58fed064e3f9a110c2211ff110be31b9316884310845688391160110861d1838f159d107e12f826b1e05107620e875b1c39107619383411d0510461458d6087fb160439342f5803a002417a438992c208cc0618343068245a41c483fc881709144624407880e3e8419a8f8c880f0c9c1a08f92880b171c98494730a5d0ffe4878961064e0ca436143fda2d20c8480b902100260d04a778ffc87f348ac971815c87eb14fc7e143ef87de4434193910287df0d0419a90fc87c7005c928872a8773359c14d8dfe873308cc15f83430d850e261458f3a87070a8c7be4293802e016420d966f29fa0a4a1b3c3671a390c6618c838322520cdc8a7438386320d0c194913686cf0d9c1958fb70516447a1b3cf910516440218cd04120560cac81a431392220a6c7c8430d95f202fc6374273843e118a138c371054617c2082c01700b200540558105054e24441948929117a05741aa86e107c5099e1e2816a843f148c2e441e98bea43541a1878083af0a6c9f141959bfe0a3470b416b8efe147414d8774820b309c6af40fd92661f6c3248fa1066a3d9206ac0150156305494480c391fa243a02cc059004b00944a14059801a2372018c26704e100a6108820d2a060162012c0150156184c30786090c022414176891c803f007c40a8c84803f2e8c00a80ab05da30da00cc0170032041200bc30d002e583c30880170bfe18544b78b370912534200bc92d1152005c0eb8944802f005400b802501aa03f422b860d08aa0a0c00f8c1b0186139a00fc60d002a0094141801701aa1064018860d002a009414180170bfe502c118891f005203f400b8607003e023c1238f0d09de1aec73185c481871adc018c0150156005c2ff82c518f200741184029861a065400a80ab0062030c07e85d71c66005c3088029004a007c46f896b115224d40238055249602e421893db12ea3d44190892502d6104c7a783f106522f620f3c7332c6506564a2800d11bd00c60188d2103d2079c10f8055032900c6139831903ea030c07e85d71c660d9c018831286cf114c33f896b008e237a189c5ff002a183434f80ab002e08c4189844111be22b42f8893512ea005c0148025003e104c9ed434d887a001218cc30d03fd0c4e5e380aa861b13c407e40c3802e009406142b5856a4cba174c16927ed055e27f86e502ad096e12d91a485a3084441842af8e1a0a3e1c583bd0711098615893f284bb2e340068aca84570a3c6ca4221855e3fb20aac2891e7a14647c24149a4b217740a48155044205141204221802a49640aa80ab05e2274a0aac221082e05240b98047002a05542ba870324ca49441c58ad503e24fec00a804707e6143c055822b108e1e4c0e485bb00aa02e40e281ad05f22cea115c5bb0bbe173c5e641c98b9e270a0a4c221082e49642dd8055008e0054055844507d2007407b870324ca15cc91587290da219740e48a5914822a7c2b182f9130a4e340d685bb038a14040a441c9a4ca49642dd8055002a02ac2b381c9027a08ac5ba8b3b00f60ea410b81850fc20d3a0e4d2650b7600540558ba319120be403d89ed039213d4647422b827a56e460e83a90b4503de2dd80550bba1e3c07b957f1772159c09e83a91839088656d801501560bb457b41d1866a41220dec299054241420a4c0bf077211ea0a3cf5305323d2a0a2c1f12d9501de5e3921b10bd00560de801d07fa005403b8b29028a502ca388399044210045558b8319e650e43ce8665028e58c41058501027e4e4467f414780ee) (ReplayFast.packedGroup 6 0x5720bec263013f04a4270801d038e05f404f825105f62ecc21a80ab0a96097c78f40ab80b2010c4dd8605276e53740554251837e1634a6f8335224d027e0e3817d037e09442c6809f066a453204fc251038e05f404082bd226a3e3c87f862b006e027c2bf91668b1b0c9c1a0913484a3071c0be81290366020415e81bf0d0209441938f8f226243fc04f82050aff1adc3d3884d226509468a48f9b2212081404f87a7234e1adc128914a88fb01641b58592886b016403682490cb201bc36284688493006c00785210dda16040af417d891212342708059002a1ad4329846908c6144c329805900120914123846d02fa240436387451766092421a41c781020af435d847d038e3de223ec08108fa071e12681c7173111f6244808100b2002400a90db0d6e027c87b82cf0cee0944b0689870f8e11f439c88430c861a9a0e3c2c905aa1adc88e4129838e15fcb32812900b215fc1b581b309c200540df800924c6095c09680c710f2050c8199007064e40a2094c57f00b204a436d858c8aff071c0408015001214a401f41c7801200540e38129003a51cc3628489276615bea89803e838f1aec09482fb09c2002400a81c703fa07fc2c092ef024a141c2c8856e838f1adc00a959b0d76071c2ca842a838f1adc00a84e1010204a4acd86bb05f600244c3857f0b021bbc16f81c71055165691d857f8366138415e81bf00120054063844f019a2a64a22813d1fce3fd479c80370afd107e3378594844b089420f897a84cb06fc00481ff011504a602c8489091a00541328129058211ccad8426584ca160402c836b25921662132c01504ca157eb32855e8b33122423481450d9d157e004855e84cb13840df8009002a07f4132456f84ba15bc2ca800d16662e948508bb484cb09946fd8ff88b2b2ac406d8ad083a341fc0e890728b271b14a394591838e398a174d32325220ba22c7c48900b24c5c36491bb0b1b15cc055458780b20b043a2872f2765160e0a283e68aff098ca2645778e8a00fa231c6b500b20024019846305bd09be137854a8ae32c3406d8abe8adf002459c80db177914c60048b7b19b2036e06d800d085a0024063800d0179036e06d830d801a10b40f640db81b61ccc006842d273a1a84186963315ee12c429895fe861b00340048b28838b19f424541bf801206fc00e8c9881cf039c23341bf803a15dc642801d15fe06fc2bf856f003a534435086b1038a27b494d8c8e838b06fc92494d1008e1adc2a18501002a00741f98266837f052400e8c77003a32742bf856f0ae200740e28087037e2a0a0e2c01d15fe0c3400e89ed0afe15bc0d685bb002a00741f480b9038a1e44081957122d630e2186c149061915fe00e805515fd15de0068571803a2bfa0d3c6ff00b21b5436d81a68adf00745ac456d83ca4e4a0d4c1a908ed15a631d822d0365157e22780c70abb0154672428585123a1a07ac5730dca03d2054c28501510e26142838887c70a142c640ab87c602aa2adc28529490fce14283f2802f005c0554077850a01da0bbc28502ed03d614280f4802b0054055420f850a083a2abc28523b10876142821c8aab0a146a54553850a196a1b4c28506d1154614286748a930a149fe4547850a5642114c28504511516142936481370a1404d4095812a02aa212c28508490dae1b580aa831f0a140c74541850a325a29ec2852ad914ee14293508a730a143b940dd850a0372093c285024d146e14294a08a330a148694511850a1a4223bc28508ed1436142876c847708ec055446988d202aa285c285253114161428aec89ff0a145fb44f7850a5a32163c285058d13ce142921289db0a1499544e7850a529a272c28527a9137e142893089b70a14a7744d9850a543222ec45d015513561428d6c85230a1414844d3850a36b2264c285275d1306142948c896b0a148ef44a5850a4a2224ec28523a51256142921e89230a148de448f850a4622118c28504610af615e80aa856f0adc05542b1856202aa116c2850459123634a80aa89170a1434f4283850a0a0a244c69b01550c1e14283068193032405540cf819e02aa069c0d3015502a69b282a50ec6171c054435986b20d5c0aa448580760a241438e08875f00541d741838306120e14f82891db9060e14f82891efe060c79e40b78416005405580b712e20a7c17882890eca3b7223dc47b053e0a847d88fb70a323d1a0aac80102aa142c14590190a3244420aac29f02a90fbe1f7909b214e0cac84e447b8a160a8c81e91590a32458a138c00b05f201d20dec1bd210a0a74825426784ce00540558181002a02ac1338781003a31e43b9827108f603dc04386412d7e120c0eb814915062d641ce8c2e88f700540558bcb0836492432093ab0f02525c1b88c768283082c0a08143146909c600a80ab04ce31e43b980f7003a1e041948343292e435423d94c884cf03dc1df847b04ce048c2254267878a0efc00e8015015609c4133829d002a02ac00e827106261214244829b1f3912261b8830c890b0a6c7d7430d803a31da138c8cb12220ca41388f6d21a20dc4186427184e231da23dc1490905075e5d18a59027a2b6a0cdcd63027a05aeabf8aaa820b0054a6886ab050503de00a80ab010e007424283c501ee2bfc51a8adb02d60ea44659289200103de1f48009003a00540558087090a066c24181d703d6)) (q (ReplayFast.packedGroup 6 0x1c00080031f06002460a8323208e0aac01a803703f6047c061818f122100de1918c1500863e0cadb82ab02ba11043a1805903d605d428693750252149c50a4035875a0eac52c40198a8a5a1c3b182ab014e149c1ef82fd292d001e0018f05000e3f1c1918f83083a305400080190252042401a8f05122209ac35d87232926270201ac50106463e0c20e8c15000200640018f050012243c488826b0cfa00bc24586b729a210dc5dc402f84c6000200cc059005e048c00c80350a3a1294a4b808706c900d626284b9098e0344a4b8131079a16ca017c5452d0e1d8c15584c307bd001e00080070fb2045c26440078002001c27f8932800f030ca4b87d9098e14ea000cf83006a04a415883ef182a000c85b803721620004129826b212209dc78240019f060ac41f790b7000242cc3118c15000e424403982cd059600bc7e34073800242cc03988650ece469c3e980a106023f1c219802fa08e00bc8564007800242cc33982c900e621943b391c7234e1f4c13c8301000e0e3c11c4073800242cc03981070606585c3e44037800242cc339862304da1c5c01b90b5014a4244164825b0c8e1eea052c0012166029408394ed06ea3f1a052c001216601cc43291a7014253b47e34073800242cc339801500121a3c25695a31f8e0ddc059403784da19cc31182cf06ba216c42e8841234e20e43e980a10d1e0c0c7e384ad020e568a01acf83000202d418880031f0600048598015216e002460a8035216a00dc858843f00e61d9c3e980a5020e043c059d04703823c12039c671216e188c60a868f00e612b428f90ae814b0c24182825305b6424454d8fc6806f0d7442087d3006e10cc1df90ac806f09b40598309166a0b6416a81071f8e42b4848827f03b2411a01ac0030d7242dc8588717002a1c8c21f8ce68007000c0948f83056a000461183270682305401b8627002a097ca6b87af0eee029408a9343006a00348f78fd2822b0024087907503823c6a01ac62704be00dc00a8009268610cc83a8035225d0296313825f29ae1ebc3bb8037020e4d0c00691ef20ea04747e940039f060ad40008c23002a0c9c1a08009182a0c8c15887d907de097c00180a5020e076c7e9811520e9076e166837323d90296ad19165014a0af47e982ab02de0ddc0ed81971e35000e15a8f83095a000461182b107de19cc12f86270d1e09ec43480030f56236215ec1ff20e90ad61938341083a3e0c10d87d9053a0a1c89b9103056a0f2c1e684be84c70c1c7c1425d84ba0d041938e8484bb387c1958e028253101c09442499d3e0cd4703421b8536101a072c103108a1e8441280e4825b086c199406f803a16040b982510e0606fc1478249275a48ec09680432bb605f4037424980ca05cc3818387003a16041288015001207fc11e82491a36107a128d50f00b60692124c173051e0e1c032823d034a0c44152806e847b047c188412d877a1c0c00a8581003a4eb491d82c31cf204b20e3d4c91eb259420d9c145002e0f9a0becdd91bd20c9c6f240658002019400e858e825b05cc1c585cf083d019602c8489038e11bc0328009002a2632055c00d01b60bcc55940818aea2934986927e80d3437416a912080cb000402c806908d21b2436580650366020400480150156498c1aa92e3025a071c4c3846304ae05f48a282cb220d05f60be81be838f0ef4000417d87460ea454c40ab80ca01f6004806d802a00fa034c0650012005403e40658d6a1224246805902f50006244848d00b201a403282c100021ad432981f10e890006032801509c202040008489091a01b405541299ec60cac7b840ab837e0074004872f0b0e0fbcb0682cf216a430419590d680db019400a800909c20204000806902fa04a4244801d00b211cc17d843524b24cea032c1c7002a0024270800100d204a4244848d003a01b41378205008601943f780ab007e537490242059e1609b4783406d803a01645ee80df1afa144c036846d120209242e741c78012005416f41c1832e080a0bec5d90bae37fc8c78e1b059e261a0bdc2c12b6101a600a84e10102000403486bb212e428c46282c904b901a602c8009002a05f4034836b0a4a07040fe817b08460e320e0c17d0cba000404084e1057a23141b7904520863d2c32382c9038101a632e84e100120054034417d8cba13840048015118a00cc32e801509c223140008081037e05f42c08431213a18b4849417d80b20dac394409f82020822000c09f0002098c9908009002a00ca000c00102fa04a40d98681013e188404082bd003a071c1028643276e1954388865f10b621748d387a929ae459c7c283631f650816000801d013e1974094805908d2081436d8247048a4bbc98c4205803a016423486c708fa002400a856e838f05f4000801d08fa04a42448059001200540e3871127661bb428b852112a208f42408250838f05f410287b11082000400e847d0252027c310848900b2002400a865f0cc6190c24084690d8e071c3768521047a09461c0803e847b00242bb41c780b2197c32184690cc612040d98009002a1b6c0e385d904ad071e00e82fb086a091a000c17d003a11f409481b30d02027c310865d01020af4000823d29ca071a11ec009002a05f401940018c42216c42e91c70f520814a6b91671eee3e1400086470479071e388801d00b2197c32184690db6) (q (ReplayFast.packedGroup 6 0x142c0e441a780165a1c4724183820a3b4c00a813102ee27a44cd81191d9626ac2ba89f70826270c1f98391042e381c85d83bf0786026c4b04131820a3b4c098414f8056289a098c73904810416082814f14450416023899e81ef0f3c222409d813a03dc1508d7881ef00743bc40d580760a2c1448d6e80eb082c54a800d146501ce0e78066808b0ee414384108017002c00a806b00ea002c082807301aa005404381f7034e02fc09880830c7608c4022801501ee001408c818314f504c600a8075098200541f18075036e18dc098958f052615cc10d41b7802a0354082807307c606fc00581a7017e07dc03a8389029233fa0d3c08700ea041406a8015003e13044b08adb075228d203ac073001601d40fb801d002a0a7c002407580d60052016c01d06b2020a005c015034e002c33c848a8017069c00a800b045a130400e820f0aaa041406a8015005a003c12381b700ea09641448f7484b30054016825b14be0964241425b85c22e620dbcf891dba3dcc12c82d5173101d61448faa80af263c4ee814900aa01d2005c0d500e604140d3801512c2020c004801d037e110402c820f07c62fe423781b702621bc42b986bb0e521c0c205800b15b6015c02a839a8437005406a810500e6020c2208bf9041e07ac35d87290e06102c00541b7834e005403980d5020a020c2458679003a0164220846f17f20f8c0df800912c208cc094838906860d040a4831d1e763dbc3a1876f04b5069e31b862f0c7617f4082807301aa00544b080830466002400e81bf068604a41c48341086e496418e8f3b0e8606da094c129080e3d92035c06b0dee2c7a082c105002a01cc0fa867d091618dc31c8ea30c76002406894b304a5041633e80d5002a04140d381bf05660f14245863b0c5e10dc575821b142a04a47b241a78cfa0054b4581a684bf0bc463141a7802a19f427981a6839f0a646af41a7888a005406a8005038a24fc19e801f079e0c5a082c67d0696069c08241c5838a0a7c0e741c59f2a0a647b241a78cfa10dc1a5410580e6035431b862f0c7617e408284452952105c12281a6820b0054043801d037e0f1460a82ab0436041409281b7838a2ee20d3c8c51771008e068802302660cb400f4127a152380c0004073824e0984093867d002a122c31d80d500e5049e226812701aa1142093c01d002a136c0d385f7024e13d46f841a7802a007426d80130c760f8c245867b083206dc92d928c81ab005406a8505089904be00a800507e2358a06ec00917cd035600e942500ca06fcb438087094a03541e282b31829035603296870a720f8c0df801d010e1294a12812f1832035419080dd041e069c12387ac834f01941f18539003a5a1c04381bf284a04bc06a832124b212940048d63005e05ac5dc81a70c9904be03283e32d0e007404384a5284a06fc09786370cf6141c17e95cd0b3e097c1f384410115097e03283bd0a0a112a0d3c065037e085c1f196870a72007404384a500120afc103812f29fa563c0d38679050e405c80f8327202a0ef4190901b0292096e39f8be8840f0a1c810417f8c6e51cc9d984bf07c503461a38345003d02de1e983d1097d02c6068895d135d01ae37b806a8123137c4b1402b80560d8201cc0391f6a1c547cd40398e262d02016cf7f05123e52015c00903ee13f400a968703ea1114388802b0bc2140c27886bb0162020c20b802d0b5216ac01d83e5050a1244103402d8012111420b94a903ea1c4421681f709fa0054b43802b0bc2140c27886bb0162020c8d68519005a30b42f181ef0baa02dc0228091007252c45388154816f175400a84fd2d0e00240418445082e10b48d68519005a096c0078013009e05fc0aa946b0da2231c05b425b8012020c31d822c8217004411640b1ad0e00242ea80b1031e042c4b1850f2966096c14f8d6b0e3235d212dd6871ade27444bb402b801207dc27e80152d0e07d421682c511f613c401586bd0d06140c08b91ad00220084a54851902b617bc23d802c805707d421681f709fa0054b43800911f601fc28c802d058a13c40588445005217542f0825b29f211eca5894b3009e00ac28a896284b718d42a0801484a719f408b42398a8e17f48b44229831e0044ad642058e06005427e857928065a1c39484e70851076e92c82ba82231c148b4811083a713f4b4340e58942102407980e503a6521c29b958883b310ec002408f8c26023a0e2c26f0409039e2b980e680af07bc02b41118dfe04420c0c181002906362b5818c83833fbc00a419b87e20faa0c4c369002905d61148014828f0c1c0324095891a0252098c2c700c904be2798064822f0a0c00a4115874a286c4d680f313bd043e08783eb15fd043e00683f1190904261fb8b1881a3041c06889c681ef0b1426c943281a325746f740c3801a0622059c015096502a60548e1505423822054c299053a3ab2052c4530e450286006899e811f114c27d405d801a017457b4073828e0a7c3284037894e1bb201ac05515a100be0df80090335006638183fc800f02a4b434003994e01545804001805e3054191800700321c84097800302ba15cc7c18001008656dc01a8137083a01641aa82b908ea03dc06a8437038900d600c8c15000e010c19182d7011d00660038001182a3e0c0438197182a0c8c00c82610185000e0038003182a00d40cb9046806b) (ReplayFast.packedGroup 6 0x24227801d052a0d7c029c1b702ae2e6417880148087160492889bb003a001c02d80090326065c02195db00a619ac931808906be153427784f9043e291c0308ecb2692051c0514061875e107a029c01d0086576c0cb81930b0249444dd800700b6016402f960b0126058403086e10a464d240a2805309260d7c20f80150a8a06a4a55405382fa06fa00bc4612605001e00b8015000e021c17c82ed13c1001e00e80170e464b8c37e92cb1bee021c01e8581000e0c848b4801b002601367ec81a4800f007400a87230a161c041fa8669037e30540ab8015003a016456d81450172001c0944017810a1c8c0268053060e00f42c08059037e002496484670cd219ac06381452752005c040c1ff0001005e02c801700120dfc0328311016a034c0668937015e21e4040859f085606ca042c5db0b02007401e80852cca013402981bf00120b7c2278003006a0e4486f404d8e4619ac1e2803d078e014c18380650b02007418880e3009a3bf4b0d84bd2502132c1fa86cc81c7007401e80e323520d548b440e3860e0f1402980650622038c25680d3077a59bc08a801d060e0f1402980650622125c33583c7037e002416f80c706fe21e403c8143039e235c5248220839f3bc47798ef91dea0864165885481c7007418383c500a6019418884970cd60ef4b37803d048606fc00482df018e21e412b81432026093480340538b0206fc00e80090f6e014c1de966f05be031c96481cf022a141c280824b0e46577c071852d10f2095c0a18ef704aa404a125c03d0b02007412595af00365774b4741cf80a60ef4b37800904f905361bd898680a716049648307018a0194029859d27521c8c02c863501961ae40e74053803a01642c084670012113c06392c9060e01940df833910f2050c39186352bba19ac0a2837f2752032c04a8053019a053466e40538946014a14ec3a3072232aa057c1bf07d2050c22d80af27210a6e02a8b128533226c44f429788320f72146c015051a00b6016820a85272b6c02a8be6851b171c44e4285850a0c6200cc4f7037e02b41e28018851711542c140ff9e723fdc14b8ff28147028c07f4187884605bc2ed8186850b0a343ea427f803a125c52691fc84bb16040b78250845706fc15383c5045500d601a87a500aa09fa0e0c015001200fc00e8059038218c412e41c1850a1ccc1449259002a09ec00481bf2c1a00cc0e08d7d21be08d611a8caa80c70efc02c847303de018c9998a4c8513007409983bd27561d1a143c00904f614d2142c01500b206fc004828500fa0a1c3998c1904f61d1c23785430c6614b429a4287837e0a1400a807d01661b4c0df8009139a49640a181c120710a1600a8009007e18c400e805904bb53f435c817a8097012c31a823080d301a416782c921f508860df8009067d07a60df801d03d2001c4724203837e002410182208493108458a8b0129762bba0e8c009001a036c5628755034502b618c82a3015a22c2093c25d049100060e8812720a60c9c12e800085072c8c0068ce084930924735427f960208d4577427b8012003406d89cd2cca2b1a13ccce5162606742548403189109de13b94f711962444151832927c509de14d829d1f3a0c9c189412786820cac093426f837e082c17a86d3008e2caa136cd1d06ce0a343e28382815b02b47c983291f4102b61a183371f19006627b81bf003209b43e0828d015a3eda136c4f7003206fc3e18f3d015b0d0c68e4019837e0a2c1518323223e02b480e85470bfa144488d8d1d28320cac88091690266144402784ed122a058400c83df142a09ae0438306815b0d0c88540a3815a028c472403b80760a1c1458d5e83530efc1e283cb0351098e90884d5068d09868fd8a2a84b749440654259a2ea1d1c33c82c0847f170405d8c0d2be604dc40c8584843700c4187801e840b0ab401a41f78c6a29920f8c23f19d106be01181af003d07be2cd859d247e07c439882c10e89073e2cd8c04839716041be41c9862e007a0e0c1c107460e9c1c78bae838310f45df8395174906de0ff8035806a2ef20c1c8e91e8d015e02b8a0882ef002402b8a2482af015c4e2411580ae282400689a080e70fec27e80152d0e47c42788101119a00ac08a84fd001600540048a15002a3cd41508f30806300c4811406780e60a7c033414f80ae268209fccd11409015e0358057001a1d4c4cd406b8186015e503873900d6015c0a7824080d704144c2405780ae05dc03581ef089101ae0bb8057133e27b44d7806b2c621b944fd8ea30e4645ac22c815708ca19743cf84e9141e204c50e856b090d01ae27e899f144204fc2b081ad002a01ac44185032a8505de02b81bf020a267c00f8a23114e111c02a89fb03f607041ce89c280af015c0bb8057001226bc0f7844c82ef267c4d780551445015e00a816702ee015c9c2899f07e204f40c189fb08262f6451141838292288a02bc177020a005439c8183133e24dc1f895b9082a015a0c1c32300124794510815d2d0e267c03595a882ef04140e581fb00120c8c00a820509fa002cb4380090646005422288fb10b210042128393144225544c841318d061af2082c015020a3b4c2ba813102ee060c0a4801f133e27ec02a8119135e270c1f984130722085c85d84412091060e0988105002a05dc2ba8ed30a1e266c4f48119030605cc38192ef051e)))) (q (q (ReplayFast.packedGroup 6 0x131c005402f860e023402681bf003a1e0413985f508960ca4a4b8085005e4924091850d2755021618381bf02820074183804d0f0206fc1949497078e0f24225808d00b200242b980b503f6099c04282271a36075a05ac5db03d6026a057c01d0012076c01f408d809a258447281bf003a0024183800b0d261a64051806102ba02340b583a917710186026896111ca06fc1ff8061073102b6006812a815705641ef81608147016420d846e81270f7c1374085823e112a030c01d28ea023498b404d809a0054030404d809a0c1a03cca990e5a2aba026c04d1bc2013400e8229010a024c0268079037e00246b18bb9042e0be43268241010e05aa049c04d00161a641e2867d003a01640df8009000613041718c150da202341058a9d0126082c00181bf07d2085c33082f9146a26140238891035a0b42049cadb008e0372046c05901190216026800b0cfa007402c80850d32000c0ae808d86aa15cc12d4085809a0f34005867d010a143c2e3808d0bb611da046c04d003a023404382ab031d02360268085077e112c00e84d900f200240fd8197011a346c5dc408d809a002c1e685c70a1e19f423b4085878a013400e84d900f206fc004815d0dda021c271812880f30f340058059077e1a6412c404d809a13dc03c80850006007402c81bf078a0efc1e5822b04ee057428783550a4615cc370925105cd01e61df808500f2112c091801d010a000c1e5844b011a1bac27b83c5014e06fc0048545043a155c0fd930510de0894149408d879a002409186bd2d0e07ec2698551098a176c45081e281131e3c5c14085837e00741e283cd009a1bb4a7e84f70a1e021413b82a70a4611da042c0a7009a007437683cd07960efc22581230a1e1264b43854508d614fc544404d810a0f140df80fd010a0f140df8c15014e125400e8545010e05742e3804902b20a9404283c5037e049c0264085803a018400a83c5077e06fc22580850a9202b201cc03904bd021609180ee80f3018403c8085002a0f140df87230a2202b2042c015003a012c39140798006018400a83cb078a007402c81bf07ea305407e815d044e1472030c3bf00d6018418380c480c300240bc830700c101be02c8009024101aeb37800680c301840e0801500120efc019803f2d462312030c015000e0efcb37405f8ee232aa003c009061a001c2ae81ec800f0024001800680a701ac514401b82620b12009c361002a004c212800909fa006c00588fa809b008426f848f037216ca00dc01303ea0fec00a850d04c25a1a009c1f502ba006c0268013002a08c400884e509da082c0048053002600541188011117e045a029c01504a611ea026c013002a006c2728043801213f400582c4803707d40ae800901a207d40ae801300124c5c10d4013803600240098015084a0fec27e801f005611340fa820b2d0e28540ae95a91655006e0fb8013802601642fc85fd00b5004e00a83fb03a6002447d4007889e09e454c4003800600740098581000e05cc12892ef0e06010c364805900de0a3c1e283070ca6021c02d88e5043a037a009c007003a000ca64801329d20f1400d8087060e0194a64816d1eb216040e3823d0349006e003801d000653240b6801300363d642c0804d000e007400194c9002653a41e286c900b2014c00a94e50a1a1c0402d88e480a7001c00e8003008600240ff81c68087001c00e800300a63b2c1de858129923d640218009095e017c27781b080a7000c00e81872c91010e0018007003a02340f281c68083113c5b8400394ea000a01ac6b92b61000e0218003010e001c00e833100c200d4020805300f209742ce859f07c101060438009077e077420f80ab130e32ac02080d72976073203cc03500c2019402183310006021c00386d1037e00740048053042a1edc12e80f1067210ac20f86c701560f9c12481ab0b5e134404c8079028621e203cc1bf07d2070c3ca87e300820d3a029c065062100d603080430662000c0298087000e160400e80590012546c15880cf0192034c22e803508aa14540b68135057222fc2e480790c620db420f856d2cc203e4089407988aa021c145845f085603e4255406184d6000a029c0070b02007402c801b08ae021c20f800f29d20024198842b089e261c0208cab2976593c20781cc8087000c0438007011a0c1c0374041853a06fa01ac0090d7e0b7a001c01d0006010c0a88007002a139c02084d714ea00d4029819e808700740038003002a139c020858124a2016436d86e10196051402d8061034a05c402140618a1e005429181bf00c20a040d48545054d018647294970f02146c193819480b711c40054043803a01642c092510082069409c81450a9e001c001801509ce06fc36d82370136016a01ac015003a1d8c2a28035029e0be456d4035841600540df8009008e010c0ea80b90f221dbc0818b3917d245ac5d640038b0249440038307000609148e592bf00dd000e00380090b020104257950f14ea14ac0f6800d000606fc00481ff083e224c11a89868007003408a81bf0012081400180350722424c787826900f228eca5c405b801609da021c105065d01062c09251137614ac00e800700b629d40df804300c219ac02993b124da01040b78265002a112c1df83fe80a729d40048053029a29d40df801508824904138812c80a70024227805280c3) (ReplayFast.packedGroup 6 0xd401492b6806b0d6c2174029800212d40198037010619f431b848b007213f4014811708361d8ca598035010e036201cc001096a00cc041867d0c6e122c01b84b70a46019c69c8963088900de00084b50066020c33e8637091613f400280290336007c0e2818f006a00fc259817b0e321ad47b5403583960b72019c001009212d431b8033006a131c6f0848b1aba19ec29e96870a12087a01ac0010a261214108867d019500ce263820e805f0004222402380020cb40e44007800e1c8a00ec001037900660008004800f0004003829101a20164333866907ea00642b981450136000443180a70a02125200cc001000e0a44068802300320004003829110c6199c33480a708fe02a41fa80d10092007418b83d91512125200ec001004603440d78c2902bd006601e9550800f0004003866908520b14116850b009e0f3c1a840078002006422280068033000433488fb045a142c027831506a1001e3348009045a142c003804f06a1002600088fa800f0004334805908de199c116850b2d02003c02782d301ea000c1ed809d08f60f6418d80cb0d0e16cc43c92cb09e214242f0826300ba0edc0ef81f1000e2f0421c8a98800f00047cb91390552451a001c2c5000300040018065003a1302001c02f0006001c01981251165001e01b80390007002400c80150006068c06d8ce48007006400a8009000e000c0e880350076583425984a924b2159408d403b802a043201ac0190012001c001806c800f006400a8009000e00fc0048019002a001c0e8801d000200bcaef86bd00e21ac44e6960d096612a42588a99015e15940d680f322e5001e01780070a0213e404b4007803200540358007001207f400e8001005e0adc0268059037e53541de827b01ce093c0ae80ff1fd100be00c8015006a036c254802f0073006400a855e806b00bc00c8015000e01ac213802f0032005400381e70dfe000c01a80ad0032005400082b7005e000c00386ff03ce01ac2008733273a1a8401a800903fa00e401d8101041226a201dc019002a00bc00381e7000601ac2008733273a1a8437f803500722da4283850105d61b5c5b340398b7600540df83e9035a56e45378a9301e6088a01ac0090e662c4455c8aef0ae228bc07985670b1100be01b802f081a00ca017c03500320054004803724b2583413d89cd0d7a1ac400082b70072141c280802f19a900e600481ff013e281a01bc009003201b201ac001003a00d4aee800f01bd00d600c8015001200fc000801d006e0bfc01a4037803200540048037007600fc01c80ae8077006400a8009007e000431a801d00b211bc00c8015009a002413d941d077a11cc034960c806f000400c8015042a06fc00483e9006e01f44e682870fce02ca01bc0010c6a007401b947d045d00e6000803728fa18d402c873308de0ef40314037800218d400c8015009a0164004803f00de0ef423995b103de01fc3dc4019800213dc02681bf003a00dc01d803900320a1402586bd003a000427285fb0bf20114b4384eb0d65011609183bd089500e601d8037003a0004276803906a6021c28084a48073000427b85110e4612742fe804f003a13b402681bf001209b4099916902b202ac0a48d63010e058c01c8176807700dc00084f7001200ec288898c807700041778018806f0c1c00084f7009a06fc00e8037093a17f401d826d24b245a201dc001006e0074276835302465b1201bc00109ee01340df8019050a2f2c00e800109ca17f42ec958d078e0c843998a890a7100ce026801d26e22d7c01d8528805f12cc017856519565af45b8402f8012068c109853119921be420781e0800301140008065002a0134004802f000e252c0e083110476048c0c5402f805e016c01b80010382019400a80090065016e017800100ca00540df8009183201ac0e0803f006700cc92c83791189011600080150012016c01f802f0002005402681bf00121ccc02282890a52020202dc02f000200540018007006e080a022c001005e005411081bf182a00749b88b5f0077109c9d586b1036100de00e86ff07f100be000802f0382005400e8009007e4edc0199259081500be00e8001002a001c035800300b206fc00483bd084e07f404580e702b90006000802f009a0c1c04381a6800300bc001804d003a01640048001006e51cc37688e528de054c2e38307010e087422a80d9009a007420d924924b2044424f4037805e01340df8307010e00dc3c088f321aa0f241a0819503d100de183802f0006000402681bf003a002434986990146358c01d80450712018420b805900020c1c017805b02e60abc386844b006e066201dc307010e000c02681bf003a133428684cf149a082c137948b0286081c8064037809a131c01d4001860e1cd430585130bfa00bc001804d0012021c05180010b3e16941e383c10376112c01b8061011a064438d8da0806f000c0df801d0a36126401b8c14811b2584487837117f100062fe802f0006028c76587350a2601340048001077a1b2418f8da1011a239402282330976024a046c0030012358c04381bf011a165c05a84cd149a09fc105826f0286375a05ac04d037e1e043208395283d023602684bf03d1000601780030e6a144c02681bf003a0f9c2208181295600040be817e805f00bc046801d094a47ec280850c805f0c1c046802f010b)) (q (ReplayFast.packedGroup 6 0x492c96bd0071000e00080592b361abc37f80030d56023c22180a480030054000800f00520074023844f00aa01040028037005e03a4932802309de0402002c0010a0e003a000c563003e010c00380270082013c00980250052007400c8047000a5af40008053007a4bbc1cb84dd0dc2199c06580950069001e0038041004f01540234007803e010c02280070f362114081801d005200c40239571000200f4368839f0a02009a018c051005100be02380550075007e003844f003a00bc000807b00624c8c4248057003e58c40228789008e01541c281670041015e3c4807b0752061409e8046806316ec023402f805206340294025804a1d4c4b94023804200040188fc1081e0bdc01740138026008a01bc0a1006d0006000805e80830004020405380020672028c00106f5013e00081b4809b0004258404b8002298a024c0011399011e00080c6808b000443c4043800201e201fc0012c1900ee00081fe8073000465540378002281a01ac00119b900ce0008c4880630004215402f8002312a016c00119a900ae00084a8805300044c3402780020332011c001001a273200ec001007d006e00084b2801700040058b710002006c284802b09fa0044466800f004608fc66980eb24b2328200dc00109e20044005800f003a14240fc8021096200042bd802b09fa0264466801b050633f4075877b181a55f4652401b800200ac27e801b19a9008e00083b0803b142400e402180022dc200ec00100162dc400084f109620004015801109fa0264466800f003a338400d8cd2803b003c23c8011005606b427e8099001603ac24d801d0ef614cc606801b00e2059409b803700e90076000802b09e213f4466800f006a328495a870b00a1006e05d95f308b607ca00ac0010275002e00e801b001600340078b290296267c05e800d195e28d4031830b002a1e143f48af70766009a00ec01b0eaa002a00dc0010036281c0a5801c8037003c00d8caf003b000414d8ce4803700040838c930002006c92c84f116ba038454c8cab0b1612c200dc00104e9005e0008a988017003400b800b1655005e2ee806e802b05a487440138006113a008c0011625003e0008108800f000416f400380b2005c0018007001700344668b288007079cb3287330006001c2b98b26800700040038581119a000c2808201020202c403e8fbc80074e7435080070afa16042ac801f119a496400c800b000633ac6288ced01ca2dd2001c5b700060ba4550400b996a32c436b8cac800f16042b98559119a007c92c800680130004672400780022a646728ce3195616dc17440058002043a001c39f0692186a000c02f001e000c1eb83d50036004c0058417083600240088005041a000400a802115ee358cb638007003a18fc2e48d4306fa1a0c2a9811d0531008600080130016003c0178417083210040048011000a021c00a893700d2008467f8b83155600ec05f801d07da0ed2010c01500020044009800b005e003c20c800900d2105c20d8401000a021c023801d02d602246d081670742141c0608cf4803b1b9400340038026002c00880028037003c0048011005a00542d685af09be015a009c50100010046000812300890026004800f87f60002004c00f00120054017801305ca002c6f08077016e00e418b4009805e004c1728001010e005402d806700120f3c12980910016004401085c702b60c3a009c001010e00540178417003e01ac51a8b070726003c0328015079e00c2007c001002a0024091801c8003004c000803300020054007802e802702140008015005e016c007c3cf0102008c0148009009201b2000c015000218d4116800f002600bc00881170c06091c34182530522106407d829913c20be45cc40018026012c00d8043000215a400882528087012c00d800b000300540008723009a18fc085401b82ea012a009c04b02ea010c025817500260114106801b011607ec001843700161a4c0e54013802a004c2ad80048097012c00a806101b1012e00a84fd2d0e012c27e800b002a5a0428c863f29f208b4008804d822e000a025c015008a13f4b43800b2d02146410581f500e6000c02794b3045a17ec08b402d805a00bc1e78002805b00140058015005e0f3c1e883d3010601fc25d828c803700141ab801501ea5a0400a802f079e00b2002c015000a007c026801900a60a84034804b067a0c9425a91368003000400d408b80020a5a041c00101a90206000821a80cf0004033407f80021ffa03ec00103b101de000848480e7000423d406f80020d32036c00100ed01ae000811880d3000442c4065800220ea031c0010775018600094a880b70004041405780020f92026c00104164ffc026405389820052026c001002a13b4573823902aa08a423d4005809a001400f404d8002013407b82c4800b000400a804d000a0a840298549053e060a029c001002a013400284b500962162026c001002a13b400584d9080a171c71c852f0d8a007c924812e80970cec192829f1e7d0116000844c807732ec55583a11a2500c6000803100520cb201cc029061d00de2bd81a0805700ac01b807300a500de01b88cd027d00de0618056805702840158a06806b333c5008cd316ce330c24d8a90806700044314029800218dc25a8033010634e4033867d091600dc0c4802912c600ba014c0010072) (q (ReplayFast.packedGroup 2 0xb42848037017603b4a248821104e206c3be96670a06003c02585c3255a55d400b4003801600dc002800d00061424004400b800a0034001800909fa00b4278804d005657cc11f88192cce140c02540078002001400685030015001602e801080071774000c00300de006c024801500aa00842b28003007e) (ReplayFast.packedGroup 0 0x2800d0002001c001805309e20134019800d09fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34400 : (runProg 6 (evenMask 217) (s34400,get4 s34400 0) p34400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7192 u92 92),(R u1 Z3 1)⟩,⟨Z828,Z4860,Z828,Z828⟩,⟨Z1572,Z5447,Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z6306,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z165,Z3861,(R Z7362 u16 16),Z165⟩,⟨(R u93 Z1088 93),Z4988,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z6524,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4280 u84 84),Z7584,(R Z350 u87 87)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5128 u78 78),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R Z5835 u62 62) u126 126),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,⟨(R u107 Z3033 107),(R Z6774 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z565,Z4743,Z565,Z565⟩,⟨Z1403,(R (R Z5301 u62 62) u126 126),Z1403,Z1403⟩,⟨(R u107 Z2278 107),Z6102,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3417,Z6962,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,Z7225,(R u65 Z28 65)⟩,⟨Z907,(R (R Z4892 u62 62) u126 126),Z907,Z907⟩,⟨Z1608,Z5494,Z1608,Z1608⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4016,Z7415,(R u1 Z206 1)⟩,⟨(R u24 Z1110 24),(R (R Z5034 u62 62) u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u45 Z1892 45),Z5664,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,Z6570,Z2787,Z2787⟩⟩,⟨⟨(R u104 Z392 104),(R Z4420 u87 87),Z7630,(R u104 Z392 104)⟩,⟨Z1304,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1304,Z1304⟩,⟨Z2197,Z5956,Z2197,Z2197⟩,⟨(R Z3099 u128 128),Z6848,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z613,(R Z4767 u78 78),Z613,Z613⟩,⟨Z1423,(R Z5349 u84 84),Z1423,Z1423⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R Z6999 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7288,(R u65 Z62 65)⟩,⟨Z982,(R (R Z4935 u62 62) u126 126),Z982,Z982⟩,⟨Z1654,(R Z5544 u87 87),Z1654,Z1654⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z268,Z4104,(R Z7450 u92 92),Z268⟩,⟨(R Z1143 u88 88),(R Z5067 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1981 104),(R (R Z5707 u62 62) u126 126),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u49 Z2902 49),Z6674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z475,Z4572,(R Z7738 u92 92),Z475⟩,⟨Z1322,Z5214,Z1322,Z1322⟩,⟨(R u107 Z2228 107),Z5994,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3237,(R Z6907 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R Z693 u16 16),(R Z4796 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6198,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3521,(R Z7060 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7321 u16 16),(R u65 Z115 65)⟩,⟨(R u24 Z1001 24),Z4960,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1755,(R Z5576 u87 87),Z1755,Z1755⟩,⟨(R Z2651 u56 56),Z6438,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z300,(R Z4188 u78 78),Z7513,Z300⟩,⟨Z1161,(R Z5093 u78 78),Z1161,Z1161⟩,⟨(R u104 Z2032 104),Z5776,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2986,Z6722,Z2986,Z2986⟩⟩,⟨⟨(R Z510 u78 78),Z4676,Z7791,(R Z510 u78 78)⟩,⟨Z1352,Z5251,Z1352,Z1352⟩,⟨(R u43 Z2246 43),Z6044,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3324,Z6933,Z3324,Z3324⟩⟩,⟨⟨Z775,(R (R (R Z4824 u62 62) u87 87) u126 126),Z775,Z775⟩,⟨(R u93 Z1515 93),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u104 Z2476 104),(R Z6244 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3564,Z7142,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,Z7198,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4867,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1580,Z5473,Z1580,Z1580⟩,⟨(R u113 Z2514 113),Z6314,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3880,(R Z7368 u16 16),Z176⟩,⟨(R u24 Z1097 24),Z4997,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R Z1859 u40 40),(R (R Z5623 u62 62) u126 126),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2731,(R Z6536 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z354,(R Z4312 u84 84),(R Z7592 u92 92),Z354⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5148 u78 78),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u120 (R u104 Z2095 104) 120),(R (R Z5852 u62 62) u126 126),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,⟨(R u107 Z3042 107),Z6784,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4751 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1410 u92 92),(R (R (R Z5325 u62 62) u84 84) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z6112,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,Z6968,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7241,(R u65 Z32 65)⟩,⟨(R Z930 u84 84),(R (R Z4903 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1617,(R (R Z5501 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u49 Z2530 49),(R Z6362 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4044 u62 62) u126 126),(R Z7434 u92 92),(R u65 Z227 65)⟩,⟨Z1115,Z5046,Z1115,Z1115⟩,⟨(R u109 Z1931 109),Z5669,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2810 u56 56),Z6582,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z406,Z4476,(R Z7693 u92 92),Z406⟩,⟨Z1310,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1310,Z1310⟩,⟨Z2203,Z5964,Z2203,Z2203⟩,⟨(R (R Z3103 u92 92) u128 128),Z6853,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),Z4774,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1427,(R Z5355 u84 84),Z1427,Z1427⟩,⟨(R u109 Z2323 109),Z6158,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,Z7005,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R (R Z7297 u16 16) u92 92),(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R Z4940 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R (R Z5549 u62 62) u87 87) u126 126),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,(R Z4124 u78 78),Z7456,Z276⟩,⟨(R u24 Z1149 24),(R Z5072 u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1986,Z5756,Z1986,Z1986⟩,⟨(R u113 Z2928 113),Z6682,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z485,Z4588,(R Z7749 u92 92),Z485⟩,⟨Z1326,Z5221,Z1326,Z1326⟩,⟨(R u107 Z2233 107),Z6010,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3261 u128 128),Z6915,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z697 u16 16),Z4801,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5385 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6208,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3545,Z7073,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7325 u16 16),(R u65 Z126 65)⟩,⟨Z1005,Z4965,Z1005,Z1005⟩,⟨Z1774,(R (R (R Z5584 u62 62) u87 87) u126 126),Z1774,Z1774⟩,⟨(R u120 Z2665 120),(R Z6494 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z308,(R Z4200 u87 87),(R Z7529 u92 92),Z308⟩,⟨Z1166,(R Z5099 u78 78),Z1166,Z1166⟩,⟨(R u104 Z2077 104),(R (R Z5788 u62 62) u126 126),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R Z2993 u126 126),(R Z6732 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4703 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1356 u92 92),Z5270,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6061 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3339,Z6938,Z3339,Z3339⟩⟩,⟨⟨Z810,Z4833,Z810,Z810⟩,⟨Z1519,(R Z5411 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2491 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3572,(R Z7175 u16 16),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,Z7206,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4875,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1590,Z5481,Z1590,Z1590⟩,⟨(R u113 Z2518 113),Z6330,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3890,Z7400,Z189⟩,⟨Z1102,Z5013,Z1102,Z1102⟩,⟨(R u104 Z1870 104),Z5637,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6550 u92 92),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4375 u87 87),Z7598,(R (R Z375 u16 16) u40 40)⟩,⟨Z1278,(R Z5152 u78 78),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5862 u62 62) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3052,Z6797,Z3052,Z3052⟩⟩,⟨⟨Z592,(R Z4756 u78 78),Z592,Z592⟩,⟨Z1415,(R (R Z5332 u84 84) u87 87),Z1415,Z1415⟩,⟨(R u45 Z2310 45),Z6120,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3451,Z6988,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R Z7249 u92 92),(R u1 Z38 1)⟩,⟨Z934,(R Z4913 u78 78),Z934,Z934⟩,⟨(R u64 Z1629 64),(R Z5513 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2550 113),Z6370,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4060 u84 84),Z7439,(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5057 u78 78) u84 84),Z1129,Z1129⟩,⟨Z1962,(R (R Z5685 u62 62) u126 126),Z1962,Z1962⟩,⟨(R u120 Z2821 120),Z6590,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4496,Z7713,(R u65 Z437 65)⟩,⟨Z1314,(R Z5196 u84 84),Z1314,Z1314⟩,⟨(R u43 Z2212 43),Z5972,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3145 109),Z6892,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4783,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1431,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1431,Z1431⟩,⟨(R u109 Z2327 109),Z6174,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3496,Z7018,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7303 u16 16),(R u65 Z70 65)⟩,⟨Z992,(R Z4945 u84 84),Z992,Z992⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2604 113),Z6416,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,(R Z4152 u78 78),Z7464,Z286⟩,⟨(R u24 Z1153 24),(R (R Z5078 u78 78) u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1994,Z5762,Z1994,Z1994⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨Z499,(R (R Z4616 u62 62) u126 126),Z7771,Z499⟩,⟨Z1338,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1338,Z1338⟩,⟨(R u107 Z2238 107),Z6018,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3271 64),(R (R Z6922 u16 16) u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4811 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1504 93),(R Z5392 u84 84),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6220,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3550,Z7098,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3820,(R Z7330 u16 16),Z141⟩,⟨Z1009,(R Z4970 u87 87),Z1009,Z1009⟩,⟨Z1779,Z5591,Z1779,Z1779⟩,⟨(R u49 Z2682 49),Z6502,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,Z4220,Z7535,Z318⟩,⟨(R u24 Z1204 24),(R (R Z5107 u78 78) u87 87),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u120 (R u104 Z2083 104) 120),(R (R Z5805 u62 62) u126 126),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨(R Z2997 u126 126),Z6749,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4726,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1361,(R (R Z5275 u62 62) u126 126),Z1361,Z1361⟩,⟨(R u107 Z2270 107),Z6068,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3372,Z6944,Z3372,Z3372⟩⟩,⟨⟨Z820,Z4839,Z820,Z820⟩,⟨Z1536,(R Z5424 u87 87),Z1536,Z1536⟩,⟨(R u49 Z2499 49),(R Z6276 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3585,(R Z7180 u16 16),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7218,(R u65 Z24 65)⟩,⟨Z898,Z4882,Z898,Z898⟩,⟨(R u93 Z1601 93),Z5487,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2522,Z6338,Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),(R Z3988 u84 84),Z7409,(R Z193 u84 84)⟩,⟨(R u24 Z1106 24),(R (R Z5019 u62 62) u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1879,(R (R Z5645 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u120 Z2772 120),(R Z6558 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z384,(R Z4392 u87 87),Z7608,Z384⟩,⟨(R u93 Z1286 93),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,(R (R Z5872 u62 62) u126 126),Z2175,Z2175⟩,⟨(R u64 Z3070 64),Z6810,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z604,(R Z4761 u78 78),Z604,Z604⟩,⟨Z1419,(R (R (R (R Z5338 u62 62) u84 84) u87 87) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R Z6132 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,(R Z6994 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R Z7255 u92 92),(R u1 Z42 1)⟩,⟨Z957,Z4924,Z957,Z957⟩,⟨(R u24 Z1636 24),(R Z5520 u87 87),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2554 113),Z6384,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z4084,(R Z7444 u92 92),Z261⟩,⟨Z1139,(R Z5063 u78 78),Z1139,Z1139⟩,⟨(R u104 Z1973 104),Z5697,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6638,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z463,Z4556,(R Z7733 u92 92),Z463⟩,⟨Z1318,(R Z5203 u84 84),Z1318,Z1318⟩,⟨(R u43 Z2224 43),Z5980,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,(R Z6901 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4791 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1437,(R Z5375 u84 84),Z1437,Z1437⟩,⟨(R u45 Z2331 45),Z6184,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R Z7054 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R (R Z7310 u16 16) u92 92),(R u1 Z89 1)⟩,⟨Z997,(R (R (R Z4950 u62 62) u84 84) u126 126),Z997,Z997⟩,⟨Z1731,(R Z5567 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2617 113),Z6430,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,(R Z4168 u78 78),Z7492,Z296⟩,⟨(R u24 Z1157 24),(R (R Z5085 u78 78) u84 84),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R Z2020 u40 40),Z5769,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2972 u62 62),(R Z6715 u16 16),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z506 u78 78),Z4645,Z7778,(R Z506 u78 78)⟩,⟨Z1342,(R (R Z5245 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2242,Z6032,Z2242,Z2242⟩,⟨Z3317,(R Z6927 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4817 u87 87),Z758,Z758⟩,⟨(R u93 Z1509 93),(R Z5400 u84 84),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3557,(R Z7133 u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z160,Z3842,(R (R Z7354 u16 16) u92 92),Z160⟩,⟨Z1065,Z4982,Z1065,Z1065⟩,⟨(R u43 Z1789 43),Z5597,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2708 113),Z6516,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z335,(R (R Z4248 u62 62) u126 126),Z7561,Z335⟩,⟨(R u24 Z1213 24),(R Z5115 u78 78),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R Z5821 u62 62) u126 126),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨(R u43 Z3009 43),Z6760,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4735 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1383,(R (R Z5290 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u107 Z2274 107),Z6086,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3380,Z6954,Z3380,Z3380⟩⟩,⟨⟨(R Z824 u78 78),Z4846,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u93 Z1547 93),Z5437,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2506 113),Z6294,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3602,(R Z7186 u16 16),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7193,(R u1 Z4 1)⟩,⟨(R Z829 u78 78),Z4861,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1577,Z5448,Z1577,Z1577⟩,⟨(R u113 Z2511 113),Z6308,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z166,Z3866,(R Z7365 u16 16),Z166⟩,⟨(R Z1091 u87 87),(R (R Z4989 u62 62) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1841,Z5614,Z1841,Z1841⟩,⟨(R u113 Z2720 113),Z6526,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4296 u84 84),Z7586,(R Z351 u87 87)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z5130 u78 78),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R (R Z5837 u62 62) u126 126),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u107 Z3035 107),Z6779,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z579,Z4745,Z579,Z579⟩,⟨(R Z1407 u92 92),(R (R Z5305 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2298 45),Z6104,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3420,Z6963,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7238 u92 92),(R u65 Z29 65)⟩,⟨Z908,(R (R Z4896 u62 62) u126 126),Z908,Z908⟩,⟨(R u93 Z1610 93),Z5496,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2527 49),Z6352,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4020,Z7418,(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),(R (R Z5040 u62 62) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1924 109),Z5665,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2801,Z6572,Z2801,Z2801⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4462 u62 62) u126 126),(R Z7688 u92 92),(R u104 Z394 104)⟩,⟨Z1307,(R Z5180 u78 78),Z1307,Z1307⟩,⟨Z2200,Z5958,Z2200,Z2200⟩,⟨(R (R Z3100 u92 92) u128 128),Z6849,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4768 u84 84),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1424,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1424,Z1424⟩,⟨(R u109 Z2320 109),Z6152,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,Z7001,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7293 u16 16),(R u65 Z63 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4936,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5545 u87 87),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨Z2575,Z6394,Z2575,Z2575⟩⟩,⟨⟨Z270,(R (R Z4114 u62 62) u126 126),(R Z7451 u92 92),Z270⟩,⟨(R Z1144 u88 88),(R Z5068 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1982 104),Z5753,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u49 Z2911 49),Z6676,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z478,(R (R Z4582 u62 62) u126 126),(R Z7739 u92 92),Z478⟩,⟨Z1323,Z5215,Z1323,Z1323⟩,⟨(R u107 Z2229 107),Z5996,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3252,Z6908,Z3252,Z3252⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4797 u62 62) u84 84) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5381 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6200,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3522,(R Z7061 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R (R Z7322 u16 16) u92 92),(R u65 Z116 65)⟩,⟨(R u24 Z1002 24),Z4961,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1756,(R Z5578 u87 87),Z1756,Z1756⟩,⟨(R Z2653 u56 56),Z6440,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z302,(R Z4189 u84 84),(R Z7522 u92 92),Z302⟩,⟨Z1163,(R Z5094 u78 78),Z1163,Z1163⟩,⟨Z2035,(R (R Z5777 u62 62) u126 126),Z2035,Z2035⟩,⟨Z2987,Z6723,Z2987,Z2987⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4688 u62 62) u126 126),Z7792,(R Z511 u78 78)⟩,⟨Z1353,(R (R Z5256 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u43 Z2247 43),Z6048,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,Z6935,Z3325,Z3325⟩⟩,⟨⟨Z776,(R Z4825 u87 87),Z776,Z776⟩,⟨(R u93 Z1516 93),(R Z5407 u84 84),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u104 Z2479 104),(R Z6250 u16 16),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3566,Z7150,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z7199,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4868,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1581,Z5474,Z1581,Z1581⟩,⟨(R u113 Z2515 113),Z6316,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3881,(R Z7373 u16 16),Z178⟩,⟨(R u24 Z1098 24),Z4999,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1862 u40 40),(R (R Z5630 u62 62) u126 126),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2734,(R Z6538 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4362 u62 62) u126 126),(R Z7593 u92 92),(R u24 Z356 24)⟩,⟨Z1254,(R Z5149 u78 78),Z1254,Z1254⟩,⟨(R u104 Z2097 104),Z5854,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u107 Z3044 107),Z6788,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z589,(R (R Z4752 u78 78) u84 84),Z589,Z589⟩,⟨(R Z1411 u92 92),(R (R Z5328 u84 84) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3436,Z6969,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7244,(R u65 Z34 65)⟩,⟨(R Z931 u84 84),(R (R Z4905 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1623 u87 87),(R (R Z5506 u62 62) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2531 49),(R Z6364 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4048,Z7435,(R u65 Z231 65)⟩,⟨Z1126,(R (R Z5049 u62 62) u126 126),Z1126,Z1126⟩,⟨Z1939,(R (R Z5670 u62 62) u126 126),Z1939,Z1939⟩,⟨(R u120 Z2815 120),Z6584,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4480,(R Z7695 u92 92),(R u1 Z414 1)⟩,⟨Z1311,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1311,Z1311⟩,⟨Z2204,(R Z5966 u16 16),Z2204,Z2204⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6885 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z618,Z4779,Z618,Z618⟩,⟨Z1428,(R Z5357 u84 84),Z1428,Z1428⟩,⟨(R u109 Z2324 109),Z6160,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7298 u16 16),(R u65 Z67 65)⟩,⟨(R Z988 u87 87),(R Z4942 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5550 u87 87),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2591 49),(R Z6410 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,(R (R Z4136 u78 78) u87 87),Z7457,Z277⟩,⟨(R u24 Z1150 24),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1987,Z5758,Z1987,Z1987⟩,⟨(R u113 Z2934 113),Z6684,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,Z4592,(R Z7760 u92 92),Z488⟩,⟨Z1327,(R Z5225 u87 87),Z1327,Z1327⟩,⟨(R u107 Z2234 107),Z6012,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3262 u128 128),(R Z6917 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z724,Z4805,Z724,Z724⟩,⟨(R u93 Z1500 93),(R Z5387 u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨Z2382,Z6214,Z2382,Z2382⟩,⟨Z3546,Z7086,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R Z7327 u16 16),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),(R Z4966 u87 87),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1775,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1775,Z1775⟩,⟨(R u120 Z2671 120),(R Z6496 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z309,Z4206,Z7531,Z309⟩,⟨Z1167,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1167,Z1167⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R Z5794 u62 62) u126 126),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R Z2994 u126 126),(R Z6738 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4704 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1357 u92 92),Z5271,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6062 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3353,Z6941,Z3353,Z3353⟩⟩,⟨⟨Z811,Z4835,Z811,Z811⟩,⟨Z1530,(R (R (R Z5415 u62 62) u84 84) u126 126),Z1530,Z1530⟩,⟨(R u49 Z2492 49),(R Z6258 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3575,(R Z7177 u16 16),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,Z7208,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4878,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,Z5482,Z1591,Z1591⟩,⟨(R u113 Z2519 113),Z6332,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3976,(R Z7401 u92 92),(R Z190 u84 84)⟩,⟨Z1103,Z5014,Z1103,Z1103⟩,⟨Z1873,Z5640,Z1873,Z1873⟩,⟨(R u120 Z2763 120),(R Z6552 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z380,(R Z4376 u87 87),Z7601,Z380⟩,⟨(R Z1279 u29 29),(R (R (R Z5155 u62 62) u78 78) u126 126),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5866 u62 62) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z3063 64),Z6798,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z593,(R Z4758 u78 78),Z593,Z593⟩,⟨Z1416,(R (R Z5333 u84 84) u87 87),Z1416,Z1416⟩,⟨(R u45 Z2311 45),Z6126,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3452,Z6990,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z7250 u92 92),(R u1 Z39 1)⟩,⟨Z936,(R Z4915 u78 78),Z936,Z936⟩,⟨(R u24 Z1630 24),(R Z5514 u87 87),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2551 113),Z6372,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,(R Z4068 u87 87),Z7440,Z244⟩,⟨Z1130,(R (R Z5059 u78 78) u87 87),Z1130,Z1130⟩,⟨(R Z1964 u40 40),Z5690,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2839 u87 87),Z6592,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4503,Z7724,(R u65 Z440 65)⟩,⟨Z1315,(R Z5198 u84 84),Z1315,Z1315⟩,⟨(R u43 Z2214 43),Z5974,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6896,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4785 u84 84) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1432,(R Z5362 u84 84),Z1432,Z1432⟩,⟨(R u109 Z2328 109),Z6178,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,Z7019,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7305 u16 16),(R u65 Z71 65)⟩,⟨(R u24 Z994 24),(R Z4946 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5561 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z6418,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,(R Z4156 u78 78),Z7481,Z289⟩,⟨(R u24 Z1154 24),(R (R Z5080 u78 78) u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1996,Z5765,Z1996,Z1996⟩,⟨Z2962,Z6696,Z2962,Z2962⟩⟩,⟨⟨Z500,Z4620,Z7772,Z500⟩,⟨Z1339,Z5235,Z1339,Z1339⟩,⟨(R u107 Z2239 107),Z6020,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3274 64),(R Z6923 u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4812,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1505 93),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6222,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3551,Z7126,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z149,Z3823,(R (R Z7343 u16 16) u92 92),Z149⟩,⟨Z1042,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1042,Z1042⟩,⟨Z1780,Z5593,Z1780,Z1780⟩,⟨(R u49 Z2688 49),Z6506,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z320,Z4224,Z7536,Z320⟩,⟨(R u24 Z1206 24),(R (R Z5108 u78 78) u87 87),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z2084 104),(R (R Z5809 u62 62) u126 126),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R Z2998 u126 126),Z6751,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4730 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1362,Z5276,Z1362,Z1362⟩,⟨(R u107 Z2271 107),Z6076,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3373,Z6946,Z3373,Z3373⟩⟩,⟨⟨Z821,Z4840,Z821,Z821⟩,⟨(R Z1540 u29 29),(R (R (R Z5429 u62 62) u87 87) u126 126),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u49 Z2500 49),(R Z6280 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3598,(R Z7181 u16 16),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7219,(R u65 Z25 65)⟩,⟨Z904,Z4886,Z904,Z904⟩,⟨(R u93 Z1602 93),Z5488,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2523 49),Z6340,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,(R Z3996 u87 87),Z7412,Z194⟩,⟨(R u24 Z1107 24),Z5023,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1880 104),(R (R Z5650 u62 62) u126 126),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u120 Z2773 120),(R Z6560 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4404 u87 87),Z7623,(R u104 Z386 104)⟩,⟨(R u93 Z1287 93),(R Z5165 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,Z5918,Z2176,Z2176⟩,⟨(R u64 Z3071 64),Z6837,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z606,(R Z4763 u78 78),Z606,Z606⟩,⟨Z1420,(R (R Z5339 u84 84) u87 87),Z1420,Z1420⟩,⟨(R u109 Z2315 109),Z6134,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z6996 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,Z7258,(R u1 Z43 1)⟩,⟨Z958,Z4925,Z958,Z958⟩,⟨(R u64 Z1638 64),(R Z5527 u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2555 113),Z6386,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z4088,(R Z7445 u92 92),Z262⟩,⟨Z1140,(R Z5064 u78 78),Z1140,Z1140⟩,⟨Z1975,(R (R Z5700 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6640,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z466,Z4560,(R Z7734 u92 92),Z466⟩,⟨Z1319,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1319,Z1319⟩,⟨(R u43 Z2225 43),Z5986,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3213 64),Z6902,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4792 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1439,(R Z5376 u84 84),Z1439,Z1439⟩,⟨(R u45 Z2333 45),Z6190,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3506,(R Z7057 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7311 u16 16),(R u1 Z91 1)⟩,⟨Z998,(R Z4951 u84 84),Z998,Z998⟩,⟨Z1742,(R Z5569 u87 87),Z1742,Z1742⟩,⟨Z2626,Z6432,Z2626,Z2626⟩⟩,⟨⟨(R Z297 u78 78),(R Z4172 u78 78),Z7496,(R Z297 u78 78)⟩,⟨(R u24 Z1158 24),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2021 u40 40),Z5771,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2975,Z6716,Z2975,Z2975⟩⟩,⟨⟨(R Z507 u78 78),Z4647,Z7779,(R Z507 u78 78)⟩,⟨Z1343,Z5246,Z1343,Z1343⟩,⟨(R u43 Z2243 43),Z6036,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,(R Z6928 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z772,(R Z4818 u87 87),Z772,Z772⟩,⟨(R u93 Z1510 93),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6238 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3559,Z7138,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z161,Z3845,(R (R Z7357 u16 16) u92 92),Z161⟩,⟨(R Z1067 u29 29),Z4983,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1807,Z5608,Z1807,Z1807⟩,⟨(R u113 Z2712 113),Z6518,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4252,Z7564,(R Z347 u87 87)⟩,⟨(R u24 Z1215 24),(R Z5117 u78 78),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 Z2088 104),Z5822,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u43 Z3018 43),(R Z6764 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4736,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1384,Z5293,Z1384,Z1384⟩,⟨(R u107 Z2275 107),Z6088,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3392,Z6956,Z3392,Z3392⟩⟩,⟨⟨(R Z825 u78 78),(R (R Z4847 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u93 Z1550 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2507 113),Z6296,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3603,Z7188,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7194,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4865,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,(R (R Z5452 u62 62) u126 126),Z1578,Z1578⟩,⟨(R u113 Z2512 113),(R Z6310 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z167,Z3868,(R Z7366 u16 16),Z167⟩,⟨Z1095,Z4992,Z1095,Z1095⟩,⟨Z1853,(R (R Z5615 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2725 113),Z6528,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z7588 u92 92),(R Z352 u87 87)⟩,⟨(R (R u24 Z1225 24) u56 56),(R Z5132 u78 78),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨(R u104 Z2093 104),(R (R Z5841 u62 62) u126 126),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u107 Z3037 107),Z6782,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4749 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1408 u92 92),(R (R Z5310 u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),(R Z6108 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,Z6964,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7239,(R u65 Z30 65)⟩,⟨Z926,Z4897,Z926,Z926⟩,⟨(R u93 Z1611 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2528 49),Z6358,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4032,Z7419,(R u65 Z225 65)⟩,⟨Z1112,Z5041,Z1112,Z1112⟩,⟨(R u109 Z1925 109),Z5666,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2807,Z6574,Z2807,Z2807⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4464 u62 62) u126 126),(R Z7689 u92 92),(R u104 Z397 104)⟩,⟨Z1308,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1308,Z1308⟩,⟨Z2201,Z5960,Z2201,Z2201⟩,⟨(R (R Z3101 u92 92) u128 128),Z6851,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4770 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1425,(R Z5353 u84 84),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,Z7002,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7294 u16 16),(R u65 Z64 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4938 u84 84) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5546 u87 87),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6396,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z272,(R (R Z4116 u62 62) u126 126),Z7453,Z272⟩,⟨(R Z1145 u88 88),(R Z5070 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1984 104),Z5754,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u113 Z2921 113),Z6678,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z480,(R (R Z4584 u62 62) u126 126),(R Z7741 u92 92),Z480⟩,⟨Z1324,Z5219,Z1324,Z1324⟩,⟨(R u107 Z2230 107),Z5998,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3258 u128 128),Z6910,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4798 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5382 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6202,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3524,(R Z7065 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R Z7323 u16 16),(R u65 Z117 65)⟩,⟨Z1003,Z4963,Z1003,Z1003⟩,⟨Z1768,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1768,Z1768⟩,⟨(R Z2654 u56 56),Z6442,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z304,(R Z4190 u84 84),(R Z7523 u92 92),Z304⟩,⟨Z1164,(R Z5095 u78 78),Z1164,Z1164⟩,⟨Z2038,(R (R Z5781 u62 62) u126 126),Z2038,Z2038⟩,⟨Z2988,Z6724,Z2988,Z2988⟩⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨(R Z1354 u92 92),Z5268,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2248 43),Z6050,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3327,(R Z6936 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z808,Z4828,Z808,Z808⟩,⟨(R u93 Z1517 93),(R Z5409 u84 84),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2484 u128 128),(R Z6252 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3569,Z7167,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7200,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4870,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,Z5478,Z1582,Z1582⟩,⟨(R u113 Z2516 113),Z6318,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3884,(R Z7374 u16 16),Z185⟩,⟨(R u24 Z1099 24),(R (R Z5000 u62 62) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1863 u40 40),Z5631,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6540 u92 92),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4364 u62 62) u126 126),(R Z7595 u92 92),(R u24 Z359 24)⟩,⟨(R Z1275 u29 29),(R Z5150 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5855 u62 62) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3045 107),Z6793,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4753 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1412,(R (R Z5330 u84 84) u87 87),Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z6116,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3437,(R Z6982 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7246,Z35⟩,⟨(R Z932 u84 84),(R Z4906 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1625,(R (R Z5508 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z6366,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u78 78),Z7436,(R u65 Z232 65)⟩,⟨Z1127,(R (R Z5054 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1943,(R (R Z5678 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u120 Z2816 120),Z6586,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u1 Z423 1),Z4484,Z7703,(R u1 Z423 1)⟩,⟨Z1312,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1312,Z1312⟩,⟨Z2205,(R Z5968 u16 16),Z2205,Z2205⟩,⟨(R u45 Z3119 45),Z6887,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4781,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1429,(R Z5358 u84 84),Z1429,Z1429⟩,⟨(R u109 Z2325 109),Z6164,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3493,Z7007,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7299 u16 16),(R u65 Z68 65)⟩,⟨(R u24 Z990 24),(R Z4943 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5552 u87 87),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R Z6412 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,(R Z4142 u78 78),Z7458,Z283⟩,⟨(R u24 Z1151 24),(R (R Z5075 u78 78) u84 84),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1988,(R (R Z5759 u62 62) u126 126),Z1988,Z1988⟩,⟨(R u113 Z2937 113),Z6690,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z489,Z4600,(R Z7761 u92 92),Z489⟩,⟨Z1330,(R Z5229 u87 87),Z1330,Z1330⟩,⟨(R u107 Z2236 107),Z6014,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3263,(R Z6919 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R Z746 u16 16),Z4806,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1501 93),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6216,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3547,Z7087,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7328 u16 16),(R u65 Z128 65)⟩,⟨(R u24 Z1007 24),(R Z4967 u87 87),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1777,Z5588,Z1777,Z1777⟩,⟨(R Z2678 u84 84),Z6498,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z310,Z4208,Z7532,Z310⟩,⟨(R u24 Z1202 24),(R Z5101 u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z2080 104),(R (R Z5800 u62 62) u126 126),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2995 u126 126),Z6739,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z4708,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1359 u92 92),Z5272,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2252 43),(R Z6064 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3357,Z6942,Z3357,Z3357⟩⟩,⟨⟨Z812,(R (R Z4836 u62 62) u126 126),Z812,Z812⟩,⟨Z1531,(R Z5416 u84 84),Z1531,Z1531⟩,⟨(R u49 Z2495 49),(R Z6260 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,(R (R Z7178 u16 16) u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7216,(R u65 Z22 65)⟩,⟨Z883,Z4880,Z883,Z883⟩,⟨Z1592,Z5485,Z1592,Z1592⟩,⟨(R u113 Z2520 113),Z6334,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z191 u84 84),(R Z3980 u78 78),Z7402,(R Z191 u84 84)⟩,⟨Z1104,Z5015,Z1104,Z1104⟩,⟨(R u104 Z1875 104),(R (R Z5641 u62 62) u126 126),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u120 Z2764 120),(R Z6554 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z381,(R Z4384 u87 87),Z7602,Z381⟩,⟨(R u93 Z1281 93),(R Z5156 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5867,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z3065 64),Z6801,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z596,(R Z4759 u78 78),Z596,Z596⟩,⟨Z1417,(R (R Z5334 u84 84) u87 87),Z1417,Z1417⟩,⟨(R u45 Z2312 45),Z6128,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3454,(R Z6992 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7253 u92 92),(R u1 Z40 1)⟩,⟨Z941,(R (R (R Z4919 u62 62) u78 78) u126 126),Z941,Z941⟩,⟨(R u64 Z1632 64),(R Z5518 u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2552 113),Z6374,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z4074,Z7441,Z247⟩,⟨Z1131,(R Z5060 u78 78),Z1131,Z1131⟩,⟨(R Z1965 u40 40),(R (R Z5691 u62 62) u126 126),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2867 120),Z6594,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R (R Z4508 u62 62) u126 126),Z7725,Z455⟩,⟨Z1316,(R Z5201 u84 84),Z1316,Z1316⟩,⟨(R u43 Z2216 43),Z5976,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6897,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4787 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1433,(R Z5373 u84 84),Z1433,Z1433⟩,⟨Z2329,Z6180,Z2329,Z2329⟩,⟨Z3500,Z7029,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3767,(R Z7307 u16 16),Z87⟩,⟨(R u24 Z995 24),(R Z4947 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),Z6422,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4160 u78 78),Z7484,(R Z294 u78 78)⟩,⟨(R u24 Z1155 24),(R (R Z5081 u78 78) u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2017 u40 40),(R (R Z5766 u62 62) u126 126),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R Z2968 u62 62),Z6702,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z501,Z4628,Z7773,Z501⟩,⟨Z1340,Z5237,Z1340,Z1340⟩,⟨(R u107 Z2240 107),Z6022,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3283 64),(R Z6924 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z750,(R Z4814 u87 87),Z750,Z750⟩,⟨(R u93 Z1506 93),(R Z5397 u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6226,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3553,(R Z7128 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3825,(R Z7351 u16 16),Z158⟩,⟨(R Z1063 u29 29),Z4979,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1781,Z5595,Z1781,Z1781⟩,⟨(R u49 Z2693 49),Z6508,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z328,Z4232,Z7537,Z328⟩,⟨(R u24 Z1207 24),(R (R Z5109 u78 78) u87 87),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R Z5814 u62 62) u126 126),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,⟨Z2999,Z6756,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4732 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1365,(R (R Z5283 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u107 Z2272 107),Z6082,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨Z822,Z4841,Z822,Z822⟩,⟨(R (R Z1541 u29 29) u62 62),Z5435,(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨(R u49 Z2502 49),(R Z6282 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3599,(R Z7183 u16 16),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,Z7223,(R u65 Z26 65)⟩,⟨Z905,(R (R Z4887 u62 62) u126 126),Z905,Z905⟩,⟨Z1604,Z5491,Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z6342,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4004,(R Z7413 u92 92),(R u1 Z195 1)⟩,⟨(R u24 Z1108 24),Z5024,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1882 104),(R (R Z5652 u62 62) u126 126),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u120 Z2776 120),(R Z6562 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u104 Z388 104),(R (R (R Z4414 u62 62) u87 87) u126 126),Z7624,(R u104 Z388 104)⟩,⟨(R u93 Z1292 93),(R Z5169 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,Z5953,Z2177,Z2177⟩,⟨Z3080,(R Z6839 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z609,(R Z4765 u78 78),Z609,Z609⟩,⟨Z1421,(R Z5346 u84 84),Z1421,Z1421⟩,⟨(R u109 Z2316 109),Z6136,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R Z6997 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7261,(R u1 Z44 1)⟩,⟨Z959,Z4927,Z959,Z959⟩,⟨(R u64 (R u24 Z1640 24) 64),(R Z5529 u87 87),(R u64 (R u24 Z1640 24) 64),(R u64 (R u24 Z1640 24) 64)⟩,⟨(R u113 Z2556 113),Z6388,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z4092,(R Z7448 u92 92),Z263⟩,⟨Z1141,(R Z5065 u78 78),Z1141,Z1141⟩,⟨Z1976,Z5701,Z1976,Z1976⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6642,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z471,Z4566,(R Z7736 u92 92),Z471⟩,⟨Z1320,(R Z5207 u84 84),Z1320,Z1320⟩,⟨(R u107 Z2226 107),(R Z5990 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3218 64),Z6904,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z688,(R Z4793 u84 84),Z688,Z688⟩,⟨(R u93 Z1493 93),(R Z5377 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R Z6194 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3517,(R (R Z7058 u16 16) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z7312 u16 16),(R u1 Z100 1)⟩,⟨Z999,Z4958,Z999,Z999⟩,⟨Z1749,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1749,Z1749⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4182 u62 62) u78 78) u126 126),Z7499,(R Z298 u78 78)⟩,⟨Z1159,(R (R Z5088 u78 78) u87 87),Z1159,Z1159⟩,⟨Z2022,(R (R Z5772 u62 62) u126 126),Z2022,Z2022⟩,⟨Z2976,Z6718,Z2976,Z2976⟩⟩,⟨⟨(R Z508 u78 78),Z4648,Z7787,(R Z508 u78 78)⟩,⟨Z1350,Z5249,Z1350,Z1350⟩,⟨(R u43 Z2244 43),(R Z6040 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3321,(R Z6929 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z773,(R Z4821 u87 87),Z773,Z773⟩,⟨(R u93 Z1513 93),(R Z5402 u84 84),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2435,(R Z6240 u16 16),Z2435,Z2435⟩,⟨Z3560,Z7140,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z162,Z3847,(R (R Z7358 u16 16) u92 92),Z162⟩,⟨(R u93 Z1076 93),Z4984,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z1818 107),Z5609,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),Z6520,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z348,(R (R Z4260 u84 84) u87 87),(R Z7578 u92 92),Z348⟩,⟨(R u24 Z1218 24),(R Z5119 u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u120 (R u104 Z2089 104) 120),(R (R Z5826 u62 62) u126 126),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨(R u107 Z3028 107),(R Z6766 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4737 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1385,Z5295,Z1385,Z1385⟩,⟨(R u107 Z2276 107),Z6092,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3399,Z6960,Z3399,Z3399⟩⟩,⟨⟨(R Z826 u78 78),Z4848,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1556,Z5445,Z1556,Z1556⟩,⟨(R u113 Z2508 113),Z6298,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7189,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7195,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4866 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,(R (R Z5471 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u113 Z2513 113),(R Z6312 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z172,Z3875,(R Z7367 u16 16),Z172⟩,⟨(R u24 Z1096 24),Z4995,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1858 u40 40),Z5617,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2726 113),(R Z6534 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z7590 u92 92),Z353⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R (R Z5136 u62 62) u78 78) u126 126),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (R Z5850 u62 62) u126 126),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,⟨(R u107 Z3041 107),(R Z6783 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4750,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5312 u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),Z6110,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,Z6967,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,Z7240,(R u65 Z31 65)⟩,⟨Z927,(R (R Z4901 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1614 93),Z5498,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2529 49),Z6360,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4042 u62 62) u126 126),Z7421,(R u65 Z226 65)⟩,⟨Z1114,(R (R Z5045 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u109 Z1930 109),Z5667,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2809 u56 56),Z6576,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z400 u88 88),Z4468,(R Z7692 u92 92),(R Z400 u88 88)⟩,⟨Z1309,(R Z5182 u78 78),Z1309,Z1309⟩,⟨Z2202,Z5962,Z2202,Z2202⟩,⟨(R Z3102 u92 92),Z6852,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z616 u92 92),Z4772,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1426,(R Z5354 u84 84),Z1426,Z1426⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,Z7004,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7296 u16 16),(R u65 Z65 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4939 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5548 u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2579 49),Z6406,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,Z4120,Z7454,Z273⟩,⟨(R Z1147 u88 88),(R (R (R Z5071 u62 62) u78 78) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1985 104),Z5755,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u113 Z2924 113),Z6680,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z483,Z4586,(R Z7744 u92 92),Z483⟩,⟨Z1325,(R (R Z5220 u62 62) u126 126),Z1325,Z1325⟩,⟨(R u107 Z2232 107),Z6002,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3260 u128 128),Z6913,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z696,(R Z4799 u87 87),Z696,Z696⟩,⟨(R u93 Z1498 93),(R Z5384 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6206,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3525,Z7071,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R Z7324 u16 16),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z4964 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1771,(R Z5580 u87 87),Z1771,Z1771⟩,⟨(R u120 Z2659 120),Z6444,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z307,(R Z4192 u84 84),(R Z7526 u92 92),Z307⟩,⟨Z1165,(R Z5096 u78 78),Z1165,Z1165⟩,⟨Z2048,(R (R Z5786 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2992,Z6728,Z2992,Z2992⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4701 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1355 u92 92),Z5269,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2249 43),Z6052,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨Z809,Z4830,Z809,Z809⟩,⟨(R u93 Z1518 93),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2490 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3570,(R Z7173 u16 16),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R Z7205 u92 92),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4874 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,(R (R Z5479 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u113 Z2517 113),Z6322,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3888,(R Z7390 u16 16),(R Z188 u84 84)⟩,⟨Z1101,Z5012,Z1101,Z1101⟩,⟨(R u104 Z1869 104),(R (R Z5636 u62 62) u126 126),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R Z2757 u56 56),(R Z6542 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4372 u87 87),Z7597,(R u24 Z365 24)⟩,⟨(R Z1276 u29 29),(R Z5151 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5860 u62 62) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3047,(R Z6796 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4754 u78 78) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1414,(R (R Z5331 u84 84) u87 87),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z6118,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,Z6987,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R Z7248 u92 92),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),(R Z4911 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u24 Z1627 24),(R Z5509 u87 87),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2549 113),Z6368,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4054,Z7437,(R u65 Z233 65)⟩,⟨Z1128,(R (R Z5056 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1950,Z5684,Z1950,Z1950⟩,⟨(R u120 Z2818 120),Z6588,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4492,Z7710,(R u65 Z434 65)⟩,⟨Z1313,(R (R Z5194 u84 84) u87 87),Z1313,Z1313⟩,⟨Z2206,Z5970,Z2206,Z2206⟩,⟨(R u109 Z3143 109),(R Z6891 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4782 u62 62) u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1430,(R Z5360 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2326 109),(R Z6170 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,Z7012,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7302 u16 16),(R u65 Z69 65)⟩,⟨Z991,(R Z4944 u84 84),Z991,Z991⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5554 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z6414,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,(R Z4144 u78 78),Z7459,Z285⟩,⟨(R u24 Z1152 24),(R (R Z5076 u78 78) u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1989,Z5761,Z1989,Z1989⟩,⟨Z2942,Z6692,Z2942,Z2942⟩⟩,⟨⟨Z495,Z4604,(R Z7764 u92 92),Z495⟩,⟨Z1333,(R Z5232 u87 87),Z1333,Z1333⟩,⟨(R u107 Z2237 107),Z6016,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3270 64),(R Z6921 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4810,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1503 93),(R Z5391 u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6218,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3548,Z7091,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R Z7329 u16 16),(R u65 Z130 65)⟩,⟨(R u24 Z1008 24),(R Z4969 u87 87),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1778,Z5590,Z1778,Z1778⟩,⟨Z2681,Z6500,Z2681,Z2681⟩⟩,⟨⟨Z315,Z4214,Z7534,Z315⟩,⟨(R u24 Z1203 24),(R (R Z5105 u78 78) u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u120 (R u104 Z2081 104) 120),Z5801,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨Z2996,(R Z6748 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4724 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,Z5274,Z1360,Z1360⟩,⟨(R u107 Z2269 107),Z6066,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3359,Z6943,Z3359,Z3359⟩⟩,⟨⟨Z813,Z4837,Z813,Z813⟩,⟨Z1533,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1533,Z1533⟩,⟨(R u49 Z2496 49),(R Z6264 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3583,(R Z7179 u16 16),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R Z7217 u92 92),(R u65 Z23 65)⟩,⟨Z894,(R (R Z4881 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1599 93),(R (R Z5486 u62 62) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2521 113),Z6336,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3985 u84 84),Z7406,(R Z192 u84 84)⟩,⟨Z1105,Z5018,Z1105,Z1105⟩,⟨(R u104 Z1876 104),Z5642,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2770,(R Z6556 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u104 Z383 104),(R Z4388 u87 87),Z7603,(R u104 Z383 104)⟩,⟨Z1284,(R Z5157 u78 78),Z1284,Z1284⟩,⟨Z2155,(R (R Z5868 u62 62) u126 126),Z2155,Z2155⟩,⟨Z3067,Z6809,Z3067,Z3067⟩⟩,⟨⟨Z602,(R Z4760 u78 78),Z602,Z602⟩,⟨Z1418,(R (R Z5335 u84 84) u87 87),Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R Z6130 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R Z6993 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7254 u92 92),(R u1 Z41 1)⟩,⟨Z954,Z4922,Z954,Z954⟩,⟨(R u64 (R u24 Z1634 24) 64),(R (R (R Z5519 u62 62) u87 87) u126 126),(R u64 (R u24 Z1634 24) 64),(R u64 (R u24 Z1634 24) 64)⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z258,Z4082,Z7442,Z258⟩,⟨Z1138,(R Z5061 u78 78),Z1138,Z1138⟩,⟨(R u104 Z1972 104),(R (R Z5696 u62 62) u126 126),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6614,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z459,Z4512,Z7728,Z459⟩,⟨Z1317,(R Z5202 u84 84),Z1317,Z1317⟩,⟨(R u43 Z2223 43),Z5978,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6898,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4789 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1435,(R Z5374 u84 84),Z1435,Z1435⟩,⟨(R u45 Z2330 45),Z6182,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,Z7032,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R Z7309 u16 16),Z88⟩,⟨(R u24 Z996 24),(R Z4949 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5566 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),Z6424,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4166 u78 78),Z7486,(R Z295 u78 78)⟩,⟨(R u24 Z1156 24),(R (R Z5082 u78 78) u84 84),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2018 u40 40),Z5768,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2970,Z6714,Z2970,Z2970⟩⟩,⟨⟨Z505,(R (R Z4644 u62 62) u126 126),Z7777,Z505⟩,⟨Z1341,Z5240,Z1341,Z1341⟩,⟨(R u107 Z2241 107),Z6024,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z6925 u16 16),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z756,(R Z4816 u87 87),Z756,Z756⟩,⟨(R u93 Z1507 93),(R Z5398 u84 84),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6228,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3555,(R Z7129 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R (R Z7353 u16 16) u92 92),Z159⟩,⟨(R Z1064 u29 29),Z4981,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1782,(R (R Z5596 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u49 Z2694 49),Z6514,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z331,(R (R Z4246 u62 62) u126 126),Z7558,Z331⟩,⟨(R u24 Z1209 24),(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 Z2086 104),(R (R Z5816 u62 62) u126 126),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u43 Z3005 43),Z6757,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4733 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1371,Z5284,Z1371,Z1371⟩,⟨(R u107 Z2273 107),Z6084,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3378,Z6952,Z3378,Z3378⟩⟩,⟨⟨Z823,Z4844,Z823,Z823⟩,⟨(R u93 Z1546 93),Z5436,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u49 Z2505 49),(R Z6284 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3601,(R Z7184 u16 16),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z7224,(R u65 Z27 65)⟩,⟨Z906,Z4888,Z906,Z906⟩,⟨Z1605,(R (R Z5492 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u49 Z2525 49),Z6344,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4012,Z7414,(R u1 Z200 1)⟩,⟨(R u24 Z1109 24),(R (R Z5027 u62 62) u126 126),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1887,Z5663,Z1887,Z1887⟩,⟨(R Z2785 u126 126),(R Z6564 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z390,(R (R (R Z4416 u62 62) u87 87) u126 126),Z7628,Z390⟩,⟨(R u93 Z1293 93),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z5954,Z2178,Z2178⟩,⟨Z3092,(R Z6843 u92 92),Z3092,Z3092⟩⟩,⟨⟨(R Z612 u92 92),(R (R (R Z4766 u62 62) u78 78) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1422,(R Z5347 u84 84),Z1422,Z1422⟩,⟨(R u109 Z2317 109),Z6138,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,(R Z6998 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7263,(R u1 Z45 1)⟩,⟨Z960,Z4934,Z960,Z960⟩,⟨(R u64 (R u24 Z1643 24) 64),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u64 (R u24 Z1643 24) 64),(R u64 (R u24 Z1643 24) 64)⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z4100,(R Z7449 u92 92),Z267⟩,⟨(R Z1142 u88 88),(R Z5066 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1979,(R (R Z5705 u62 62) u126 126),Z1979,Z1979⟩,⟨Z2893,Z6648,Z2893,Z2893⟩⟩,⟨⟨Z472,Z4568,(R Z7737 u92 92),Z472⟩,⟨Z1321,Z5210,Z1321,Z1321⟩,⟨(R u107 Z2227 107),(R Z5992 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3220 64),Z6906,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4794 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5379 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z6196 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3519,(R Z7059 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R Z7317 u16 16),(R u1 Z104 1)⟩,⟨(R u24 Z1000 24),Z4959,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1754,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1754,Z1754⟩,⟨(R Z2650 u56 56),Z6436,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4184 u62 62) u78 78) u126 126),(R Z7512 u92 92),(R Z299 u78 78)⟩,⟨Z1160,(R Z5090 u78 78),Z1160,Z1160⟩,⟨(R u104 Z2029 104),Z5774,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2982,(R Z6721 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z509,(R (R Z4668 u62 62) u126 126),Z7788,Z509⟩,⟨Z1351,Z5250,Z1351,Z1351⟩,⟨(R u43 Z2245 43),Z6042,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3322,(R Z6930 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z774,(R Z4823 u87 87),Z774,Z774⟩,⟨(R u93 Z1514 93),(R Z5405 u84 84),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6242 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3561,Z7141,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z164,Z3854,(R (R Z7360 u16 16) u92 92),Z164⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5610,Z1833,Z1833⟩,⟨(R u113 Z2718 113),Z6522,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4276 u84 84),Z7583,(R Z349 u87 87)⟩,⟨(R u24 Z1222 24),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 Z2090 104),(R (R Z5830 u62 62) u126 126),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u107 Z3031 107),(R Z6770 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z559,Z4741,Z559,Z559⟩,⟨Z1397,(R (R Z5296 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2277 107),Z6096,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3415,(R Z6961 u92 92),Z3415,Z3415⟩⟩,⟨⟨(R Z827 u78 78),Z4859,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5446,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2509 113),Z6300,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,Z7191,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34400 ok34400)
