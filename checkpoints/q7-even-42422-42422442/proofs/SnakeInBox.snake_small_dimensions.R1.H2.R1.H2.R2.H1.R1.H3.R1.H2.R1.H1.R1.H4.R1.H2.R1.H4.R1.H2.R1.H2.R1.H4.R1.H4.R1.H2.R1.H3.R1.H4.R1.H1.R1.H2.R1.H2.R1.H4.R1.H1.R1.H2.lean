import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s28730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307491728326696) (lf 57349) (lf 57349)) (node (lf 97318524510375) (lf 8264979101420431556638) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107668906181) (lf 1008916275747618888) (lf 128107668906181) (lf 128107668906181)) (node (lf 17248690353) (lf 7010591501604692099110) (lf 17248690353) (lf 17248690353))) (node (node (lf 1712305) (lf 1144021519950659638) (lf 1712305) (lf 1712305)) (node (lf 34638441930803) (lf 8265042157312772997160) (lf 34638441930803) (lf 34638441930803)) (node (lf 8117540287063797563540) (lf 140753327874156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9408965512754617893054) (lf 1062946276330930224) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459926) (lf 711652306961285144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558541550600218) (lf 123153356161068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 140753864032264) (lf 1728667) (lf 1728667)) (node (lf 3408193) (lf 140751447654460) (lf 3408193) (lf 3408193))) (node (node (lf 101716168335525) (lf 900803493458673688) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551768223) (lf 7822347328837284118582) (lf 140200551768223) (lf 140200551768223)) (node (lf 7449944167) (lf 8560054952304818077732) (lf 7449944167) (lf 7449944167)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 107215269134380) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 954849988058906654) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710789) (lf 1144030862041350228) (lf 59928551710789) (lf 59928551710789)) (node (lf 134706416615636) (lf 6789194546121779052586) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 864786790262095916) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 7674584199774221926408) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 8707908134668730171440) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 756688305382555672) (lf 1400995) (lf 1400995)) (node (lf 499771) (lf 8264979110216524578862) (lf 499771) (lf 499771)) (node (lf 778319) (lf 882783596854083598) (lf 778319) (lf 778319)) (node (lf 3359055) (lf 1099009163713691710) (lf 3359055) (lf 3359055))) (node (node (lf 128105521160329) (lf 954846691940007960) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362543153) (lf 7822320309438543102010) (lf 4362543153) (lf 4362543153)) (node (lf 15638241449) (lf 801730897652367396) (lf 15638241449) (lf 15638241449)) (lf 107212584615960))) (node (node (node (lf 10268778631) (lf 878301994572759086) (lf 10268778631) (lf 10268778631)) (node (lf 12953460911) (lf 837761893560320040) (lf 12953460911) (lf 12953460911)) (node (lf 8781650092566125265038) (lf 140752454975524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1693419988264353848) (lf 1062942977796046890) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1677893641) (lf 954873085252239432) (lf 1677893641) (lf 1677893641)) (node (lf 31339772715033) (lf 1144014369366392876) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385289) (lf 6789194527430081380360) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 8707718984583891894322) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 6715398552731947221016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956063) (lf 8265069182209072152622) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 738671706776043540) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 1053944579064422562) (lf 9371702681051725103134) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1613893) (lf 7600959383852160712768) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 134151424933924) (lf 1941613) (lf 1941613)) (lf 83570937061400))) (node (node (node (lf 9961593105864873598986) (lf 1144009973803499566) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8929061901273685835922) (lf 7822239234749645635624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1712329) (lf 936849883133509688) (lf 1712329) (lf 1712329)) (node (lf 208915397312572) (lf 1153051258388316202) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 1302683) (lf 1008919579315667022) (lf 1302683) (lf 1302683)) (node (lf 106115288604825) (lf 927851479636181036) (lf 106115288604825) (lf 106115288604825)) (node (lf 778333) (lf 134149545885704) (lf 778333) (lf 778333)) (node (lf 3506485) (lf 1099005864776106040) (lf 3506485) (lf 3506485))) (node (node (lf 31339370061863) (lf 9371765728147973521432) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200686117051) (lf 7379562420672666271798) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315726437) (lf 1098982772615659540) (lf 7315726437) (lf 7315726437)) (lf 3309933)) (node (node (lf 26941189349391) (lf 8264925058224903012382) (lf 26941189349391) (lf 26941189349391)) (node (lf 1646665) (lf 9371900858127027437632) (lf 1646665) (lf 1646665)) (node (lf 16040960233) (lf 140753864261668) (lf 16040960233) (lf 16040960233)) (lf 900827138461597726)))) (node (node (node (node (lf 1204359) (lf 927848736896958504) (lf 1204359) (lf 1204359)) (node (lf 105015105904807) (lf 864777994974527518) (lf 105015105904807) (lf 105015105904807)) (node (lf 7969930299079227113608) (lf 1144027563506122828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1153052362329948336) (lf 882796790993616934) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 12013707411) (lf 102265520750650) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 1008898681950797864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778329) (lf 6272532570977943535624) (lf 778329) (lf 778329)) (node (lf 17248821441) (lf 8707718983484380266544) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362330137) (lf 7084261376612771282968) (lf 4362330137) (lf 4362330137)) (node (lf 102816351084699) (lf 7084369475098456277038) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956932425629850) (lf 738668408241160206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 1071986461069115452) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289447) (lf 900803496411463704) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751483038) (lf 9371900852629469298742) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15638257863) (lf 6567833613938326896676) (lf 15638257863) (lf 15638257863)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 13086851116) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 7822347315643144585246) (lf 35737416622125) (lf 35737416622125)) (node (lf 12249124504285802504266) (lf 1004393987374891044) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8121147447) (lf 8560081977201117233194) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 954868685058244672) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 954858784151683116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 6494001586253917896712) (lf 1728711) (lf 1728711)) (node (lf 3359007) (lf 140753864359984) (lf 3359007) (lf 3359007))) (node (node (lf 88255274378863047984037892) (lf 9371702677753190219800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 7600923345159537033262) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 140747018305550) (lf 1827023) (lf 1827023)) (node (lf 3244369) (lf 8707908145663846449220) (lf 3244369) (lf 3244369))) (node (node (lf 8560118009301034123400) (lf 1143997876692516888) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744817) (lf 927843783054819386) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742795) (lf 1153019372147982372) (lf 7315742795) (lf 7315742795)) (lf 878301993096364056))) (node (node (node (lf 110512261111943) (lf 878307492130979886) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450153) (lf 927833887449907240) (lf 1450153) (lf 1450153)) (node (lf 53331750412365) (lf 1004399485335765034) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056315) (lf 8707718980185845383210) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 109964249989192) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 954865381221548076) (lf 4362543129) (lf 4362543129)) (node (lf 8120967257) (lf 8560081958509419560968) (lf 8120967257) (lf 8120967257)) (node (lf 3195179) (lf 882806686598266936) (lf 3195179) (lf 3195179))) (node (node (lf 100617059360903) (lf 783709903146827800) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638576082975) (lf 9371900848231422787630) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876131) (lf 765693304540315668) (lf 1876131) (lf 1876131)) (lf 3375457)) (node (node (lf 33538124898341) (lf 864777994169057310) (lf 33538124898341) (lf 33538124898341)) (node (lf 116561655931074) (lf 9371846814931498893376) (lf 116561655931074) (lf 116561655931074)) (node (lf 1957999) (lf 7674728330355460833316) (lf 1957999) (lf 1957999)) (lf 1144003925751349272))) (node (node (node (lf 13892706439) (lf 864791194952532022) (lf 13892706439) (lf 13892706439)) (node (lf 4094058533) (lf 7084387486198430908456) (lf 4094058533) (lf 4094058533)) (node (lf 1728707) (lf 140752455139384) (lf 1728707) (lf 1728707)) (node (lf 2089087) (lf 7010564485504485965872) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 1008922877850550356) (lf 12550660251) (lf 12550660251)) (node (lf 101717040758936) (lf 1144024264971190316) (lf 101717040758936) (lf 101717040758936)) (node (lf 680011) (lf 8560145008904202862600) (lf 680011) (lf 680011)) (node (lf 3424567) (lf 134153169780796) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999399) (lf 7600896311467144855576) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691307167) (lf 864791192066850870) (lf 106115691307167) (lf 106115691307167)) (node (lf 7315693605) (lf 6494001601647080685604) (lf 7315693605) (lf 7315693605)) (lf 3482023)) (node (node (lf 61026184060967) (lf 7379517371482252951582) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 927851479636213832) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927441) (lf 7010528451209908797478) (lf 16040927441) (lf 16040927441)) (lf 954870333990141982)))) (node (node (node (node (lf 1597587) (lf 1144021519011135528) (lf 1597587) (lf 1597587)) (node (lf 131404458746027) (lf 864777997927317534) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262142083443753096) (lf 123153356161100) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846332147) (lf 134151559151654) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704425491) (lf 954865386523361338) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091763) (lf 8265096200508301541416) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 7674485120582419595272) (lf 680007) (lf 680007)) (node (lf 3547567) (lf 8560172052492199690288) (lf 3547567) (lf 3547567))) (node (node (lf 158336117096472) (lf 7822131139562495524888) (lf 158336117096472) (lf 158336117096472)) (node (lf 1126004372998078618) (lf 7822239238048180518958) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794717) (lf 1098969578073276430) (lf 794717) (lf 794717)) (node (lf 3342661) (lf 140753461166140) (lf 3342661) (lf 3342661))) (node (node (lf 101716705222821) (lf 1008889885857775640) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356260921) (lf 7379562422871689527354) (lf 35738356260921) (lf 35738356260921)) (node (lf 16577781927) (lf 7231916400593078714404) (lf 16577781927) (lf 16577781927)) (lf 3441023))) (node (node (node (lf 13356032135) (lf 116561319460908) (lf 13356032135) (lf 13356032135)) (node (lf 1369121227842879528) (lf 8265096195010743402526) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 100948774286038799349235726) (lf 1004399484933111844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114783987) (lf 7010564482205951082538) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 105564055994432) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 837769590141796396) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 8560036922513145774088) (lf 2023647) (lf 2023647)) (node (lf 3244321) (lf 8781478939281100046386) (lf 3244321) (lf 3244321))) (node (node (lf 125355601207458) (lf 864774695634173976) (lf 125355601207458) (lf 125355601207458)) (node (lf 35738356244527) (lf 9371810776238875213870) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 8560226076996030562318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424597) (lf 8781713142954398154832) (lf 3424597) (lf 3424597))) (node (node (lf 90068884532267570048622626) (lf 6862945487022662680606) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140750441922744) (lf 7822347331036307374138) (lf 140750441922744) (lf 140750441922744)) (node (lf 16846266603) (lf 8781478931584518651940) (lf 16846266603) (lf 16846266603)) (lf 878307490654584856))) (node (node (node (lf 110512261243017) (lf 927837191689322542) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816619585683) (lf 1144006672784916520) (lf 102816619585683) (lf 102816619585683)) (node (lf 1513262256791076936) (lf 1004403883784994864) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114816755) (lf 8560172049193664806954) (lf 17114816755) (lf 17114816755))) (node (node (lf 828746454143238280) (lf 116561319460940) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639513) (lf 900825483422728236) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 7674674271766769500168) (lf 8120901657) (lf 8120901657)) (node (lf 3178801) (lf 134152767111224) (lf 3178801) (lf 3178801))) (node (node (lf 8486285992611741450374) (lf 6863008534118911098904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 7084387493895012302902) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892515) (lf 801722101559345172) (lf 1892515) (lf 1892515)) (lf 3490145)) (node (node (lf 59926672416805) (lf 954849988058644510) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 105561169952832) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 8707800041680603316260) (lf 16040943823) (lf 16040943823)) (lf 878297595452440606))) (node (node (node (lf 927837191354310790) (lf 107214598144054) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4094107669) (lf 837761897721184296) (lf 4094107669) (lf 4094107669)) (node (lf 12544200349672429731908) (lf 17180549180) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14093884494345342271550) (lf 8560118009296671146032) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14765211796) (lf 1144030866671910996) (lf 14765211796) (lf 14765211796)) (node (lf 34638710399027) (lf 139646433067052) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825608356753915930) (lf 1098986070345285640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440955) (lf 1062957271447273532) (lf 3440955) (lf 3440955))) (node (node (lf 57727649128485) (lf 9371783742546483036184) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911309471) (lf 7822320307239519846454) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241477) (lf 8560036937906308562980) (lf 15638241477) (lf 15638241477)) (lf 3424633)) (node (node (lf 34637770743847) (lf 8264961087021922041886) (lf 34637770743847) (lf 34637770743847)) (node (lf 57729259970569) (lf 1144024264971223112) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248919785) (lf 792724797909237798) (lf 17248919785) (lf 17248919785)) (lf 107212987891742)))) (node (node (node (node (lf 2483200005) (lf 107214597963820) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 7822320294045380313118) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772278987) (lf 1008919574282502222) (lf 15772278987) (lf 15772278987)) (node (lf 134706416615636) (lf 1153051258119880742) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117108257235091) (lf 107214866939962) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 9371954888128416448552) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 6272631650169745866760) (lf 581655) (lf 581655)) (node (lf 3326217) (lf 8560226095687728234544) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 756688303235072024) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 7084387489496965791790) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 8707628892800135020558) (lf 15101305045) (lf 15101305045)) (node (lf 3391821) (lf 8560226103384309628990) (lf 3391821) (lf 3391821))) (node (node (lf 128105521160357) (lf 8265069170114444247064) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362592313) (lf 864793391090106426) (lf 4362592313) (lf 4362592313)) (node (lf 13282196222757368004648) (lf 8781442902787499622436) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 734173610880778264))) (node (node (node (lf 9740061028098481635332) (lf 13087211564) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783081) (lf 9371954882630858309662) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405532717199) (lf 1044957720103157796) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577781943) (lf 855777391849996330) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 109964249628744) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 927841584031383596) (lf 8120639543) (lf 8120639543)) (node (lf 2023575) (lf 7674611221371986198536) (lf 2023575) (lf 2023575)) (node (lf 3195173) (lf 1062947375842558002) (lf 3195173) (lf 3195173))) (node (node (lf 88858040197222780681601030) (lf 954846689523761176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211743) (lf 900815591039369262) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214564909264) (lf 6272631656766815633428) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359063) (lf 140753864867950) (lf 3359063) (lf 3359063))) (node (node (lf 102266259726498) (lf 7600815249972386922526) (lf 102266259726498) (lf 102266259726498)) (node (lf 565315) (lf 1008908579166224442) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 936838887815741476) (lf 16040943819) (lf 16040943819)) (lf 107212584878104))) (node (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 837769598262853778) (lf 8264925063722461151272) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101206735) (lf 1062965522348212272) (lf 15101206735) (lf 15101206735)) (node (lf 16846250171) (lf 1153035865225297962) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878684850667656) (lf 139648916504652) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 66524279021593) (lf 1008911876090232876) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 936823494652952584) (lf 15101272265) (lf 15101272265)) (node (lf 3309873) (lf 1098986073566511160) (lf 3309873) (lf 3309873))) (node (node (lf 26940786663461) (lf 7600878297068635340824) (lf 26940786663461) (lf 26940786663461)) (node (lf 96114251527134608856891422) (lf 7822257256844736544822) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1990851) (lf 1098979474080727060) (lf 1990851) (lf 1990851)) (lf 3178857)) (node (node (lf 11068532865974057410596) (lf 6715398556030482104350) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490512007) (lf 927847084408291392) (lf 13490512007) (lf 13490512007)) (node (lf 17114718383) (lf 1153049058962374692) (lf 17114718383) (lf 17114718383)) (lf 878304192522305566))) (node (node (node (lf 11879440521) (lf 1008906383028650038) (lf 11879440521) (lf 11879440521)) (node (lf 1387141674337452052) (lf 8265006128515753967656) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 119311307415701) (lf 134154580115518) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445881521099734106334) (lf 855780690384879664) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4228112399) (lf 1144037463741677664) (lf 4228112399) (lf 4228112399)) (node (lf 67624059232307) (lf 1144027563506122796) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056413) (lf 1098992667415150600) (lf 2056413) (lf 2056413)) (node (lf 3211583) (lf 1044949469739221052) (lf 3211583) (lf 3211583))) (node (node (lf 31339370061833) (lf 7822284261949826400280) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200551866527) (lf 954863182198439990) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 6789167521225479897124) (lf 15906676901) (lf 15906676901)) (lf 3187075)) (node (node (lf 61026049810447) (lf 7379535385880762466334) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877768) (lf 9371873840927309676616) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17248919729) (lf 801731997163995174) (lf 17248919729) (lf 17248919729)) (lf 107213658357800))))) (node (node (node (node (node (lf 90117) (lf 900827139132686376) (lf 90117) (lf 90117)) (node (lf 105015240155307) (lf 837756400163045406) (lf 105015240155307) (lf 105015240155307)) (node (lf 128106595131529) (lf 9371954905720602493000) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153052362330144976) (lf 7674674288259443916838) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 114361021612168) (lf 864793393975787578) (lf 114361021612168) (lf 114361021612168)) (node (lf 34638441930791) (lf 900812292504485928) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406036) (lf 17181868243) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249067233) (lf 1071953475719888944) (lf 17249067233) (lf 17249067233))) (node (node (lf 999903581552459918) (lf 6420178589958019465240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911276715) (lf 1144037459110920236) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 6272631653468280750094) (lf 2056395) (lf 2056395)) (node (lf 3440961) (lf 1062977062656868412) (lf 3440961) (lf 3440961))) (node (node (lf 92919941079177) (lf 7600959361861928157208) (lf 92919941079177) (lf 92919941079177)) (node (lf 7084410014100092207262) (lf 8265069186607118663734) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7047274535) (lf 8781415881189735350308) (lf 7047274535) (lf 7047274535)) (lf 3441021))) (node (node (node (lf 9597689991) (lf 109962102112300) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 1008893184392658974) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162629) (lf 1144037459111116896) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443539668) (lf 792726996932493354) (lf 16443539668) (lf 16443539668))) (node (node (lf 2080579607) (lf 105564055633984) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841255) (lf 900815587817930796) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 8560027915313891016712) (lf 1777863) (lf 1777863)) (node (lf 3424537) (lf 1099008063262523440) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 7822176175558769311768) (lf 1466531) (lf 1466531)) (node (lf 4094124077) (lf 837765196256067630) (lf 4094124077) (lf 4094124077)) (node (lf 1040479) (lf 936826793187835918) (lf 1040479) (lf 1040479)) (node (lf 3408207) (lf 140753864474686) (lf 3408207) (lf 3408207))) (node (node (lf 6789194545579406164104) (lf 9371900836136794882072) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11806208975238779568176) (lf 8265042167208377647162) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638012073) (lf 8707664933691781955620) (lf 15638012073) (lf 15638012073)) (lf 783715955561054232))) (node (node (node (lf 11342520455) (lf 837765199141748782) (lf 11342520455) (lf 11342520455)) (node (lf 1450159) (lf 864783491727196200) (lf 1450159) (lf 1450159)) (node (lf 8781650092016033906830) (lf 1004399485067329574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543862660726840) (lf 1071950177185005610) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825410069) (lf 1008916278633300040) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136297) (lf 900822184887795756) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 792708305234821128) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 1098982774628925490) (lf 3227943) (lf 3227943))) (node (node (lf 100617059377319) (lf 6862972505321892069400) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148527) (lf 927837188803641390) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 1098968478964285460) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 26941055131685) (lf 783713199668428830) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734412161093) (lf 7822320312737077985344) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315497005) (lf 140748494700580) (lf 7315497005) (lf 7315497005)) (lf 89620399194136))) (node (node (node (lf 9961593105864873598982) (lf 1144021519413788718) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094107699) (lf 8264961092519480180776) (lf 4094107699) (lf 4094107699)) (node (lf 1843409) (lf 1044957721445335096) (lf 1843409) (lf 1843409)) (node (lf 1711434935858593852) (lf 1099009162371514410) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1269907) (lf 113262784872526) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 954873077803057196) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 140746615652360) (lf 761931) (lf 761931)) (node (lf 3522869) (lf 140753864425528) (lf 3522869) (lf 3522869))) (node (node (lf 26940786663433) (lf 7084387477402337886232) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691372719) (lf 864791189114060854) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047258181) (lf 1099008061383475220) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 61026184060971) (lf 9371729702649489375262) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120453701) (lf 1008911877701107776) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248936173) (lf 6494019617145101828134) (lf 17248936173) (lf 17248936173)) (lf 107212987531294)))) (node (node (node (node (lf 1335431) (lf 1008913530189774888) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 7600923336363444011038) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 1008922871206674508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1153052362061512880) (lf 936839987327369254) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 12013723795) (lf 107214866579514) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 92367030419496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729159) (lf 6493893499862860808200) (lf 729159) (lf 729159)) (node (lf 141304291655872) (lf 1098982774494707760) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6509813785) (lf 7379409281792660979736) (lf 6509813785) (lf 6509813785)) (node (lf 138001260109995) (lf 7379517380278345973806) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 8560027918612425900046) (lf 1810525) (lf 1810525)) (node (lf 3195205) (lf 134156257165372) (lf 3195205) (lf 3195205))) (node (node (lf 101716168335497) (lf 9371846792941266337816) (lf 101716168335497) (lf 101716168335497)) (node (lf 9371810785588483047582) (lf 1008906380142968886) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257831) (lf 6789194542823244169252) (lf 15638257831) (lf 15638257831)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 113260637044780) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 8265069173412979130398) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 950352990869733412) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986896951) (lf 1098975077510545450) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 1008901980485435436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 6789149491433807593480) (lf 2023635) (lf 2023635)) (node (lf 3408159) (lf 828760191998033970) (lf 3408159) (lf 3408159))) (node (node (lf 11275640994) (lf 783709901133545496) (lf 11275640994) (lf 11275640994)) (node (lf 499757) (lf 7822284274044454305838) (lf 499757) (lf 499757)) (node (lf 2089183) (lf 1098982772213006350) (lf 2089183) (lf 2089183)) (node (lf 3342673) (lf 1153051260133146692) (lf 3342673) (lf 3342673))) (node (node (lf 8560118009301034107016) (lf 756691601769955358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197695665) (lf 954865381221695546) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742763) (lf 828752495416639524) (lf 7315742763) (lf 7315742763)) (lf 837759151089598488))) (node (node (node (lf 11342651529) (lf 900815593925050414) (lf 11342651529) (lf 11342651529)) (node (lf 1581233) (lf 954855485616783400) (lf 1581233) (lf 1581233)) (node (lf 53331750412361) (lf 122606955495466) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040507) (lf 1098982774092054570) (lf 1040507) (lf 1040507))) (node (node (lf 119307280490633) (lf 1144024269602144328) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120705081) (lf 1008908577555300396) (lf 8120705081) (lf 8120705081)) (node (lf 6510288921) (lf 8707655911099364409352) (lf 6510288921) (lf 6510288921)) (node (lf 3244331) (lf 936849882932019256) (lf 3244331) (lf 3244331))) (node (node (lf 127005875298439) (lf 8264925054926368129048) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705583) (lf 1008901982096457774) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 792714902304587796) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 59926403964965) (lf 900806791724892190) (lf 59926403964965) (lf 59926403964965)) (node (lf 125357748953282) (lf 927847081589702720) (lf 125357748953282) (lf 125357748953282)) (node (lf 69826438094895) (lf 8560172045895129923620) (lf 69826438094895) (lf 69826438094895)) (lf 1144021517937393688))) (node (node (node (lf 11745353871) (lf 878307492667850806) (lf 11745353871) (lf 11745353871)) (node (lf 4094058517) (lf 7379535391378320605224) (lf 4094058517) (lf 4094058517)) (node (lf 1990867) (lf 129749620514876) (lf 1990867) (lf 1990867)) (node (lf 14093884496544902529118) (lf 8707664940288851722288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 116559172272212) (lf 12550627475) (lf 12550627475)) (node (lf 864792845495894168) (lf 113254932774956) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007691) (lf 7674728314962298044424) (lf 1007691) (lf 1007691)) (node (lf 3522871) (lf 140750239547452) (lf 3522871) (lf 3522871))) (node (node (lf 57727112241161) (lf 7822257240352062128152) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117039) (lf 9371810780636921724982) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778560549) (lf 6789149506826970382372) (lf 6778560549) (lf 6778560549)) (lf 3252619)) (node (node (lf 34637904994319) (lf 819741998700740638) (lf 34637904994319) (lf 34637904994319)) (node (lf 57729259986953) (lf 954873077803089992) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927409) (lf 1098971778707177510) (lf 16040927409) (lf 16040927409)) (lf 1008895937332641822)))) (node (node (node (node (lf 106663500726406) (lf 95668450738220) (lf 106663500726406) (lf 106663500726406)) (node (lf 131403384971407) (lf 9371810767442782191646) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 1144037459110920268) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 140748628918310) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704458261) (lf 954870335869190202) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957927) (lf 954855488033030184) (lf 101717107957927) (lf 101717107957927)) (node (lf 974931) (lf 8781289765007005958152) (lf 974931) (lf 974931)) (node (lf 3178761) (lf 8707746005082144538672) (lf 3178761) (lf 3178761))) (node (node (lf 158336117375006) (lf 8264852997332330070040) (lf 158336117375006) (lf 158336117375006)) (node (lf 1126004372998013082) (lf 8264961095818015064110) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 6494019603950962294798) (lf 6241820749) (lf 6241820749)) (node (lf 3408201) (lf 17181868092) (lf 3408201) (lf 3408201))) (node (node (lf 97318121808009) (lf 83570937397272) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356260913) (lf 864793388137316410) (lf 35738356260913) (lf 35738356260913)) (node (lf 15503777959) (lf 7674638258362913259556) (lf 15503777959) (lf 15503777959)) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 123156241842220) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369129474381430828) (lf 954849990474891294) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100949364644900102929465358) (lf 1004403882979688484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 8707664936990316838954) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 107215269593152) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 864791188308672556) (lf 4362543159) (lf 4362543159)) (node (lf 1826967) (lf 6494019600652427411464) (lf 1826967) (lf 1826967)) (node (lf 3277089) (lf 1098979476093993010) (lf 3277089) (lf 3277089))) (node (node (lf 15302172834) (lf 900803493190008856) (lf 15302172834) (lf 15302172834)) (node (lf 35738356244511) (lf 7600959373956556062766) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764496) (lf 1098992667817803790) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473749) (lf 140753864622160) (lf 3473749) (lf 3473749))) (node (node (lf 90068884478223274941366282) (lf 7084306415907579953182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140750441922736) (lf 8265096210403906191418) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906726091) (lf 1098979475154468900) (lf 15906726091) (lf 15906726091)) (lf 900809545872900120))) (node (node (node (lf 900812294652502150) (lf 927848737299611694) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 133603213631667) (lf 6862972514117985091624) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573321) (lf 116010288382000) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114816747) (lf 1153029268155433002) (lf 17114816747) (lf 17114816747))) (node (node (lf 972861642219094152) (lf 123156241842252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953443865) (lf 105558217064492) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272277) (lf 8560117987306438590472) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 140749836877880) (lf 3211569) (lf 3211569))) (node (node (lf 8486322021408760414342) (lf 7084369463003828371480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216672799) (lf 7379535399074901999670) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 1098976175545794580) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 59927477755949) (lf 1008893184392396830) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302198343) (lf 1144019866924712000) (lf 5302198343) (lf 5302198343)) (node (lf 16040911055) (lf 8781587017975575740452) (lf 16040911055) (lf 16040911055)) (lf 819744752982736926))) (node (node (node (lf 1171593) (lf 927848737836482614) (lf 1171593) (lf 1171593)) (node (lf 3825508373) (lf 9371783751342576058408) (lf 3825508373) (lf 3825508373)) (node (lf 102762089264516544363790356) (lf 17181597756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 115457101795695841518534718) (lf 8707691961886615994416) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 123156242038880) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 954876376337989676) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827037) (lf 8560226073697495678984) (lf 1827037) (lf 1827037)) (node (lf 3506491) (lf 1071964470836232252) (lf 3506491) (lf 3506491))) (node (node (lf 31338833158153) (lf 7379562404179991855128) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551866551) (lf 8265042165009354391606) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241445) (lf 8707610890496253411364) (lf 15638241445) (lf 15638241445)) (lf 3449251)) (node (node (lf 25841409253391) (lf 819742001653530654) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 7822347338732888768584) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709713) (lf 7674638259462424887334) (lf 15906709713) (lf 15906709713)) (lf 1144003926154002462)))) (node (node (node (node (lf 4630814725) (lf 102265520603180) (lf 4630814725) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 8265042151815214858270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128656686538946) (lf 9371954909019137376334) (lf 128656686538946) (lf 128656686538946)) (node (lf 16443654372) (lf 1099009162103078950) (lf 16443654372) (lf 16443654372))) (node (node (lf 14295408787) (lf 1144016570873266234) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 1144006672785539112) (lf 105015777091735) (lf 105015777091735)) (node (lf 974871) (lf 6493992579054663139336) (lf 974871) (lf 974871)) (node (lf 3162383) (lf 8707800048277673082928) (lf 3162383) (lf 3162383))) (node (node (lf 352291) (lf 6420223625954293252120) (lf 352291) (lf 352291)) (node (lf 35738222026797) (lf 837765193303277614) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 6789194530728616263694) (lf 1843421) (lf 1843421)) (node (lf 3440973) (lf 1098992671039029310) (lf 3440973) (lf 3440973))) (node (node (lf 128104447385737) (lf 927825094175735832) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592305) (lf 9371810782835944980538) (lf 4362592305) (lf 4362592305)) (node (lf 13282128667113555558440) (lf 1098975077107892260) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878288798956634136))) (node (node (node (lf 9740205152082650513412) (lf 139648916504620) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702697) (lf 1144001175227400222) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297862) (lf 1062965521542905892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144050111280365750) (lf 882798990016872490) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1253401) (lf 927851485340483656) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 954863182198259756) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002143725928598) (lf 8560054936911655288840) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3227941) (lf 1071954575231516722) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952419553314) (lf 1008889885857513496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823350956087) (lf 954858784151928878) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 6493992585651732906004) (lf 843877) (lf 843877)) (lf 3424599)) (node (node (lf 1053944579064422562) (lf 7822176178857304195102) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1614019) (lf 9371954898024021098554) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 1044925280483246116) (lf 16040943787) (lf 16040943787)) (lf 927831143637172248))) (node (node (node (lf 43433863667727) (lf 1008913530592428078) (lf 43433863667727) (lf 43433863667727)) (node (lf 1089973376620322978) (lf 9371729708147047514152) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101206735) (lf 1062972119417978928) (lf 15101206735) (lf 15101206735)) (node (lf 1144052310303654074) (lf 8707908131370195288106) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 972878684850651272) (lf 139651063988300) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719529) (lf 105561169854508) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272217) (lf 1044909887320457224) (lf 15101272217) (lf 15101272217)) (node (lf 3375413) (lf 1153029269094957112) (lf 3375413) (lf 3375413))) (node (node (lf 31338833174565) (lf 7822239225953552613400) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405495) (lf 8264979114614571089974) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990819) (lf 855765297222090772) (lf 1990819) (lf 1990819)) (lf 3211625)) (node (node (lf 1433647) (lf 6862972508620426952734) (lf 1433647) (lf 1433647)) (node (lf 15503843527) (lf 9371873836529263165504) (lf 15503843527) (lf 15503843527)) (node (lf 16040714415) (lf 8781713118765142343716) (lf 16040714415) (lf 16040714415)) (lf 864780749256523806))) (node (node (node (lf 14026924169) (lf 1008913531129298998) (lf 14026924169) (lf 14026924169)) (node (lf 1387139474911428628) (lf 864783495485456424) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 134704738771093) (lf 140750239719486) (lf 134704738771093) (lf 134704738771093)) (node (lf 9445881521099733975230) (lf 882802288551755824) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572064459407374) (lf 139648916504696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 1008922871206674476) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 1153035862943596552) (lf 1810587) (lf 1810587)) (node (lf 3244351) (lf 1062963868517138492) (lf 3244351) (lf 3244351))) (node (node (lf 57728186064937) (lf 8265006119719660945432) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015642808479) (lf 1008906378532192310) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443547845) (lf 765702100633337892) (lf 16443547845) (lf 16443547845)) (lf 3219847)) (node (node (lf 61027123585063) (lf 837756397210255390) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912455614661) (lf 8265096218100487585864) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906513073) (lf 7010564480006927826982) (lf 15906513073) (lf 15906513073)) (lf 783718705078321192))))) (node (node (node (node (node (lf 90119) (lf 107213658619944) (lf 90119) (lf 90119)) (node (lf 131403519221931) (lf 9371783745845017919518) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906121) (lf 1144024264971583560) (lf 128107668906121) (lf 128107668906121)) (node (lf 1153052362330144944) (lf 8560118003799113007142) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10134659219) (lf 878307492936286266) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 9371846801737359360040) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 17181868255) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067201) (lf 134152230240304) (lf 17249067201) (lf 17249067201))) (node (node (lf 999903581552427150) (lf 6715326495137909162008) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911211163) (lf 139646433427500) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 6493992582353198022670) (lf 1663131) (lf 1663131)) (node (lf 3473729) (lf 134155988697148) (lf 3473729) (lf 3473729))) (node (node (lf 128104447402149) (lf 7822320290746845429784) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371810785588751548590) (lf 8265096208204882935862) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7449927719) (lf 1098971778572959780) (lf 7449927719) (lf 7449927719)) (lf 3473789))) (node (node (node (lf 11208302727) (lf 109964249595948) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 86869472280606) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 950373879711924232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 7010555475006696325162) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 107215269232704) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 95662612267052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 8707601867903835865096) (lf 2023641) (lf 2023641)) (node (lf 3490073) (lf 1153051258790969392) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 8264898033328603856920) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 9371783754641110941742) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 1062927584633257998) (lf 778271) (lf 778271)) (node (lf 3440975) (lf 8707800059272789360708) (lf 3440975) (lf 3440975))) (node (node (lf 8560118009301034123428) (lf 1008889887468552216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691389105) (lf 900822188109135930) (lf 106115691389105) (lf 106115691389105)) (node (lf 1049465172316979368) (lf 8781451909986754379812) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 878297595049787416))) (node (node (node (lf 13490004103) (lf 878304193596047406) (lf 13490004103) (lf 13490004103)) (node (lf 12953460905) (lf 900812289283031080) (lf 12953460905) (lf 12953460905)) (node (lf 1712209) (lf 1044957720237375526) (lf 1712209) (lf 1712209)) (node (lf 13872496543862660726840) (lf 134151827587114) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825410057) (lf 1008916280780783688) (lf 3825410057) (lf 3825410057)) (node (lf 66524279136281) (lf 102259682132012) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 7231916385199915925512) (lf 5973385241) (lf 5973385241)) (node (lf 3326247) (lf 140753864376370) (lf 3326247) (lf 3326247))) (node (node (lf 96218610196615) (lf 7084333434206809341976) (lf 96218610196615) (lf 96218610196615)) (node (lf 34638576148511) (lf 8265096203806836424750) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 1153011674492731412) (lf 1990885) (lf 1990885)) (lf 3490139)) (node (node (lf 33538393350187) (lf 819741997224263710) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429720636300764741676) (lf 8707718976887310499876) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 83570937323544))) (node (node (node (lf 10671480967) (lf 837769597188259894) (lf 10671480967) (lf 10671480967)) (node (lf 3825623077) (lf 819747499211669544) (lf 3825623077) (lf 3825623077)) (node (lf 696403) (lf 134152767299640) (lf 696403) (lf 696403)) (node (lf 1711434935858593852) (lf 140753864310826) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1532059) (lf 1144027568137027662) (lf 1532059) (lf 1532059)) (node (lf 105565532897448) (lf 1008916274136809516) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007709) (lf 7231979435594699227144) (lf 1007709) (lf 1007709)) (node (lf 3359031) (lf 882809985133166652) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128487) (lf 7379535382582227583000) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691372703) (lf 7822284278442500816950) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 140753864130580) (lf 7047258149) (lf 7047258149)) (lf 3309935)) (node (node (lf 34637904994343) (lf 6863008537417445982238) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259987013) (lf 9371954901322555981888) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960177) (lf 6567806593440074252326) (lf 16040960177) (lf 16040960177)) (lf 927848736225869854)))) (node (node (node (node (lf 1597575) (lf 92369916461096) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 7822284265248361283614) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 116556286296140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153051262549885104) (lf 1044926379994873894) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 7748434236364146507923) (lf 927843788759089210) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1144006672785178664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 6789041405042750504968) (lf 974937) (lf 974937)) (node (lf 3187075) (lf 1153025970023153712) (lf 3187075) (lf 3187075))) (node (node (lf 6510092319) (lf 711652309108768792) (lf 6510092319) (lf 6510092319)) (node (lf 855786745484361882) (lf 819750794793762862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321749) (lf 8707601871202370748430) (lf 6510321749) (lf 6510321749)) (node (lf 3227973) (lf 140753326932028) (lf 3227973) (lf 3227973))) (node (node (lf 128105521160359) (lf 927825091357147160) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371806279240076607646) (lf 9371954895824997842998) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577847527) (lf 792723698397610020) (lf 16577847527) (lf 16577847527)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 113262784528428) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605737) (lf 927828392710619166) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028197556295) (lf 1004396186398179364) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523800631) (lf 1153018273038991402) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893319) (lf 1008911880586788928) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 95665565057068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 747672308961034248) (lf 1728663) (lf 1728663)) (node (lf 3490079) (lf 7010591508201761865778) (lf 3490079) (lf 3490079))) (node (node (lf 125355601207458) (lf 819738698689380376) (lf 125355601207458) (lf 125355601207458)) (node (lf 1564735) (lf 8265006131814288850990) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 7674728318260832927758) (lf 1826975) (lf 1826975)) (node (lf 3375445) (lf 140753864523844) (lf 3375445) (lf 3375445))) (node (node (lf 32438747504683) (lf 6420223629252828135454) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115624272048) (lf 1008908577555447866) (lf 106115624272048) (lf 106115624272048)) (node (lf 7449960491) (lf 8560118002699601379364) (lf 7449960491) (lf 7449960491)) (lf 878304192119652376))) (node (node (node (lf 13490135177) (lf 900827139535339566) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 1008898681950535720) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1062965521945559082) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 1153025969620500522) (lf 1007675) (lf 1007675))) (node (node (lf 119309428007061) (lf 113262784528460) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 102262634922028) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 1153018270757289992) (lf 8120901705) (lf 8120901705)) (node (lf 3309867) (lf 1062950674377441336) (lf 3309867) (lf 3309867))) (node (node (lf 6715398561535624495238) (lf 783709906099617816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705567) (lf 9371954891426951331886) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 1098975076034150420) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 59927477723179) (lf 86866519228446) (lf 59927477723179) (lf 59927477723179)) (node (lf 1026937276696404162) (lf 954868679756578880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13503516619794991923246) (lf 1153029267752779812) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 89620801224734))) (node (node (node (lf 13892837519) (lf 900819991971561526) (lf 13892837519) (lf 13892837519)) (node (lf 3422855189) (lf 837761894768394280) (lf 3422855189) (lf 3422855189)) (node (lf 1728659) (lf 129756532932668) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902398014) (lf 828759092486406192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269909) (lf 116561319755860) (lf 1269909) (lf 1269909)) (node (lf 105565532782744) (lf 123151745384492) (lf 105565532782744) (lf 105565532782744)) (node (lf 614427) (lf 8560172030501967134728) (lf 614427) (lf 614427)) (node (lf 3359035) (lf 936856480001851452) (lf 3359035) (lf 3359035))) (node (node (lf 31339370061861) (lf 8264979098121896673304) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200686117023) (lf 900819986133090358) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 747687702123823140) (lf 15906709733) (lf 15906709733)) (lf 3375481)) (node (node (lf 61027123601455) (lf 7600878300367170224158) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729796874309) (lf 1008916274136842312) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248936145) (lf 6567833615037838524454) (lf 17248936145) (lf 17248936145)) (lf 1008913529518686238)))) (node (node (node (node (lf 2483101701) (lf 107214061027372) (lf 2483101701) (lf 2483101701)) (node (lf 105015105872015) (lf 900806791993557022) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302231115) (lf 139646433427532) (lf 5302231115) (lf 5302231115)) (node (lf 16577880243) (lf 1153025969352065062) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704425477) (lf 1008908582051905594) (lf 5704425477) (lf 5704425477)) (node (lf 101717107957911) (lf 9371900844932887904296) (lf 101717107957911) (lf 101717107957911)) (node (lf 679959) (lf 7674512142180183867400) (lf 679959) (lf 679959)) (node (lf 3227913) (lf 1098986073029640240) (lf 3227913) (lf 3227913))) (node (node (lf 158336117375000) (lf 711652312061558808) (lf 158336117375000) (lf 158336117375000)) (node (lf 1126002723126591642) (lf 819750797746552878) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761941) (lf 6789167509130851991566) (lf 761941) (lf 761941)) (node (lf 3424585) (lf 7674728344649111994430) (lf 3424585) (lf 3424585))) (node (node (lf 128104984289445) (lf 1143997876692156440) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362592317) (lf 7822284280641524072506) (lf 4362592317) (lf 4362592317)) (node (lf 1908841) (lf 8560081973902582349860) (lf 1908841) (lf 1908841)) (lf 3506559))) (node (node (node (lf 1122313) (lf 123158389325868) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430824) (lf 9371900839435329765406) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 100949364644900102929432590) (lf 116009483075620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114783975) (lf 828755793951522858) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 1144019869408149568) (lf 10671546503) (lf 10671546503)) (node (lf 3825655849) (lf 900819985864507436) (lf 3825655849) (lf 3825655849)) (node (lf 2023623) (lf 765686707470549000) (lf 2023623) (lf 2023623)) (node (lf 3293473) (lf 855781789896507442) (lf 3293473) (lf 3293473))) (node (node (lf 1368103) (lf 83567984345112) (lf 1368103) (lf 1368103)) (node (lf 69823350956091) (lf 7822320302841473335342) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564942040) (lf 8781695092272004923406) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490133) (lf 1153051262549065832) (lf 3490133) (lf 3490133))) (node (node (lf 90068884532267569981440010) (lf 7379454321087469649950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1153027620231119024) (lf 954865383637680186) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726059) (lf 855774093315112996) (lf 15906726059) (lf 15906726059)) (lf 900827138058944536))) (node (node (node (lf 2885804043) (lf 954858789453594670) (lf 2885804043) (lf 2885804043)) (node (lf 133602945163411) (lf 7084333443002902364200) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027448521) (lf 122607358148656) (lf 14027448521) (lf 14027448521)) (node (lf 17114816699) (lf 8560226092389193351210) (lf 17114816699) (lf 17114816699))) (node (node (lf 972878684850667668) (lf 123158389325900) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 66524816023593) (lf 927847081589604396) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564368585) (lf 1153022668803866632) (lf 14564368585) (lf 14564368585)) (node (lf 3244337) (lf 8707718987882426777656) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707295297670) (lf 7379517368183718068248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216607263) (lf 837769591349788726) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 1153019371074240532) (lf 1925315) (lf 1925315)) (lf 3539297)) (node (node (lf 59927477723173) (lf 86869472018462) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893181639) (lf 7822347334334842257472) (lf 13893181639) (lf 13893181639)) (node (lf 16040911023) (lf 8707908128071660404772) (lf 16040911023) (lf 16040911023)) (lf 878301993499017246))) (node (node (node (lf 1450127) (lf 954863187500105782) (lf 1450127) (lf 1450127)) (node (lf 4093943829) (lf 7379562412976084877352) (lf 4093943829) (lf 4093943829)) (node (lf 12544200349672429731860) (lf 17180647484) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141304358887615) (lf 1098979475959775280) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112411) (lf 123158389522528) (lf 4228112411) (lf 4228112411)) (node (lf 33539064487979) (lf 1008919572671741996) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810643) (lf 8707800026287440527368) (lf 1810643) (lf 1810643)) (node (lf 3522875) (lf 134153572483132) (lf 3522875) (lf 3522875))) (node (node (lf 57728185999397) (lf 864774696439644184) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015911243935) (lf 900819989085880374) (lf 105015911243935) (lf 105015911243935)) (node (lf 16443613413) (lf 1153012775078117412) (lf 16443613413) (lf 16443613413)) (lf 3506553)) (node (node (lf 61026049810471) (lf 9371765731446508404766) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485877828) (lf 8265069196502723313736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709681) (lf 8560081975002093977638) (lf 15906709681) (lf 15906709681)) (lf 1144021518340046878)))) (node (node (node (node (lf 1006706695) (lf 107214866432044) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 900806794946347038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 1008922872817385556) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443654356) (lf 140753864278054) (lf 16443654356) (lf 16443654356))) (node (node (lf 14295441557) (lf 1144021520219095098) (lf 14295441557) (lf 14295441557)) (node (lf 135802505339063) (lf 819750793317302316) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038938879508502) (lf 738665109706276872) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3293455) (lf 1098992670099505200) (lf 3293455) (lf 3293455))) (node (node (lf 1351843) (lf 6715371531134182948888) (lf 1351843) (lf 1351843)) (node (lf 4362575931) (lf 7600896323561772761134) (lf 4362575931) (lf 4362575931)) (node (lf 1810645) (lf 792711603769704462) (lf 1810645) (lf 1810645)) (node (lf 3457357) (lf 1099008064202047550) (lf 3457357) (lf 3457357))) (node (node (lf 101716705222793) (lf 9371873814539030609944) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362575929) (lf 900822185156345914) (lf 4362575929) (lf 4362575929)) (node (lf 15638257833) (lf 1153018272636338212) (lf 15638257833) (lf 15638257833)) (lf 878294296514854936))) (node (node (node (lf 9740205152083657170950) (lf 139651063988268) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702697) (lf 783718697226567720) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 1062972118612672548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1693419988264484952) (lf 936842186350624810) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1677910037) (lf 927851487487967304) (lf 1677910037) (lf 1677910037)) (node (lf 35737953558553) (lf 1008906378532012076) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 8707628889501600137224) (lf 1777753) (lf 1777753)) (node (lf 3309861) (lf 134152364458034) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 83570937135128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356146207) (lf 1008901980485681198) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 6567779561946705330196) (lf 876647) (lf 876647)) (lf 3473751)) (node (node (lf 128654538793122) (lf 8264898036627138740254) (lf 128654538793122) (lf 128654538793122)) (node (lf 1630403) (lf 1144016568390189114) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 1062939679261163556) (lf 16846250155) (lf 16846250155)) (lf 927848735823216664))) (node (node (node (lf 9961448981879698046982) (lf 95668451344430) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1089971177395601554) (lf 7084369471799921393704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1712335) (lf 140752455073840) (lf 1712335) (lf 1712335)) (node (lf 208915397443676) (lf 8781713122063677227050) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1269787) (lf 954876381639639118) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 1144019866924613676) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564270233) (lf 1062924286098374664) (lf 14564270233) (lf 14564270233)) (node (lf 3391797) (lf 1098992670636376120) (lf 3391797) (lf 3391797))) (node (node (lf 22542605918217) (lf 8264961083723387158552) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691405487) (lf 837769594302578742) (lf 106115691405487) (lf 106115691405487)) (node (lf 8929278100447367282850) (lf 134150351192084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309929)) (node (node (lf 26941189349415) (lf 7084333437505344225310) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (node (lf 140203773255855) (lf 1099008062457217060) (lf 140203773255855) (lf 140203773255855)) (lf 878307491057238046))) (node (node (node (lf 1450121) (lf 107214598504502) (lf 1450121) (lf 1450121)) (node (lf 1387141674337337364) (lf 900812289551695912) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 134704470204565) (lf 140751649882174) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099197104318) (lf 936845484885508144) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031887) (lf 139651063988344) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576050203) (lf 116556286296108) (lf 34638576050203) (lf 34638576050203)) (node (lf 2056415) (lf 8707908112678497615880) (lf 2056415) (lf 2056415)) (node (lf 3309887) (lf 1071971067906097212) (lf 3309887) (lf 3309887))) (node (node (lf 57727649128457) (lf 864774699392434200) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551833775) (lf 100063611813942) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443547813) (lf 7010528450110397169700) (lf 16443547813) (lf 16443547813)) (lf 3375485)) (node (node (lf 61026049777679) (lf 7600896314765679738910) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 954873080219074632) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248886993) (lf 1153019372282200102) (lf 17248886993) (lf 17248886993)) (lf 878297596123529256))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927833893154439208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 7379562407478526738462) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769540) (lf 954876376337989708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071986469257216176) (lf 855775192826740774) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10403094675) (lf 900827140340645946) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 927833887450169384) (lf 34638307680279) (lf 34638307680279)) (node (lf 729171) (lf 6051171642093026263048) (lf 729171) (lf 729171)) (node (lf 141304358772929) (lf 140749300006960) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191210140077751713934) (lf 6862900447727854010392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528610987) (lf 6863008546213539004462) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 6789140487533087719438) (lf 2056347) (lf 2056347)) (node (lf 3522881) (lf 140753058463804) (lf 3522881) (lf 3522881))) (node (node (lf 97318121824393) (lf 8265042148516679974936) (lf 97318121824393) (lf 97318121824393)) (node (lf 9371810785588751548574) (lf 954863184614424630) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16040927463) (lf 1153014974101405732) (lf 16040927463) (lf 16040927463)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 10939367468) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365801) (lf 1144001175227039774) (lf 26941189365801) (lf 26941189365801)) (node (lf 12249052440094493458500) (lf 1004417075240370184) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8523817079) (lf 7674638261661448142890) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691241495) (lf 927848738507571264) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 927837185984806956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 1153011673687425032) (lf 1777815) (lf 1777815)) (node (lf 3522841) (lf 1099009162774167600) (lf 3522841) (lf 3522841))) (node (node (lf 3020234789) (lf 756688308335345688) (lf 3020234789) (lf 3020234789)) (node (lf 532541) (lf 864786791067549742) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 134149948538894) (lf 1843423) (lf 1843423)) (node (lf 3457359) (lf 1098992671441682500) (lf 3457359) (lf 3457359))) (node (node (lf 8560081976655523119240) (lf 9371954879332323426328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744825) (lf 9371846811632964010042) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 1098976176619536420) (lf 7449976939) (lf 7449976939)) (lf 819744752580083736))) (node (node (node (lf 110511187370119) (lf 864786796906020910) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953460905) (lf 92364077367336) (lf 12953460905) (lf 12953460905)) (node (lf 44535523156041) (lf 140748629106726) (lf 44535523156041) (lf 44535523156041)) (node (lf 1693419987324829752) (lf 140748897353770) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 84628054252196339615170568) (lf 109962102505544) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543145) (lf 927843783054671916) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 7674638242969750470664) (lf 6510288969) (lf 6510288969)) (node (lf 3162411) (lf 855785088431390776) (lf 3162411) (lf 3162411))) (node (node (lf 100616656707719) (lf 7379481339386699038744) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216705591) (lf 954858786567913518) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 6494019607249497178132) (lf 1876163) (lf 1876163)) (lf 3318163)) (node (node (lf 59926672416811) (lf 837756396002181150) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377215173) (lf 900825486644019264) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906717924) (lf 1153025969217847332) (lf 15906717924) (lf 15906717924)) (lf 107212585238552))) (node (node (node (lf 11745222791) (lf 878304194132918326) (lf 11745222791) (lf 11745222791)) (node (lf 3825623061) (lf 9371765736944066543656) (lf 3825623061) (lf 3825623061)) (node (lf 1745107) (lf 140749837066296) (lf 1745107) (lf 1745107)) (node (lf 208914457788476) (lf 801737494722134064) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10671579283) (lf 1008922875703066708) (lf 10671579283) (lf 10671579283)) (node (lf 105565532897432) (lf 109959216431148) (lf 105565532897432) (lf 105565532897432)) (node (lf 761883) (lf 7674701293364533772296) (lf 761883) (lf 761883)) (node (lf 3408183) (lf 1062953972912341052) (lf 3408183) (lf 3408183))) (node (node (lf 31338833174537) (lf 837753098675372056) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117047) (lf 8265006136212335362102) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693637) (lf 6272640672762163413028) (lf 7315693637) (lf 7315693637)) (lf 3342703)) (node (node (lf 26941189316623) (lf 7084369466302363254814) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 1144019866925072448) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248936169) (lf 765703200144965670) (lf 17248936169) (lf 17248936169)) (lf 954852741804097566)))) (node (node (node (node (lf 1335443) (lf 107213658980392) (lf 1335443) (lf 1335443)) (node (lf 105015105904783) (lf 8265006123018195828766) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262142083443769480) (lf 1144030862041055308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577896691) (lf 1062940778772791334) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 927848738104918074) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 927833890268758056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 639585917903945736) (lf 729111) (lf 729111)) (node (lf 3293443) (lf 7674728336952530599984) (lf 3293443) (lf 3293443))) (node (node (lf 6510092313) (lf 7600770210677578252312) (lf 6510092313) (lf 6510092313)) (node (lf 1126004372998078634) (lf 7600878309163263246382) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321741) (lf 747675607495917582) (lf 6510321741) (lf 6510321741)) (node (lf 3293509) (lf 134156391399484) (lf 3293509) (lf 3293509))) (node (node (lf 128104447402121) (lf 954846689524023320) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 1144014369366933558) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 7010555471708161441828) (lf 16040911015) (lf 16040911015)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 116559171977260) (lf 11208417415) (lf 11208417415)) (node (lf 11215908654132681343016) (lf 9371873817837565493278) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929465414) (lf 950356289404665892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798647) (lf 801734196187250730) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282175639) (lf 1008913531800387648) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 1144009971319816236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 7674593206973476683784) (lf 1827015) (lf 1827015)) (node (lf 3522847) (lf 7674674294856513683506) (lf 3522847) (lf 3522847))) (node (node (lf 125355601207458) (lf 837753097467297816) (lf 125355601207458) (lf 125355601207458)) (node (lf 35738356244535) (lf 864786794020339758) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 8781532962685419290638) (lf 1843297) (lf 1843297)) (node (lf 3391829) (lf 8707908152260916215888) (lf 3391829) (lf 3391829))) (node (node (lf 90067113590792198824411146) (lf 6715371534432717832222) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1153027620231119024) (lf 1144016568389828666) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040960235) (lf 8707691955289546227748) (lf 16040960235) (lf 16040960235)) (lf 864780748853870616))) (node (node (node (lf 13490266249) (lf 107214061273134) (lf 13490266249) (lf 13490266249)) (node (lf 3959873587) (lf 92367030157352) (lf 3959873587) (lf 3959873587)) (node (lf 1513254010252525640) (lf 134154579951658) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523833403) (lf 7674728333653995716650) (lf 8523833403) (lf 8523833403))) (node (node (lf 119309428007049) (lf 116559171977292) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639529) (lf 1144016568389681196) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 7674647250169005228040) (lf 5973286937) (lf 5973286937)) (node (lf 3457325) (lf 1071957873766400056) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707362447522) (lf 9371729699350954491928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638307647519) (lf 1144009971320422446) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 6789203541226405904404) (lf 1892547) (lf 1892547)) (lf 3473761)) (node (node (lf 33538393350181) (lf 927828389891768350) (lf 33538393350181) (lf 33538393350181)) (node (lf 125358554259650) (lf 1008911876090331200) (lf 125358554259650) (lf 125358554259650)) (node (lf 17114718443) (lf 8560226089090658467876) (lf 17114718443) (lf 17114718443)) (lf 107212987269150))) (node (node (node (lf 13892968591) (lf 900827140072210486) (lf 13892968591) (lf 13892968591)) (node (lf 4094107685) (lf 8264979106917989695528) (lf 4094107685) (lf 4094107685)) (node (lf 1744981) (lf 129757338239036) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 7010591507102250238000) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1810581) (lf 1144030864524427348) (lf 1810581) (lf 1810581)) (node (lf 1531963) (lf 8053686316) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 8707745983091911983112) (lf 1007643) (lf 1007643)) (node (lf 3391803) (lf 1044942872669356092) (lf 3391803) (lf 3391803))) (node (node (lf 26940786647049) (lf 837753101628162072) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015911309487) (lf 7600959378354602573878) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443580645) (lf 7674593222366639472676) (lf 16443580645) (lf 16443580645)) (lf 3408249)) (node (node (lf 61026184060943) (lf 7822239229252087496734) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 109959216463944) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248936113) (lf 6789194543922755797030) (lf 17248936113) (lf 17248936113)) (lf 89620801847326)))) (node (node (node (node (lf 4630585349) (lf 100066497314860) (lf 4630585349) (lf 4630585349)) (node (lf 131404458746023) (lf 7600959365160463040542) (lf 131404458746023) (lf 131404458746023)) (node (lf 5167996939) (lf 8265096221399022469198) (lf 5167996939) (lf 5167996939)) (node (lf 16846315699) (lf 8560226090190170095654) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876947) (lf 1008913531397734458) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669491) (lf 1008898683561574440) (lf 135802102669491) (lf 135802102669491)) (node (lf 974919) (lf 6125057697579801018376) (lf 974919) (lf 974919)) (node (lf 3293449) (lf 1153029268558086192) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 9371657641756916432920) (lf 303139) (lf 303139)) (node (lf 9224227823600260169882) (lf 9371765740242601426990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761933) (lf 765690006005432334) (lf 761933) (lf 761933)) (node (lf 3375437) (lf 8560172060188781084734) (lf 3375437) (lf 3375437))) (node (node (lf 101716168319113) (lf 7822347312344609701912) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356228145) (lf 8265006138411358617658) (lf 35738356228145) (lf 35738356228145)) (node (lf 66527500509225) (lf 8707655926492527198244) (lf 66527500509225) (lf 66527500509225)) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 10939727916) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381414440) (lf 1008893186003435550) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 100949364644899552838074382) (lf 122606552842276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114783927) (lf 8707691958588081111082) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 1144021520621748288) (lf 12282224791) (lf 12282224791)) (node (lf 3825655833) (lf 100060658843692) (lf 3825655833) (lf 3825655833)) (node (lf 1630359) (lf 7231889363602151653384) (lf 1630359) (lf 1630359)) (node (lf 3178789) (lf 882803388063383602) (lf 3178789) (lf 3178789))) (node (node (lf 30239724216359) (lf 927825091356885016) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211759) (lf 8265042160611307880494) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564942032) (lf 1153051256509267982) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3539285) (lf 140753864851564) (lf 3539285) (lf 3539285))) (node (node (lf 129205167055019) (lf 756691603917439006) (lf 129205167055019) (lf 129205167055019)) (node (lf 140750441873584) (lf 9371900854828492554298) (lf 140750441873584) (lf 140750441873584)) (node (lf 16846282987) (lf 882795691481989156) (lf 16846282987) (lf 16846282987)) (lf 89620398833688))) (node (node (node (lf 5033287691) (lf 954870335063883822) (lf 5033287691) (lf 5033287691)) (node (lf 133603213598867) (lf 7379481348182792060968) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448521) (lf 1044957720908464176) (lf 14027448521) (lf 14027448521)) (node (lf 16846315707) (lf 8707800044979138199594) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 13087211596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023577) (lf 954868679756480556) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 882780298319200264) (lf 14564368537) (lf 14564368537)) (node (lf 3260721) (lf 1098982775031578680) (lf 3260721) (lf 3260721))) (node (node (lf 1384489) (lf 819738700165857304) (lf 1384489) (lf 1384489)) (node (lf 96111964126363120197550110) (lf 7600896327959819272246) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925283) (lf 828743699323617300) (lf 1925283) (lf 1925283)) (lf 3309923)) (node (node (lf 11068532865974057410602) (lf 1144001175226777630) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15503794375) (lf 8265069192104676802624) (lf 15503794375) (lf 15503794375)) (node (lf 17114718415) (lf 8781695104366632828964) (lf 17114718415) (lf 17114718415)) (lf 837759151492251678))) (node (node (node (lf 1712271) (lf 954870335600754742) (lf 1712271) (lf 1712271)) (node (lf 1387141674337452068) (lf 864783492532666408) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 12544182333624451366932) (lf 17181696060) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204310388927) (lf 1153022671488221232) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 1144037461594194016) (lf 4228112407) (lf 4228112407)) (node (lf 33539064487963) (lf 113257751363628) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810635) (lf 8781587002582412951560) (lf 1810635) (lf 1810635)) (node (lf 3162431) (lf 140750642249788) (lf 3162431) (lf 3162431))) (node (node (lf 57727112224777) (lf 7600923333064909127704) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551866543) (lf 9371846809433940754486) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676933) (lf 6494019616045590200356) (lf 15906676933) (lf 15906676933)) (lf 3539321)) (node (node (lf 61027123585067) (lf 7084387480700872769566) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135164195684672269221896) (lf 927851482454802504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17248919761) (lf 1098975077242109990) (lf 17248919761) (lf 17248919761)) (lf 92369915838504)))) (node (node (node (node (lf 2617319431) (lf 105564055535660) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 9371846796239801221150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162635) (lf 9371954912317672259668) (lf 59928820162635) (lf 59928820162635)) (node (lf 134706416615636) (lf 6567833617236861780010) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 116558434312338) (lf 900825489529700416) (lf 116558434312338) (lf 116558434312338)) (node (lf 101717107859607) (lf 837765192095219756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 7231862342004387381256) (lf 1777875) (lf 1777875)) (node (lf 3375385) (lf 1153035865627951152) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 7084306412609045069848) (lf 1368227) (lf 1368227)) (node (lf 4094124077) (lf 7822257252446690033710) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 828740400788733966) (lf 794719) (lf 794719)) (node (lf 3490125) (lf 1153051259730493502) (lf 3490125) (lf 3490125))) (node (node (lf 128105521225897) (lf 8265096191712208519192) (lf 128105521225897) (lf 128105521225897)) (node (lf 4362575921) (lf 7600959380553625829434) (lf 4362575921) (lf 4362575921)) (node (lf 15638241481) (lf 6789203550022498926628) (lf 15638241481) (lf 15638241481)) (lf 89620398571544))) (node (node (node (lf 9740205152083657170948) (lf 819750800632234030) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12953460911) (lf 819747494782402600) (lf 12953460911) (lf 12953460911)) (node (lf 8781650092566125297806) (lf 140751649669156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1693419988264484920) (lf 1044928579018129450) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 13745439023113) (lf 954873083104755784) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023607) (lf 100063611633708) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 1153014972222357512) (lf 6510288981) (lf 6510288981)) (node (lf 3326245) (lf 140749434224690) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120682653817520134) (lf 1143997876691894296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956079) (lf 7822347324439237607470) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 6789140490831622602772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135)) (node (node (lf 128655344099490) (lf 756691606870229022) (lf 128655344099490) (lf 128655344099490)) (node (lf 1663171) (lf 900825483691229248) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 1071946878650122276) (lf 15772246187) (lf 15772246187)) (lf 1008913529116033048))) (node (node (node (lf 9961593105863866925062) (lf 107214061633582) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1089973376418857106) (lf 819747496258879528) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101206729) (lf 101160640282680) (lf 15101206729) (lf 15101206729)) (node (lf 208915397443644) (lf 1099008062859870250) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 3959676955) (lf 954876383787122766) (lf 3959676955) (lf 3959676955)) (node (lf 101717107875993) (lf 109956263641132) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627771322520) (lf 1071931485487333384) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3424565) (lf 1153035866164822072) (lf 3424565) (lf 3424565))) (node (node (lf 57727112241189) (lf 819738703118647320) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405471) (lf 9371783759039157452854) (lf 106115691405471) (lf 106115691405471)) (node (lf 1876069) (lf 140747420958740) (lf 1876069) (lf 1876069)) (lf 3342697)) (node (node (lf 34637904994347) (lf 7379481342685233922078) (lf 34637904994347) (lf 34637904994347)) (node (lf 8486430125394151096454) (lf 954868682172563520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372022478413690945710) (lf 1153051257985663012) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 900809546275553310))) (node (node (node (lf 1712265) (lf 1144014371850010678) (lf 1712265) (lf 1712265)) (node (lf 1499191) (lf 7600959370658021179432) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 140753327775852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445881518900173848766) (lf 1044931877553012784) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999886538786652302) (lf 6198817661073102192664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178124558541550665754) (lf 1144030862041055276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056403) (lf 1153051256106614792) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 134154377887804) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999369) (lf 9371810764144247308312) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200551833759) (lf 1144014369366573110) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 7674611236765148987428) (lf 15369543845) (lf 15369543845)) (lf 3391869)) (node (node (lf 61027123585039) (lf 7822257243650597011486) (lf 61027123585039) (lf 61027123585039)) (node (lf 128106595147913) (lf 9371900862525073948744) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248886961) (lf 828753594928267302) (lf 17248886961) (lf 17248886961)) (lf 837761900606865448))))))
set_option maxRecDepth 524288 in
private def p28730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186a2c4c5530c3514f666c8003199e3e341348ca08a773ecc35c41af8b1606ba117c5750b8d06c62da81bc80073e34650800319a209bc66c41af805605520cfc1231f5d0506044813982460962001c13900060eac67d40039f1a000c7c140198af6186a001c53d19b23e34650814119d6162465c81c9184e309409c80190a7a050467585891972048c7eb8293195e0a446738f8919b209fc1778f8d1942045c0d887790d6e000c1178cf3033e3f2a001cf8d1942045c00181af0d921dec37c853a8b1315dc7c541418a7a33647eb8293195e0a44673827f02723e3465081170036050465c81c90b121adc3bc81b18d821b1c0d84589845e17d4679414182463f5c1498caf0522339c7c4853d19b2006413f82ef02723e3465081170b6a14ec0de86fb00ea08143b58c9119ee1b0c0a0453d99ea3f5c00c8291052a04e466c8f8d194207546738c2700ea3d34648839501f2272229dc07519220e5407c835688fb048c30b825c879b1d1c387422f9f1a32842b2811702523f0c11743938a8a154c2e3422f82be32ba0fdc5750c35006600c8cf31f4e33e200cc1231fa63e34650856502720e4c66c83a519ce08bc091827f052632bc2c1815f00321adc3bc81fa80333e346508117003204a20fdcf8d1942045c36086c7027606c40ed81fa872708bc0918f8d1942045c7ea827f05220a4c6738caf00320e4c67985650b06057c09486b70ef21b0409d81db03e207ee0fd8fb119710e4e7ea8297052a04e40918c25184e067c67c86131f2615bc044861f05da147426b8589090100660918f8d1942006464a80891f2633e2117c1231f1a32841178cb903923362117ccd91f1a32840ea8f9d19e905062c28021028106c60f882f3036206bc29e8005028107061ec80128273331c7c68ca10272056465781570526048c0b88cf30b16054c017803100123094613825d0a8a185425d82e909ba169209cccc702720a4c11782ef0726070465c8fa91fa23e3465081c303b6048c08b8f3d079a325467b8019043204a464886b700aa1de436381ae8383331c09c822f0726076c7c68ca10412339c66c81cf03810e4e177829302463e346508fd1072605340aa818d0b1e33cc67b8565079a32e41818cd919ce073c0f681c0879b048c7c68ca1022e070c0f185ad03621b2c3b586bb0252006479e8c9487270a4c091800904b908be09c82931fa907061e683930d723ecc1174139998e048c657813903b63de40f481e519ee339c2dd8303038104e666381390ef21adc66c83cd9f1a328408b81cf19f2184c1e68cf50ad204a47c1801b19d615ec23e861e879b048c3098fcd1f1a328408b8c25184e15d429d81291f0615ac2b28f3d19d633cc14b83bb08fa3dbc1e6453b8aea3e34650801b003233ac7e38c94827332bc6638fd70d823e34650811704fe3f3c14881390a76339c0008fd902521ae43bd86d319b20e4c1174fd99f1a3f646504fd782463f5c7e8825c9fb3073c66c4fd79f1a02247c14fd582463f4e12d8fd18c2633e27e7cf8d1942045c13f8293195e056409d4fcd852a022c12e4fcb8ae20b941768295052e03342c4cf6f097616242d24fa78ade3e9a7e4c4d509753ea62af8fa89f8f11f43114fc58062054a7e1c11f1f1a328466c8f8304d2333c67c82930c263cf2075c0eb00253f062bc81329f7f15cc0994fbd8f1a1db27ddc5bd0a113ee631c82348d4f3eb42e346918d221a9a7dbc57902590f3e1dd83ce9f6b00ac0a84fb38ef61b4a7d8cf5319ed04b608e812c9f5f02247c947638ef21b02098c11d0afa04c2359c7630d653eb62d885b30a1118e636087790da1052e2ae80130296157400986391f5702e4156468d8d8e1a3436882309f5333e47d3c6130c353e963bd86c89f1307c47c48cb89f4703941884f8983b607ec7c44fa18afa04ce08e813295432a8411e824114852a86550824714793e7e1dd857f07953e762da81be9f3704742b9812c9f1b04747c64f9980120f6404f84dd081d3e5e26a8f958a3a120a386c76b0e193e4e309825e8407080c0dc412b823a04aa097c11d0afe04ba7c8c76b0d753e3e2df81be9f1b33e42be81329f1716d42e34f8999ee3e1e2dd81bc9f0b146426985328d531e343544f839942336413a8c949f030b5415f82d712393dfe09180e301ca097a7bec01f0b0604f27bdc6130ade1862381c7710ee61c0a7bcccaf198e077465c445f8a4e136422f85329eef01947b84f758a4e119c26984ba9ee705940ac8ca29ee3038407f4f5b8a523d6a7b7c40107fa12ea7b6c5bd0379104632c86570ab9041e083801288171044251840a9ed70eec23e857b079d3da608e857f026516e62dc85b70a11035e26e80d69ecf038c0094f6589ba03627b1c74b1ec31e043974f5f8f021d2a7aec415084d3d6e1ea84409eb3195433e4f578caa185c12f4f55995233040b48cc89ea716ec0e0430f8d5a1d4c3ca40db837206f407285bd0b7e1422068c0db094e0342186c30f0a0e0c327a8c5810b5a1732083c0b101ce041a7a7c21902a93d3607481009e970acc1978f49849e0a327a3c24f063209e27a2c4d1058a190279fc0d301aa012c17244e189c228445f1810b12f9138679f8a3702122692244c4650912138423a4f4381c204027a0cf4105920adc5b44f4192fa0acc4af4f3f821e043448a4f3d8112097279dc1170251) (ReplayFast.packedGroup 6 0x14b47a64f559bea05fc7aa4f97826e0a3a3bfc641054f0a9c3bf47019f061c0267cc2590c810a9e3c0876e854b0a9425c82a694a319341908660949f1a141d84a4d813a02bc26b80d4949713e427d8310948f119423a4a458a5a33e2521c06701051be61b986f8948313ec2798fd2935701347b249198f021fe6397809308e9095652089ab04aa24640858a4d14a2042452187f78a4e1a24803425584aa404212ccf610edd095612c80af148226ac3fb87f9021a290c16e8f97093e135c26e8a4b148a293c06880411ece01fc0098a470792023412a83c3089a18747934a4f949e3e5c26b8a4b0a1a13745228a41135613242928fdf0e5e1e043a58531089a291a7fbc04100253fce12583b69f2f29044d5810d1486096416e80af0fee1fe406a8ffd01b1294652089ab0a4a293c285851b0a3a29345258a470992042c232891914a2137452283c3089a11c47b1853094a329044d5851b149a043452182590216246416e80af149e1324523850b0a4a035406c8fdf009a1cbc5228781089a1d2c2984a4184b2293c29680e11ffe02dc0808a431fee0cb41bf8a4114a2148c313864f0cda1e2c3c6876d1f2e246426882d70c813e5e7cb8a4d0a3614b412c80b70fee1fe426d8fcb0a653f4616586409f9714b407080ff1eee01ec7d380d29f2f14b412c80b701c204047ff8a4301fe1fdc3fc810f12323ddc7d3807300260344236829101192a863138cf69493119c7cb4a3f851a1bbe17f86e70dd31e04377425984b2293428d8527154226ac5248a4f147e18a4374891909a2117c5228f450eda1dbc3c687810f161cbc75b8a510d0e14d42698a471496145c7d8c465078611c275bc64b1f5d1ba612c8a4d0a36149c51f8aa11356029c5248a4f09b614d43438a510c960d4c7d787910ee61ba48028259149a2924293851b09b614d43438a51154226ac51f864b1f5e1e2c3c6872d149e03c47d8808f149628f623284c30a2a11d2372c78d0dc9096655089ab021624647e58a3f0fee1fe451e80f101ca038c5208013148e02b402080d309ae137412c8a4b148a0f24190824f07863ada7e5ca4f099228fc3148ff30e5e0ae43c0876f0c8128f67e88a51154226ac0858919147e029c52484f909f63f2c3c686e520160cb41a78a3d047e406e34283b2a01729245278a3f0c520ae47a4828d148209341b083109f97293c28e8a4b08ca291c28884c9147e18a43fb87f90eda1cb43208ff308e20ac41e18fcb09ba29127e8caa11356042c48c8a3f0c963ebc3c5878d0e5a3fcc3be8525149e132428887490a623f443c887730dd20d4c05380f1200b03947a48a409fe714447ef4fd18a22293c264851d1496291c232847108461972550ca49154229447f480b1016a1fdc3fc80129d5b093c7564aa19fa229343fc87f714923f5c48c838f149e28fc3148f450eda1e343c59005065a0d443448aa107653f5e28d80e10a5a02ac26d8f431ee214d41d38fd701e13f46325852301c2293c51f86291fa224647f9866d20161e2a7f9c52d1fe53f462888a4f0992192c291852d147e18a40558f43065a19b43c5878d0e5a1d2429880e11fa2292c80cc51d1f613f462888fd09f7b19047de86e4a02f3f143b6501587a61ce63c68739093918d631886350ab93e562338f948e0f1c243835013811e03c2524ca43149226ac084810d12324046526900f89b64026293851b08c614ca524d00914922932806c7930e4f1da43934a498a3614b45278a3f0c52117c52284cd08c61c3c2998a4b094e136c2328f71123201b40528a490a420f4c24e873920171e343b68f44a01314b451f8a4f14860afc31487f70ff2147c264810f123202ac7bb8f7100da292480484d709ba292c522850d089614c43a887530eea1902804cfa705ca03527a4c62905723d22803c4630a6d40162918a4f0c52192c33650038a5a0de47a6500186b60eb27ffc0e11fa93ff60208fa69ff711742204ff98a5a3fe2258c4b109723fe61af8f4c8d5f1c243574ff786e23d327fac07b01b13fce1968351020601ac51e4ff1851a3fbe3b986e88d471dcc3514fed8bae10ea7f5c52b06da19ec28381009fd314ac1b68f429fcf194c328855c9fcb14ac32a83790d013f8e036843c8907119c241447f88ce11fa7f0c7530ea13f7e047809d1496119425f84749fbb193418e86609fb7093c75a4fd9856e0a327ebc0d900463e9a7e8c4bf08ca11d4238808f1fa13f5629683651fa702dc0804fd1888a14b407080f109ee291c1e18449148a292403683d508793dde05a8f769f9f146c07846eb8e121baa7e6c327184d33ae675872e9f97035405480ad00253f1e3a48fc58f1a1e2a7e1c5230c5a0cec3364fb381d214b47a68311016202dc12e4fb1813a03c27d7c5230c5a0d4c3364fa98c5a0cec67b4fa7812e004a7c4c3d5081d3e0e3c0877e8e631cc433087730f053de612782789edf1cbc7afc7810e2533ee3b9873099f30dc405b8f4c99ef148c3258c270cda33ce3bf8ceb8f021e3a667cf5f0efd1ab63a986ac995f1d443a98774992b02bc31b82a8984f192c3304c2581563d32387c5271f0904a600d81288df7135428e84808d8308347c3459380761b043bc86928b23164c2c884ba8df31954365c6370cf51b2608f85931f891b1e2da856d0b8d1a963a986a48d87088c35dc5bb037f04840df46b78a9a)) (q (ReplayFast.packedGroup 6 0x1dd42e050118c96189c3354f7d861614227b7cfaf202e3d1256ec54d0c3127267b784708c6b40d423845b98c6a19e221cc5b90872106a498c2c5202111d61e9843080072b4c4e48003088a1c3c56b851308ea24c4124870f15ae2b6c262851b200e117c3418ad11efa2b72059c0b901653df67be86270c961cb47b08cfb1f8a1dbc3c185c18cd618f432e85c90b2a17043034f7d8a2a3df423849c98006111423a893115b20924569844d08922b4456a804f1392020a7b1c64b0cb92ace7b18470939301b455940038006118c4e44425878611cc212904d8e3a1cca825c6e51e91403621a900d0cdd27264988ad902162724001881f104240fe7bb903ea093021c07f503f80ee1d447b850378c4e40b6325866ca04f129c7b84fed8a3a120424186238af60f2a001c93100060b4456d40039262000c56d8623000624c43878fec9ff709642384f7d87862b4a311c70f15ae131428a8a471ec21dbc28d85370c82189c3418adc8c3b188c2a2861c9ee7146c29940039262207c4108ad900063dcc4e480e11eee40fc2658f8680073df44988ad9103e2084047810b000627227f6c09315ad14ee79d853b046d3df656c8f7d15ae3dcc4e48821103e3eae7bb80e120793e5e11d80829efb2b6449884cb1efa3e1e28685311ec6291a7bec0c112613dce0858930800703847bb8edf0026000c29fc0b101190be617c8740800f001c29f4f4f8c9e19b27a3c57107951e360a182ac8f03051c7d5477b882a10ba013c0b9004e12ea059c0b300251de6212842f0e421c5a3b9c4d7206d1dc62889026820f14b408340db8242036a3b5c4dd20591da63168f968ecf0acc7a3475f88aa3fb23abc5291ff504a62b581288ea704847c3474782c63dca384c16b1ef90f1608f8f4e827b046409e413b823204ea0d9c11b036506d608d81b487730ee41e2447788ca11da218c521086111c623284708a63147c298466d8a4619b207dc52501f519be291866e8cd7148c33546738a4619ca21bc521086d10d62908434885f148421744338a4210ca37ac7090de91b8e38486e289e31d4c278473f8ea61cfa34ac76b0d291c2e3bd870a8d731dec35c471d8ed21c72367c7690d9d1cee3b9873a8e8b1dcc3b846df8ee61b7a39ec7810e791c663c087188dbb1e0436e47418f1a1d02376c78d0dd91bfe37f87668e871bfc3af472b8dfe1caa388c6ff0e211ad63a386b48d3b1d1c34e46978e8e1a5a37bc7790ded1a6e3bc869a8a7f1d5c29f44f18e8a13c23a0c74109e11cf63a184f0893b1cf424e473b8e76127239fc73f093904fe2c18119027d411e18181b8a08b0384811c0ab020119c629186709e8b18a47a24fb589ba408a37dc4670df506be08f81ae9f27047c7da46c182421b027bbc52d1eed3dc62968f709f1b048c7c94f6d82423db27acc52b1eb13d5e0918f569ea704847a9408d88da02320a9c11f02a5055608f8154837304840dc45378a4e14da299c5270a65054608f8150829f047c0a7414d823e0532242c46709091206233848088370efc20d43c987760f221e5c3bb079510f6294843c8a73149c29c43df877a0f7a0ddc121037506f609081bc887f14a421f443b8a5210ea220c5290881110e29484428d0314ac34046798a5619e233ec52b0cf932867c68ca084bf048c12f42618246098212ec12304b9096e091825a9e7b048c79e41058a5a041207fc52d01fd040629681008cf714ac33d467f8a5619fa7cec1211f393e3e0908f8ea087004c7d389198152034a23ac91908e9401e28d90068a6b146c29384d90a692466498825512322b6a7c2c51b08bd246626882d90a36149c22f846315a23e142cb8ad708ca145432389190edd41061968f438a5a3d0a76fc52d1eee01cc00980b11ee133461ea8457081d319e004809e9567042c4e44a4180d603a41ba81038a5a040a23ac2ed08e91fe680b86408e5f14ac397447584aa24c456d8ad9103e20846688c670d1614ac23a8ad7021627240708f7720791d46058801288eb14ac28882d90996147c232810b08ea27243fc85310ea21d4c3ba86410c522acc1bf8a4098cf2b6c12a82d918ce31a440f8821021627240708f7708c23b7c3fc8475207f40f456b4cd58a22192c31390268ff313dc7f18ad308922b5223ac10b1392038428884cb08ea2b743fc87810ede19043148ab30e5f02dc1bf8f4288eb144431386410ede03c43c0808f0e5e11d2668c25512622b6c16c8ad915a2165c01b810b139214b47bb805319aa334c2fe8cd1089a2b4a81ec51d01e240ee04d8012a07314a41ea84baa06f035406c80991fed40d61e08408a0670ffc25d471f8f0e1d4c38f50318e6a1e1a7afc3d31eba0fdc7af8718a05f04dc70946a18e5e126c3c086a1018d40b6230804d01a612dc20750278992409a815c2a70cc140a62ba860ca04f1dfc33047038e060e8a812c70707451c563b98714a04702ac02680d2a043111c576478b8f1a148c3c5866ca03f193c29183470c5a19b2803c527200d3f8e29683d508ae3f8a80ec2c3202318a432246cb8a5a0dfc365447388ca11ca347c5270a69001e00387470d1d402e026846101051be629586f8a00b189431484bb015e2aca7fec0d3015e0b927f6c3d51fd93f7e20484b701a51cd63a987348e431e3439041b1824206c27cbc3511f2d30961bc852b18493f4e2968c249e9b) (ReplayFast.packedGroup 6 0x27fa85bc64b147642e2846cf69034d1a7e0e181d1039e3902321c1c903963a02244c0e1216d0fae26490f887cf11941f3872d0e6e3d8439c86910ede031c1f5864288ef01bc04143e788ca122423b83e7018e1a7c34887390eee42321f3c3e707e2440639c876d0c8543fe7f78791203d43f67e38530a1f7029c0528914a1f3130c268899ea1ef144c52350f58a1a291a7bcc31f1ef143c64d084cb183943ae4ea90e5821624f208dc11b038604a2866c1c9039e38b27f8cde11fe23c4a3c5c78b0a6142a62ca81a6984314348334a3ba19a0b8404782db056203bc61090a921da1fdc51d50a985c230841d383a5219a0b6c15890a8a1af130c861c51320cd42a6072809f011203bc1ae861d010a3fe4236808f2152430c18a8c8501b5430e30e835d065a192418390d721b243ac28b8a3b0d1e14dc25e807721ba430c57f50d78a2a130c8338f131d5239943138629038a2b02610c2e1013e02147fc808901de4334072808f05b60ac418886490c3a308485490e50a2a1fdc86b50e5a1d6145c8728b8915fe268c19585c31e8a0a9c33250e5a1e2436c3fb90e4a1e33dbc1a990f1127143ae5bc898f1ede303a854d0a91442145c87750a98a2a43aa239c3c308e530868768c21215228cc48a89d5098a0cac82a90f3a062309a854c61d21e643b408590a9098a41543968cfb1f8a1e0c75b866106562afa879c95f127a0d4c878c32b1dd143be4888a3513de27441958f45054e309a876c5150a2e3032875d0e70c4e18a44fa50e78986419a51dc32d06be439c8748a3b134a2e2c6118a37098a43aa51dc4bf147626a44af891521d7416475b4a3b897e042c51d89f30c9618b482a8ceb0cd943a64d08c1d021628ca873d0d721b2439426490e0a1cb267c60f8b851462438e3258f6ea1c3438408590df1345438651a90df8c9643763fc866ca1b7256c08589eea1b3189c3148b88a1af130c86b90670c4e18a4868810b13e9435e26190cf20cd43567f08530a1a71904657ccaf0a614346313862912c1433e3138629171943361708361213e432e044809ea193195484f867b0c2b185479e50c78c263cf2862c3111eda0c32861c32b1d0a391469390c303c22d22861c32b09861454523873719f61b8c3c1827d03a21992610cc2113522c1460a8515098a415419585c319f61e0c33250bf8656170c78550a388b214da7f8c2691d892d76158814121463fc42628b5d01c242fa851c61d21452d767f8851520aa1cb467d8fc50f0629445de8b5d1d6e280a860c5bf037542fe15881410c3a428c7f884c50a2a41543968cfb1f8a1e0c5288bbd16ba18b43368eb7065a42dc50146eb8dd61e5a85ec4c32177145483350b98c4e023c17082b1216625ac7a28f6f0eda27fc7e2866d065a42de08090b58162027a859d0ab203e3f1436d50b1a162268c5c48bb71e8a42ac3718776a163130c28a9067148e18a467d8b5f215f1e0c52846e18e6a1b82856c3471e9142ae1908f78a1531fdc60e50a7a02e407a5c3cbb5170e2682851c96f0642428a852c77f14a13fc65da8b87970e308480f8347014a093c3168ff10f21428e4af824f1d793e967d286d2a143014416f80af1ec9427e0728ad2a13b0f3c203509b8bb219fa3c5c78b0e914266342893e884b130421250978c9e0d2c336509584ce0bfa849c3bf0a1142461b0908f8bb23d62846c3e50c85422e2eb843aa113128c21d50638bae19fa826c3c31dd92b5e313864095a719541884ad186ce3f9c33d46bf8e221afa259c4db15a5117e2bb83ca8007000c568809d000612cc568851909b61204241857b08be418a56ac3df09752b4e28d868e95a32b5c259851b15a613048448ad095a7000c25984db0a3614cc569845915a92b4e00184b309b6146c299844515ae2b4c82683c308be2b42826c5131eba4134238508988be12ca12cc2590c793fb632687408e77029c75b862d0e761e4240fc2ff0deb1bd43c446af8d5e1dda308c6110c3512ce40f84b30006208604e84d71fd9207e001804d0966000c26b809d103e2084839d07301a5421e15c8640a10b19543405083896a103a840c3d5087541fe02680d0a0fb175c33c507b882a1d0283cc3d30ef540760348012878b00ac1e24ad98b2e4072259c4b315a22b6456b850d097e2b4c559c44d07862acc29850779ec211c283ac04b01a141c67bb8fa6a0df18b4816506d8afe0f3a802c0ab1ee112ce0018ad9009a12ca56dc4b901b11d3e393874e896712cc2d1800309ba2b5c56d844520e1334605580d895b72b4c56b800309ba103c1ea8adb15aa112483744b384aa2b5c28684bf15a612cc8368f610ede2b6c00184dd097e41bc16784490c8e2b542ca8cd08967118428684bf15b6000c26e80d101a60ac425684b3096e4014204864107823fea839c0ad208541c68378ada9f9702ac7e5506f8a1a12fc00185311f0e1d34047874501a6034425684b3096e0ac48028640a0db023c523506b86fe0402834c2d10c812b762a08adca0cf33e4523506581861902831c3cb0901418630b8f3ca0bf40c432e505d8a460294316873f0f2a19aa82dc5d90d0141663c78f61148d16a625c8100800f16a40035057885213ac32e50558a2a024c523505386f2414632a867aa09f132c0498f86a06b126c320471d89d619aa24ecf5d0e3a12722e0c6270c961cec39f87910f06))) (q (q (ReplayFast.packedGroup 6 0x1fdc1f58997213218741f28f23216e189431490d10cfe254433d85b70ca2096c0df90b91d8942de28682b105c2429486d892ea13342641f290b6a1b70cac78950998c3a0f9447389970a1a001c17087f707d6122416d82b107562d74525824d21b642b4320876f0dba3d847c18471213224d41958e8504ee074488850998846199c32e832b0c96426286dc5310e9a1d1432090ad8d0a43421f2c8e7132e143400382e10fee0fac16d82b107ca0d7c1b090ad0126042c5238bb721c227d2856c3e506c20cb4003899705c21fdc1f588e705b60ac48688c21215a437c4b050ad856219043b686e506c20d7c1d3832d21b6245c053861d051a09ac78943e5874e0cb447389970a1a001c17087f707d6122416d82b1215a0f94868910721be25c2883d0d121490f9616d84890fee239c00382e107d6265c1d390ad065a0db41f28fbd12a143be2a9861e9f7b1874315c3211e250f9628682b10c5218ac1f28c208c5718a4852890687cb18a428684650a3e0ac4053862b1f7a0a34135826d21de1ce4317850d0562441c3ba8fe107ca370c0cc8f06a163013c85843e5878216541f28965009e102c2228530a20f18a432050ef8c5243ba7dec6291f7918ae3148fbd0c5543be3b68640a1c33d843b78f44a15b024c30e8d64976f189c610499785c21fdc00388e705b6265c1f582b1176e0d841b69106976f0ac486c90e1065a144485290ad176d438686c90db865a0ac486f50ad86be4382761d01f0dd642b24cbc8e70a22001c30e82e10fee0fac24482db05623b0c86d86290c821db43ba8fc51fc214c4222910716ba13dc8778911131e3adc224844d1346265c8848984a1df1114288810b144211242268a29143243bc884c3d52115441e86d86290a220fac883810b22113b0e28880e11e86245408180f1016a3b0c884911706423574060807319c1445e4498891002544264ad896b21d318a48524b87922a25367bb8012800f001c16d82e111d623b4158894d21d23ddc3a88b86a1d323ac476911e929b001c17087f721d1245607380b10201001e1708489000e2534884861d222e2454170899305b6257c122893d0656170c7428f0b1f82370413681c31d7a391418183b31dd21a141a989a8a22f1f0c3e3911ea21318746ae832b1279253624480070c3a239c16d80931aba0cac4a68ff906be44645ae80b51d87292c12e8123176b1564009494d82162752003c48905c20b6c30e8007012644246ae832b1599001e158895f12de001c190894d074e3c4a4a6c0e112de257c12781031d860d0c035894c91cf1fdc24482e111ce269460e80930c3a35741958b0091cf1fdc17082db07d62ed447388e9222e447c5c2862905622ecc85a8c0a8ea31d447f451178fee0b6c5da8b8505c212245189117223a2eca88bcb850c520fac1588b5d0a16302c88a8afa8d7f1afc1dc4bb585b612243fb91170c3a024c6ae8bb506562af288fcff92232446e05a8012976b18a488b809305c21fdc1f5848905622ed4833850b16b92ed628a8bb48a7f039c29f511785c21fdc1f5848905b62574314911712da447c88d8912a23f25b488e895c9ccf070c733511d81be0c843268feaa237038415880f10a164292761cf431d8602c409c511785c21fdc1f5848916ba142c88b511981623fe288bc2e113220b6c4ae8629056224ec88ac32b2227170c888c641054e199a7bcc32b15f51b8652386e11ef1443e2cd910d8076442e34b875c89631954258867aa1f71c842248433882a10ca855c0b50ea1405603581029fd7093c1a286ef0c553d2626184cd13091f1634387c499f30da403581048f8b16a434787c1894a129c7f545a989f613e41b685a90de70db433d46ad8a424052332c3c30c5f33e4238462b814e3d2204ac0e30123106c284405781c603c2003c46521f61f143e0896f122a093c06f83450a4a1454326832105fe1bc437986ed0dbe3fbc35684f10efa42ac13b8289051a03ec3328095012218ac3178057004215a400351098642357285bc245076542d628b90a4a167146c857c0e101e12d7607280f094772794482832101263572244c7f7216a122451d82e105b60fac85990b716ba27944828515215e41525aec2db05c228ec24490b5216642dc1f5808f22122d6c4ae85150c9a0c8482a8cfb0f062d7433251098a1a291c67d87830a1a29440858950a16f436c5c250b385c212241f590b50c3a0b6c51d8141011e0ac43149109221642cc28890a5021625aa859cbb3216642da885c2b122053d261a28f48a21318a41f59103220f28c44ff91058a224292857ccfb215d440e31490bca1730bec7324653837206fc10986530d0109e652386e104f142ce5d9824f17092ed685e90a517652d7655e85c316f5122624482e105b62ed45ae895f13e6042c3fb8b8a976b28ec170808f056242e45da896f0a2a131452387370dc642d4501810b21661fde28d87f6a173093c85c50f98b86198a85cc61d05b628ec0a090b786423af285ac48905c22d7685a8fe8891328ec17082db09122d72858c5a308c2102a5aed0b10c962d72859d0ab177142c65de864d16b9122651d808f05c20b6c15890b10c4e42f485b848909a242cc4ad44898562023c8588627217a192c32090b30eda3f14336832d069a12244f750b78562023c31390bd0c9628ec17082db16b225ac85b80e11ede) (ReplayFast.packedGroup 6 0x1e1c7f088c10fee23a2460c3bb1bca132429884452322230422688d0a36714543268731236312fc26184c111ea3e1446451af897e46b628a87318e62291a8d5c08f07763794418881d0c9a0c8428a86610f0e1cd452384c31071415e28b905695a703941b08ad2a35337948d3c5590a8e18826f2c51d1bc946963c791a39f06309a8d0c34d206d1466269851908fd467e1dd919d8ab2151c26985192331466e1dd85590a8e135c8ccc61b08fd465e32d85089d7744f46ac82651a8511ee23d84ba992f11848c84747992e3aec3a38d7102de32c2206c3bb077a137420651958be601fc64b8e28860b0c142844e679cce3682758c52b08d20ef431b8eb0a327464c224844d1179464e466844b1171379626b8de4a3230eec1de804d09ba10228c7c45d1d9d4636223904ca29f13748a74ecf877e0ef48454ebb992e33246ca815d1be906560ca8f9a9d6302bc25d4db182161f1a6d2cda51d6236c41348ece9d6309941318dbe9b4b3694758826f1d75460e1ae83b2a14f22941e188aaa0bf236c46583c311e13e1e25f85309a9f145482f8a468cbf197c2728666989713247c34c498b76353a498c4d1214e24c261bc353069a2ac2618cc5b075930b66188c371896073c6164c37838a30da618cc55186207246244c5b83620d747ce4c3da30630f40e781d518b530f661881d3187931762bb83ce9883310463b81cf18b9462e5f385cb17b10316062891e9903320463b81d518811c2609181210629046608c8708a313152c0de51878212249247fc10f11fd461609081bf0aaa004a61bc1c3186d460e6378c5503a230da8c0c543025945fe086895ca2fb043c480517b8212043449d517985320e2a8bbc2990b16053a0cdc573033604b28b7c18f22dd45d634b86bc8daf163c0a942338dae08ca8b9c58b02a545a68b48a12a2e30d345a8516f8b1616ae0128152836716ac0d94c578b1e053a622c02b02992e6e1aa8b9a8b8b169c2e24c43804a053261cc58b02a130a66218c39185205c46224c3982ca056461c4c439862315c0af8c4285f326b452c810b12350bde17b82f8a2db0d0419d833513c945ae1a9834713ed458600f9160a2d30d145cd51678b1e0542118c6d3046145962c0859a94b700840fe916094a7294c52d834d135929a653489b1068229ca8b1c0c5007145862c2813ca2bf01546cf4f218d2a1b52631c13d18a3166c3a186c49867163c7c941f783ee318c628817118650a2e13882731b8107de0fb8c5702ea30c20fbc16d02f630e20efc1df1d1638ac0fb8ea683db36cc77081711ce9077e0ef8f2103c6392a0efc1df03da398a144c28b09360a228aec20b03793cee00a8f3a9f4b00c4015843c9b3f16b40f182311f4a06ca31cc0210c71353e10981bc8c73160c0f382310c7204f2388c03b0e221a6269fcd3f1a9e09d46cf4d3f84d609a469f515b86d240528acc5cb0cdd455e1e9844b08614556085810d12f1454e26d80d4a2a308fc1d6514f809a1dac069859f096e0f3c204514d898e112c2984087810e004a8a5c4c7229314442985073816e0d94082448b8f261e543938fe1085e122c2984483813a147426b8481090615ec1e5804d20e5100e2b88403079539a615a82b7124d38c616782b905a2247270fce1f134a0adc5c54e1f85720b444ae4205840a06f26f6c59704a9379604e84809953048408f81231bda38c46f281e51c3d325e654817102ca05f464b4ca99cd205dc0af8ca89cd339a464d4e299c5238fc6dd81c31cfd38a671481c5039e3602714cd95039238a28a3c24b076545160af81651b19363e7128d8f039239e28a1d143228a37140e98db4a28b073c0e88ee6a287363c74481d51cf145060af81651b1d3c7e40b824f10353a3600382e89c9b093c56646e38e6e1b8c13e4d859b0a37740e38d9a9b8f393474681c3038e371c7e08f1ea27f32bc3224e6982d635a26f6ce6903be07c46f64e699cd207746fd513d9d66369c1398d52878b163c1e2513b8a32134c3474f4f8c4e3d3a89cc50f0a6144de2a4855b0c3544d62a385590c3544ce226853086b316541ac51318a3a11fa897c5d708ba182a896c51d16b944ae22d870ea2531e3c893cf830cb9449630981faa24713e427d8312a24311842d1840ea237192c32090170cd5445e2d9841aa213135420743e987d21ce2883c1bd0b7616d43044d47996603046a350618626418418650e19ece40f286dc9152236041285cc067002542de22a85d70c151d467bb8750a1330d841d94edf80da3b1676f80829477013c2074997809e020a473c35f07651bde327878a8ca3069c2dbc0431ecd1226041846107910f96074810286b3129c25b840c84f70f74034843c800f194417087f7000e0fac4cb88e70b6e0f94244861d0126358417782b1021614345238f610ede1cdc3718bb7071e055c5ae8d5d1496093413d8f4506b21bdc3688d65075635340e782368ca3001c4cb85b70126239c17087f707d614345238f610ede0f9424482db0c3a3d141f5850d0126291c39b86910562042c7b08651018e00d43b78a3b1e86129c25b904f0c8e11142ca83f3081e35741908b528ca302840528f43147516de4738997000e0b843fb83eb05b60ac484c85b70a1a194431486410ede3e0c762868512e2309c856c32b125d3b1628690e88ca3254485690a48b6f0b6c17088e7000e)) (q (ReplayFast.packedGroup 6 0x175c7998d650892024c514449185a2124452486fb225a0f1c4f284c90a1e429452886110c4a189c3c389f51fc241f489c844913d912461688e8d13de024c30e8d58875f0ebc085896b08ce135452486fb225a0eec1e384c90a1e147c30d8ad124a62674313864b244a25a420a84490a621e2c3a480f901ea1c843a08491086126762879257133a43563c3844921a9494e319855b207125ae92d846104961324287861d24ba494c912925f12d548969128a50a4bf192c313851f247e24bc06f925ea4a7143c28f89711346494c92b525f869a10843c79036a4bb0d9c34286370cfe0ed42e785d705b606fc0958de11e663aa47328449038624da6e3c3491b8d496e125921124a2400430e82b102561324287851f24b6189c32590df236a190407a832b0ede108449c525b925224fc92cc127065637021d7c3af14921bec89683c7021649564a884c90a1e294430d86110efa1e1c3078fc51fc244e4224895920fa46844b0507d8d0a41f21d7c4c90a1e147c1d7810b12b649544a843af9d1a092c1d7810b12c2434491f892ca4af29444b84ad18c66156c2a6868515a14956528925381be1934232877d0f0e1d047f087352272107423852518d0a1be2927cf63138d493692183230deb06b437a52438c9a490a925c93f12e2253c924c5c3064619340d686f50cbd491e295868506c219547ac85090b9e175c20d467d89f21a141b0867d224617643a952458d0a0d841d846f58dea0c02832d065148d293e1b38a4ea4870c8c87c52418b3e182420c85c6a47f13242878f630efa1e0c7e28745206e190419682b107593d8e2e18f62a3b3170c8ec505186c241421d7c68506c20eba91ed0711f6948ee7bb903aa387470c7a1523980da3dc291bc36d00da040a91ac075075948ce8508ffca463192c3c5522f8e9a1d1431a522d894a41428f0cde50a3a135c8f0919b0af6186c2ad84828c6b18a484344219f063d8428b84c308e2108431a46678b86199a915c46709aa40e60599038a4531e3c913cf8314a148963be834d1f8a40da32ec51714a11086210865ca447023c8f252218c22186c1298310a43f3e7c24251e5809a13748f29042a43b11148fa521b8572435a90cc4d723c1485e1b19150a42b0f648fa5213808a103a908c2db048a4002907c2a70c7d48361ce83a11d02020477d51c186720ccc5af516da2da4704502520b864e1982380c3a30e02197a7c4c4d908a63e22904c2a70cb9481e2ec837d04453b0622c85db0a66128c2204eb9813e03c268ccd251a1a072468c4e339c66392476082f51dcd38ce75c8e4105e238ca75cc2fb05e63ae2902c3bd08d212ea04ac46d01292ed60918bb504bd246626b809912313fee2618ffaa407307c0868a34a3ef437c60f50f780ce05248fb4f3f894a12e431b8f3e9cbf3f745d14d859b0a43dc0e881c31cbd43de75181cb1c551b8e37190f6a403150c2a585a49d2702a40464d919cf636440ea8e92a3ff02b40194ffd89ba01347fe907ea3fb17c47e081aa88ef090c22e8476a3f72a0454c86270cc947e6091811f055539de73b839d07423a1a73bce77073e3b4a737ce6f073a0e641d08e789cdf47e4737839f1d8d47e61cd83951cd947de1ec803291830134460840ca3830ccc8e051f5881e10248f9c571079d47c61bb85d9210947be26e80d301aa014417250c3898619024e4c78f0dd20bfa31ac4650a261cf21fac9c907e900fe26190c30c82023c3b780d31ec212dc31a403d807a000401f463f8c7e12343234cf78c4e145c1938cf6a3db3f148de51eb96e244745d04ffb9ff6191a7f6c0df1fd947a6057804b05be03621acc4c308e2191c1e083589a9f130c6a7478d86fa18dc05782df0f19479e3e987d500254796056804701a519962668664a3c7136c28d807f0a65478604e8f94a3bf0cd418e91d4a3bb0dd47a650ef8a8643ba8edc627068233da3fcc4c30c4e0d048ea9037073a1fe28ecc517099214c43a58f830e32415a8ebc44d12161114224890f00de176c7ad46318c6e18c412e51d58c4e144c67b51d3a02642f2332c5170cc9474626880932185473e0df8220a39b145c1e18fdd239740c423851c9816e0dec7a1499788c2265a8e3c45b0a66128c253843d238b141407f44738a2611ca8e1c0b5010a004a8e0c32f066a27d2846c5a3009e4234858463982ca18e288dc62722352ede2648bb69fd7037c7f5516b867645aa258c3790961190e0e18642a1e30fac878506b8a36428a7c3c50d1f0d3f0e3258fc2840b16ec1024f4989a23d2282ac0b720d51d7e2629054825314ac3af4117822e04a2101c121040546fe0558ff8a37b193c19a91bb8c4e19b28dcc44107ba004a7e4c4671f9146de22583d3085d10e621c8508a36b189c3bf8c268ef310543bc51b381d203fa8d8c0ab1fee03628d5c3bb0ab2151c28e9198a17f10548ab501581c24052402c0e122b5199e72b8e9b038a3bea0f6c5470a9e003409981ed009641d412281a30cce40040aa835d075907b62a381330aaa171c1dd8de50ab2188446081ed1072235c40781270b8637720f6c5470ab2188412585470aaa171c0f68255217e20120f6c54702660b3c0f648c18a9e151c64b85a48ccf46ac04783bb1bca0cac4608893236214545238cfb0f06199c2e1888a9183023c1dd8de5236623b4460851711a123061dd8de514a2) (ReplayFast.packedGroup 6 0x1c8c07d8499086d4166294896d01ca0d6c9088925127604ac2e1832b024e36f46e08575244114a628b9224875f009c1d79115004e14a41d746918b860cac32f45298a2e028c268824b20b20d748a882b10d222e342948abc8d230d748a882b1228e092c28b84d1011e48443488627217a42d42948afaa16b46d488d832b0b9220cc41a90e100ce1cde0a482228d23145c268808f153242d460f861d148e1cdc7b086910ede031c31f8035006e16540be81771806366c230812f081542d654c88f711f243840338149160604ac11185c30656049c2f18dbca0b3134482c8b8d16260b4485b505989a2400490882b120b242d485bc3550de942d68da832b155541665a68a99160604ac1958127044e3632279cbbb1766416481b43af8a2e0ebc342824b228e406c1b58b5b064213ca1d7c08f075d41465ad92251719306e60d834d06aa2c8260dcbbb06922d3237ac62721bd0ebe1d78321216d13ce196836716b62af458980df0c9a1bd452843af8a2e028c268852505a246d45dd84f301be42943268a5109261df43c387410d4a10540638c1b006a11da013c3af004e414448990b5225e445451c512f8a2e3d143b78f831ec6274a85aca01058a134431490b4a0a3009c1d7905112d544563428361228d444e22e843ea1c71474524921ea10f15d430c5051a0a2421c87189a6a10f09fc3429086a1c709fc70f862906a6437c89683eaa10f092c8968e8d076d414616280e504fe421c34290510956491c28e8e8d21ab18747715087a1c60b1431491d1225a307a20cc5d708313e967238e2d039e361a4b5d11d216e25ac515d11d12d925ae16284d10c52145c88e91131595009e1d7802712d627c2514c51d0a1125ae48982d112d628049288a390c4e47448968a3092d70b4426885170642294485291b50efa1e1c312849714721c8439a83670d0a1d7c33f8a310b92175c5148a2b1436111c3bd4027875e009c4b5895c9ef3092c1d6496b8a2e14944b589a706ce1a1431b92510cfe19ec84d896d0bae19244a580df14a226641a4877d082a31ec3a0496b8a2e48944b6851704964004896893b05620fac294c32b2369009e1d78027210d13d62ed806f087d13ce06f8b4d069225aa00cc46709aa292437d9253003100b65d1859714dd009e125851709a2406c294802705a24354168824b2036145c26885251776300c47c88f701be193452890a50efa1e1c3c184930e821cd43a28413082a1d7c31f8c1b183e16542cb845d21c22a647d2804305b606a2013c24b20360d6c5ae9211200244b41d984f309ea292c09582b109be048c1288293052e0a5490284bb002600b401380830bfa1d1c8fd8a908a53145c2688f7905a214a486ad225236a42de1958aca8a530b4428b84d10a4a2eec47c88f701be193452890a501661df43c3862509261d0439a84150ebe306c60f852907aa3f227bcc51709a24844800912d02560ac430e90990c4e46d48e88f78a1332c0c92c8a989453135452486fb078e46ac51450878a2e134429282d104962af419585c3236a444432f8b8d0c4a124c3be87830d0a1d14828863f16b6165406f864d0e8210548978b8293fb1e1c24984f092d7193428b8b03249a2d324b4c147002516e624986408b3f104c20a812917050ebe1d786290b3e16e415c84c90a1e445448045b98b720b1431484c90a1e47448528f450eea3f8489c844d13f244b450c45b988c2092c16286290992143c2dc91d1222a27422dcd12d12d5167e1d7810b0b3e18a4264850f0b7244e42268933057244522dcc62909921d343a290868b3f118412586290992143c9179139089218d43b68fc51d6e447415c859f222a24fa2cfc68513fa42644b44419825242dc28184190b3e16e27acc3611eb1415e2248f5c92d713242878f450eda1dbc3ba8fc51f063f8489c844912d627f482b901f249d415e502924313ad27f634285d70252490485b496b93fa490c4e749479f8a3ada1d7c4c90a1e0ebc4a3896b121611344ce853112221d2c28e8f8316ba2404921890692d7251c1d784c90a1e40a44b5824b2036415c22685310e963e0c528924f1409415e4fc8a1f06420b448da501b86ce406a4b5c35b04962d74908912d20020ecc525896b052611142fe807f209e04ac3a389baa053132428789e905a211344ce853113de1d2c3a684670a3a3e0c3a28a510c82279431380e5248e27d24a3c3af0216435491f851d0992143c1258b5d128e1134298874b0e323e0c82b8a510b8624ba4a3c4c90a1e1ed44b28a51244a1e1c4c58fe10d0a251c89c8a29088a15bc814523f8992143c30e923f089a2674298874b0e323e0c82b85c3127148fe12589471316189c91f8932928f0d9c342863724a23c8c84d89650692251a86ac4c90a1e255422685310e963e0c4ce895b0a3a2d745288950933b1324248c50f15650ebe1d78491120a243c48b824b0c4e48fc480490f8992143c1b386850c6e494433f89070bae294486a890e89230ebc248899d08ce147426a8a490df60eec1e38a2916ba1324287861b24a60b446a68627236a429483ec32b138d35362878a05145e2b4686a8a5094532b4430d499d88c225ae12584c90a1e18744b582d1133a28d48da832b13a1267616891d101261d7c24d86271ab2353439b8f6105b61a443b789c1018e05f431f496b8c3a0d9c34286370cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x6be0d181af035513ce5d0852917fd106627992510c3a1064013851713da023c64182b105ba24a42cf921b0c52439a641cee3248a293c15c859e89e7494430e8419004e321464189ed011e359415882e105ba033406490cf1ac6340485e832d074a2a442798ea902c60d749238e1c9acb3c4c1db8ee3048e04ac1378de093db009c928861d083235947f682e11aca3c4c09589ec9ac70ecc79182411ac53fb678982711dc51066928802723460b7417082b10d0a433c20c808f217a1266548849915f5358e9108b8d069e2d3220cd1a3074e009c20c8fed02420b7434290cf24a2187417082b10d0a145c09590990c96358c2e1883515f619948f28ae49ac7358c86f85f7229e25c220cd251004e468c16e8685243e13cc0478418a4ab149406f864d0841486e5d9911d1709468e34291a31ef20cb41d4835d06b6433c9288517004e4954047921b206e1e3c3c88f610e8a3fbc85b8b45170a029c15c8769051e1bd431f8a9112e204d42ca80510351486e8678c1f24362e3292ad2510c3a009c28b907520fe04ac4b890990dea38c416785c304a9468e34292510c3a145c7bc832d09e649545d98bbb098640dc37a878f04e2468a92ac0df0c9a2944190877d1da21bb484a44f38a2e13cc2618c1f0a522eca279c4f30c9a48941908731183d494e1e183c91e5918ce15682a50c66097a928d1e1004d466e28e919b0905493e0718260a49b150c2a2865aa497022412f4a2b8a3a12145248a2b0795491e0a6814f005e1642751cf0b1d46073c6ee524189a2028c063523f87b23f22916c1cf1bbd48861aa83531625487e90f834d068a2e3290fcbbb06a62d6a8ebc68706c248b434750d186260c541ad8f3ca19308e41d650b78986291a848c0e50caa0c4a83ec0ed0a11191e3a28646a0b329bc24c8aca92d3129c25282ab23f225a22c4c5430b1138c63258e30a0a3268c1e1898aa05318a43138a66a03719343258a729fdb448c5ae4d638256358c78582751bb91abe26880a30c821abc07d4e31a25240da6a6c4a10a1128ae2ba85770909009e07987f7004d107e2928fec8833106420f4971898613345fd4419a3c2187420c82b105c204ac4b886851aca3c4c4f6c2751bc125c630e911d12e2426220cc24b076e41d4342812b0c3a447415c841912e32ecc1a9896b89861bd220fd1e10c3a167c16e80af149e485c83a80d5183612f409590990a52107c37a459f8a2e14945ad9051170a037c3268a5108ca130c3be87870e821cd42cf847107862dca20fc2cf14dd10665818a99024e0b3c6d94027804e0ebc20c841e8ce3105422485cb091619c23bfc3d9081d106620c877f12d609fc494891705723354195890092d71dfc4b8808f058a18a44b5497184fe24a47a2876f13ae243e7c186908eff1324287877f120e240e31482b921491f562da81ba8eff0b1431484c90a1e42947a2876f1f061a444e34419811e1064482877f24a225c448b477f920e243c48b86270992143c528877d0f0e3f147f090972272475c481441988321dfc31382d123a21f524b8c24b0c4e4004158896ba17a1f5631384c919aa446c320832b0b921dd47f09139088a113422489d101ca272c4e787cf0f9a3d6c034903c8eff023c125911513ea400490882b1138212644eb44198832192c31384c90a1e0b44852907d0ee11066264850f08321dfc4f282d121491dfe125850f09920b44852901b14091066264850f04961dfc4fa87d30faa2794814868514a210643c389ed1fc225623bfc24b09361324287808f20361fd43f98a0505a20c843268a511a9a46bc3c3845d146a1a9487080c700d200d4041441f9226107c7a2876f1f061a444e9441f93e2107c047835b24223de44de82b10932274a20fc9131402145c4f8808f0496134416890a514a20c8424d86270f0e1e0c51c86a50dbe1d143428367018e09f431f83b502ee0b6c4de43af804e0ebc3bf841e92b3112489c477f8efe09fc494810b099225644b0c35312b70ae437a49598c520ae4320876f1f061a4449f49518d0a10623bfc2b9021618a4264850f0efe416220fc41f075d24a634283612191107e20f8a2b222a269c75b878f1f061a4449d44f187d6291c4cf441f883e25aa23cc6852121107e88a8f450eda1dbc7e28f831d6e1a4458143af804e0ebc494810b083e44544b0864b21a21324287808f09e23de419690370dea1e2c3c78e31088a11342248f6112aa256452390b10b46013c1ea895b08f2103a278c2b119aa0cac496441f92a2193406f84c90a1e14942948a51064225843c386851fc231c4789913909e23dac92a8575083e10747784929804e0ebc0858971125242dc856512f80d2020a86fd2090c8142de31382b109921bd43208cd522360d543ba832b0b923f8489c8445089a11244958933126e01bc7ad50b5859e1262494d251011e42b415882db125224fc24cc32b09321a42856c35b1ef1371e7a98dc692e3042c85a82b105b625c4264850f0a5242b48da497192e21a1463dc367228d25c6287808f125225c41908c7aa16b042c85a850f1ef20cb481b878f1f06416285aca4f12e2037c90b8f79065a492a82cca510d2224ba63dc93f24ae126609387830dbe09f21d7c525075e257482c89a70d0a49441b3863712da426c33f867b01be252c2e485d70c92145c1a4899918f6105402d873d0d56) (ReplayFast.packedGroup 6 0x486c5d98a990dc62a443c185970c8d3876013851701223874047809d17ba340485b4e1d915e22b48f28517178a13344108bdd078611c4680ccfb0f0610da60fc3d508ae47d23b5cffd0b461daa54cc2df20e91fe628b832921f11b8e28b8fdc822b009c345809101e61fe408a82cb183e013423091e109ba18747718d0120623fac79184c30a2600fc31390cf246647a414c8327011e2a6470e815d0dc5307e601834119ed04563fc80270d16024405d88ad115e2f945e285170c4e1374026846109062f7430e803f1a020b3c08a8969807a1a5435847f9804e1a2c04883e1099a1fe41658c1f12d2433c332882123ed307e16584cd07c2208430e8ee305be40d47f68c1ea06b0f8428983c323f6165c7fd5031924a0e6c1218ea89fdb145c19391b49fd733dc90147f987c2009c345809110422f7430e92528123009c3fc809098f318dc1be8c789f2b19547c6c3131ec716fc20d47f99f0a1fe24d1c74520691fe678e8d9f13fa269c4d185c312721fe449f49a38a2e268c1a08e3093473d2428b893f20a2268c1948f5ba396197a78ecd9f1f0a25cc2668517134e25fc4fe8979078611c467d87831d833d8c00147058d9e1c1270fc377211d114e26c83d508a610220e0c3bd0381367e0848f85134e000c1958d9e9b4b1a0c37c4d9f93fa0b442688be120621a426b2c45307aa136484e4d618c6e0df43404d578c6e0df484d4d2b80de3b0263cc683213531a634190a297c3145c8da8be11f622f2262fc0930e6128ee0e18dc293fb118c38749a78d06401a4ccc629057e19024b6c517248525a61a083391719252e52c822904a924961a0833d16990a6e14d80128d4b05140d3409181221a944ae802712f60ce43148e1f01ba145c1938cf7134e24ec34885c30dda1e0c888870112961d1425e84cd045a47c431f8987124a12d42ca846114751cce28e861c8ddb170c11487008d4b024470f81090d491abe19e833916251a96268802716ce18a4320876f0ca33e0c21bc6910005024606e8027086e25ec0728517064e476c4d3852b06e618dc37c8655210a47c42e785d70bc6252c19e80910c3a3c742e1893a8c1f108c23844378212009c6b2843701b913c612190b9044510de26880e5004e10dc37a8be50a560dcc31b8655210a47c42e785d7165a2f5c02d80910c3a2f746958c79012610e40778d60886f009c19684f10c6e42148f885c90b9e175c5968bd7082a016c3078bdd23a21d7c24b872d0e4210da307c6550a560394048c4670a3a0242278c51709a22f948da832b0005120622b8f5a853702cc0a3804300d20f7401940e38e4e1cca06ec0270ca20374240864d1fd62d9c084895c81bb009c6b286510a2e0a6c176860f01c6120452887870f061e2435286df0e8a1c1c31f84f101ba023c13e817102ee0e8c920897a89e3359432881318c3a3b42071c02718d218dc3288517065a038c09886610c92416a098c0270262028c2688d650ca20a6c30787870f061a9439a86df0e8a1d7c31f867501ba023c063817704f90a6e01385170d5e023c2408a510f0e1cd414d90b709e204245ee46af804e3594634851701ba0fac357832d0902037c52890a50efa126c24986a9083e03ec209841500b21bb43c0c5d722251bb64cc810917ad1abe06e861d004e1944774802718d2194c071467597ba0ccc5d94653828608ec31b85d9240e194c10e4651864e0c845cb457d824a42a214dc0dd011e009c6348d650a2e0a6c2be832d05320df4240824901be0c843268a51211a1df43c387830f121aa437686a50dbe1d14383830104fa18fc0928595034e00d4920897b130e252c1d184cd03c2429424d80fa8afb026c31b857d01c612041908ee9226a25a489b90e08afb092431b85d90286481c340821d00ce3d5c09082af0026105e25391aa8537055c06e808f004e31a46b2851704920a6c196848101be1934528877d0f061bb436f832106020bfc13e8ed318be39b41268125038619d420f8da5082e367a240cb97083304244b6429b813618dc3c08418826325ec199896c81c7038c19e83331641038e4fe8b9681bb009c09882ed0a3a31a429583c701e2038c196829b05320df412481b901ba438c5158d8522f6000a06ec0271aca037428e91350c461204251857d0c3604cc2ad8f67008600cc0d3805900d21654357863f22f6243c3b7457d8a9215f42b7865098d33fb4193909881c7147407880e31f2a121425284a707760f2c2a285491efe3d9c0a382ae81c71474078913501c527f61a48b2c81c7038c7c6851d0c46120425284a712d20abc08f8f668d5f145c6b2852512f62e5c5eb86af0c9a294420a89fc92d300240a380b91f1a0aba098c0271aca355c0138d6518d20f1c4b4851d01e2038c7c6813117691ade2a086b68c1f461c53c43c789aa1bec52483c72356162430d86110ab6183c81c4c698a561a2c6345039a0723d9c8cbc0b3247d40e626a851d08ce142481c841aa1333fb428b91db0212269a7f6cb970a522f924b4c02712d2359616582d112f525a628e80f101c625a46abd0e31a7f356476882751b6525a689a8f8d12d12ed669f8dab1d5609b46ab481f903e29424b4c62312d2120220cc637176a0aa415284a7023e46ac8704027804e10646b1c689096532162c881529907153c2ac863b240927b62ac8555077e465a494c3bf1f4d)) (q (ReplayFast.packedGroup 6 0x132422686518a6219443a544f1859e1dda09ac0190ed6045400c84c912ce13c423291e100060cac2888525026a2efc32f8b6312f318a415c80a70c6a2e0c31786818eda0f8c39c465f8a222a6453b82cf0b2e335431f8bd30eea195479f83731fc21a048a685d7179504d6001832b0a2213243488ab323b2170c3c3878308921cd43a28bc10c6a2d8454c865f22222f8431285d7026913c68f080030a222f34348876b09e21e1a4b3c019022a47844b38b650ed625e45c9911d16c52d962888a99246625e45c98bbf14ee29444c6c597059e483a4bcc4650a2213245598b910afb294492a877d0f0e1d2c20f87350a6210742be49678a2213245ca8bcd223a29445b28787246613c67f09133178503763148b828033006401389910032009c06e84d112ce0b442788c0b0a2a024c833862712ef445460944f18032009c06e80e512ce2354469912d013640f416888d511a6134488a8c130c963dbc37a911b16f60cb41aa85c9167a05242784967822a0064354c027179d0ebe81b8ceb1479006606e810b003203cc88a824b075e265449a86270c960cac3b882b1057240044ab40198216045400c8975011e1aa44bc8d0114791aa604787b10f5e1444264809b00061a443c387831fc21d1429886350892254c4bb829b216a247a00cc7b10a22132400189750d221e1c3c18fe10e6a1d14298844d089225cc4bb863512a6006430e89790afa0f0485882ed123e19d61678227824e04ac6d940dd9b8e089c06e8990844f1aa46e380dd044d0f1e7f0914c844f1444264896714a2489433a8787132a3f8439a83670c6e26344c0824b078e18744c78471078224d434290b121363aa4490822712910f1e31b852b0f721edc60b83c6931b45344c6868520c5371e08586a901ba0b442688bad223a2dec4bf8c5f982618dc1b38bad04961a1484d867f15da371c59e497f869a1bd2354c0dd022a1aa44ba49038a2a317a354c11501ba042c5e740dd81ba14a607983ae892b0cb41d640dd81ba132428b8115092a40c44b1890312a5125606e84c90a2e0454818896301be14a4528897f0efa1e1c31b86a91fc214c4226844912e625dc1ea81290bae104c28186810eae107c1968059092a03ea818c10b01b93fae313864b1fd53ff60e092129fdb2dec8818c0a9fd718bc5c18f998846437a56cc4cd15b13e568c081bc9daf0cf45834e8b811e42f2071c3c301c63872634cc690bae116427b84f9087612d433c4e1d888e41e23c0c08f14791dde2cb863e822b38747458781021a04543bb84c323c2302a08ac10d022a3a567458781182538767458e1c8eef0b2c3bb4e8ba01e04544fe82cb0f023e147a48109132a1dde1a086f4822b3a5408a810d0f021ddc5bd911d17591dde7458e95022a0c9c1658109021a1e041c78b7b1322302c3148339217a430c04787771e7e1c1c8f88aed074608a459e4e95822a0b2c1c786832276187477184b305cd19d633a89569cbf18bc1f191008ceb44744b34115859604343c089a71cbe3a2c30e8115064e0b2c1c78bad18161934261851524161cc43c1808f0e8a48cc54c863f17da165c54441158c6e0dcc37c90850bde18dc8f88373167a19d419e811515113a2e72f89a70f020434469919a9cbf269c70ec109021a1e044c84d618a2a3f72678c1970255305e8cb903a976713ac271920a970b14445c1c4c921a5126624c86f8952317646b049a388c218323c6c48f13451e0608680908e03118c34185388ddb175c24346e386a645c232fc2cf14e9038e071857c8123024480780268c8f0f0c2be45b996c20b0c53a459f8d0612ca2bec4c30a2611c224dcf950a11126634585ed090f18dc09ac373210904561158e8a805b08b41d14027822a387404880f3059600b4047809d004e13740268c1f090e04d42618513148e435c3968f610c4a126c31486a90ede47c431f859509321be41b9908508c217bc7cc8071010512665c186af16260c9c398805b09de03ea09ac091005a023c04e8027059612641938091009a0b2c8508b850c520ce405386470cbe1c043be8783044a1b9436f8745051e09f431f81350af9121e16584870986144c52390d719f618a43c1859f21420b2c28984c3148e33ec3c186e320b1167e3718b5a890f14945d98c170a2e193406f86e3082a1df43c187410e8a121c2dc4027812200b404e861d011e0b2c4b880270b3e144c52390d719f618943c191f10dda19d4548869115c919d61b982df1dae09241cd8e748b3f0244016809d011e0b2c24c8091005a0274193851712e20b2c2cf8b850c524444323c5c315f5167e3c68646804f0244016809d079225c430e808f0596009c2cf8513148e3d8467d876f0f0618fc72f83c31e5a3b640648cf107e63c9c3008e95073e3bd22cfc97105962ecc33a85170dc6429406f877d0936124c354841f01f6104c20a80590f02305a016c091004e1dac01380911e7e0b2c4108971005a47c432386ed15322a4459b859f15c92a4628983c308e23fec67d85970f061a4412a46ed85961abc54886290cca2cdc3768ae495232af458986ed86521bb2323cb4515f6167e193833d0dd900b64b882cb0c8e144c5488ba30cca0f0c3148ffb0b3e2a640164a918a261194165852501be0ccc8e68e5f0c9a429492a877d0e82126c3558413082a03ec5fa80590f01191e4b882cb17f6) (ReplayFast.packedGroup 6 0x71c74249798a22309a4bbc50d08e1259e26a84068cff18dc1b3867e92b7117484543db87b61d5a4a3c3d501b924663a7914c847708ec521430186021e3a12cc259148d19162cb82cf0c890c3e18780fa8ce3143c33848a38e9e14c23bbc4a515b51dae1aa8b2c86031ba418046ff81ca1c2236fc2d1059e247a354c127123d1a0615f82d712b919d60a3803286730ce476b466d8352068c2d081328cd7128c21e465f8dfe1b122bec0911511149685885a30492317430644f386824702249c16322c110b681d8a488843013c7cb441f8492265a1acc045017243da14dc12302420c3206ec06f0bb61d5a00cc0dd022a006414d900f12e90a6e00c852f012109de0158152826b246400940f59ec21d7a06ec10b0032045406e89a7026a192c7b7827681bb0454085801908c61c3c14d84d10146149406e8da5026a192c3138359206e19ac07a90690b921454232876d0ede1ce43a0842107a2104c216843b17950d6628a84d106b1037608a810b0032118c387829b0a2a134405d80dd0c9a269c09a8627069a19b41acc78f0f223d843a29064853702445e6427781222d8a09acd9f17a5037678e8b92807f0d245984027821625d200cc0dd007e009c00c88d3026a466c13b907f1356023c0578fed05722dea13bc8d32336235415882dd24463fb209ac0dd007e009c00c8bed026a2084605851517da133413b90ad248a3de45bd8c13065a256a13bcbad223a489462f8b7a826b037401f802700320b741708b7b1512447456c8bad0eda3f1475b897681bb0454354803f826a006401f91e101ba137402682770536124c02682b105ba107c3148627222a2dfa14dc04d09ba0a6c22284490cbe023c04b8a3d183e47d467d81c10f061a4441542778032037402684dd007e478409a851106b209dc4d584b7015e47d45bc84450c520ae45c14359a3c2144426483590a621d2c3a68f830e8a1a442798635135602bc55d44f385620b745c1911521b10d6602684dd088a112432f809723ea307c46e81c081bb006401f91e10c3a04d406e835909e642b42be82b90dbe3b441958ade8afb132488a8f7916fe0cb481b86f50f1e0b3c7b08a5f0eee28f2279c51109920ac416e82e10afa2db452f84f309e332bc278457d85c21b7c53e8adf0656049c0958dc089e711142328511099214945b68a5f09e2165c3b68ffb222a092c7e283e316fe40dc07b85c086b314442648ab309e642b41ac853123b21d343a2863515690d66279851109922acc1ac82b9222a3de45bb832d1c62170c55a44f38a22132455982b105ba0d648ec8b830c522ad21acc51109922acc88a835916ee18d43b78f830d222ba21acc5110992189c3258f990c5d037600c803f23c204d41e4861d0a22132429280dd17d609dc8568b790c520ae40538635170631943408ed884ef132416e8b790c6a1db47e28eb7222a303a06ec019007e478409a8511099209dc85680dd0a621d2c3a68f830e8a1a4431a8aba84ef144426482b105ba0b8406e853117061d34314874516e213c453040dd899211345b88635222a1db44a38bfe807f04d400c80dd09ba01348f08277007e0d64249d07f1356023c25b921d18950d6626e851109920ac416e841f0c522d54326832114a21cc43c38783011e1cd43a2835901a5107e26e8511099242f43178b83011e0f042228fde807f09dc02684dd0a2215f414d8445007e26ac25b91f48537312c047865e807f0b8446082dd0562013426e8445089200fc3148627049621945ab895116bd09de14d82dd04ee1daa14dc04d09ba144426489ab096e02bc8fa84450a621d2c3a68f830e8a294431a8b5884ef144426482b105ba09dc88e8a51244a42943be8b890926107c209841502522e0213bc2e111820b74158804d09ba22445ac862917061124125900b176201a482140dd826a1444264801909e611bc30e867501ba09dc14d86df16aa193419089670e621dde04790748dbf119428884c90a4a25e214dc4650a221324057829b0c9a0c8452892250e621df43c38783011e107c7f0874520ea03542098531229a13c42518445151a422c543429b8a22132414d853118961d34047874520ea13c4536429b911207b42258ba904961b7c1678a6d20ea025c14d46df89923b8c3428baf092a1bd213bcb9d0eee19341908a51244a1cc43c18bf1011e1b7c1b39075192a2b7c53e824d024e0b3c13b40dd8a220ac416e82e10eee259c5aa88a301b9259e88e8a51131a297a451c4650a2213242928b5514da18a405385971cbd1dde5ce911d16d919d628884c9156615f43bb8ac30d221e1c39a8a3d011e41d433a8a6a8eef0b743bb8b528afb119428884c90af91dde88e86350ede3e0c3488ac289e704d4288801909e61ddc4108bab223a48945bc8a4f181d1dde16e91e10ed72de488e8baa89e704d428884c900321dac41084f30a621d2c7c18a510d222b22279c44d23d6293c279476b8a22132415882dd23c247ac226853117061d2c3148f8314a22d6232fc461229d19463c887450c7910de2258c06826b006408a8135011e027404b8651189628f42228f6119f61dbc3c1843709ba01348c891f5096e0f644d582b10c7e165420583cf0a92410a21bc4c90c6a10dc45188a5177e2d8c22584f117960a6c53b46518a2213245e6865f178613740268c1f17aa1124328465f8a22))) (q (q (ReplayFast.packedGroup 6 0x13ae41083c889cb0f4c27242ad85ba18dc15644e58b964032271c4c90896138c8ab87210e4e1d243c9853109ca46ea271c4c90c4e13ac271878a9ecb1474727c09d215d1c7e05592388e3b45342e587490e423f1438e91b68cc71c7c331430986123df269ac33f0ce134c689d90d49a5f0b2c19a86f494e7131c559448b8a1e112424549c181c20d7c81946738696172c3278672936326c41a4834b138126c64d8835514e50a96091811f054934b6074865506f20c4a648cc911a61324e69a8d2f07e2324a648cc9107e234b265cce4f07e232e279ec3f11b912a8628a8aa088d711ac79e86170a1139a60288f64947f0b448734951849625424f2c6291d1527660408d5e8f1b0d1473442ff89ce0bfa378c64d064e0b2c127862905fe139c90590a50efa123c82542ff8c520bfc51f878d0de10ce619c904913ca0cc44ec5049865e0cdc4ed433986660ce2584cb1913ba0d145844aab8c4e430a071caab01c62ab2553c6f9154e3d4c33c469f80ea03fa321d0490d3e190c71150499b1a36f40e38d7a80f302ac06c91b100f2412282dc6270ca2468282cc35f06ca0982828c0891e7a0d6c12f4f5786ce18dc64a8f570cf540e60c69172a06b02ac8d950338a36470c078503185ba40027fdc35f076106260c48c389fdb1a2429a49c9849e272480f4c7d98fa491c70a448b8b96105424591588d971b2c28390549f2f00c40a84ebd8c52305a40fc64d103d39a6326824f0642207a6afc4db1ee5354e1b89044954b02dc7a14047815a011c7b24a8f9e1a370c0e58e4694e302dc08049bf889244e45528748901b06f41ae81be8e77082c2c58f928d9b108c1f783b88d93136c29c444f8856113a26bc4a7053e09d2213c405206509d63648153005e12ea135c26b04ea109c1348d5284d7350c6e0826b1b4d109e6ae827584ea09b475e43d1854245ba07dc0171f2e00ea02fc05f0d3a1b32011c023124e0f4453d8109137e203c406903f01f62a5c011892707a229ec7c28a83021226fc22d8a8f1516111c20a83d30a361c3c2998a93094e144c7b88059084e10c21e8c0fb0fee2a5a07dc023124e043c53d810b137e3ffc1748a651cd23ddc407880d21c21874768832b04a9008e8078a97004626fc0868a7b01f6299405782dd13562a0c26b8a93097e14445598a8a81f7403c54b8023137e043453d83d1153644548078a9714e203ec54784d715261aac7c3844915151aae28884fba44e1d2a07dd00f152e135c549851101f6035606a878714a103ee8078a97004626fc07d83d51506113454540fb888a0f4454d8511244e1aac07d80590bae11021e8c4d7152612fc23285110c9618b41a9873b0f160f4422284d715161134541804d09ba47d2011d00f152e13ec53d880d101e008c3a88a9a80472034407802314ca46fc538851124523fb2011c0ab19f246fc01144fb9abe13ec5474023804641ca7f6d1bf203e29c26d4c06d08ba3c72319c7170851109e39182a98e32109a073c0ab01b246c403d80e701fd008e1b280b720460b7407380230c6612947c982a90a9a097a6afc80f101a043c49384d7015648f45498f711506143425f805915160f0c85f90770e4513ee036845b152e043c6af445b88b613ea6afd005124d135e407880d0905034e057809d09ae038407f807301a5355604e912c9a8b357c6aa8d4504d636a26aac27504d235526afcdc31abe09b475f4fdf99c60fc477b4fb3864246ba161c6290586305a7ccc89710f623d488e87ec9f2f45d408b4f6f899244fa7afc457225d3cfe032924723fd252e0d581a5004a0552115c94b045608b455540d59fc23e1a043c0ab1fd1008e06c80d50046021a213c3c3084d3c7605580ff0106039c7fb40fb81be029c1a280fa9e1703a432a8fe518920c4a76bc5bd037d3a367468da71d7a09bc7594e8d9d1a37041328ed09d1b098c1348db29cbf14b407089969c8b0c7c12781271b41371e343913a949b0b745264dad8042079c09e4da5804a060c0294d019b1636b40b28d6a99ab0b34167893c995f03840814c6586ba0dbc1734bed871e0b2c7a04aa78b7a06ea552c5210a1e41ea27dc06d238e13dc27d843d154712dc07f495b85ba26aa380c6550cf11ade2b786b70b49038e55284630e1e2aa45f68aaf0d061c0429b85350946129427b84f91546256c33c8aa70b92038a5f6c70f15522fb462fc7f700052fb6261811523be270c54f8a4517da2a72610c5bf0379305e264910497632ec4085892a9763305c5d88a9d1842447454f4c21982e2ec454e862901ca40645548c21011e2e0615c8b809843039480c8aa90a22132440a8813154a2acc8f28aa2982f04340014bb185ba2ec405789aa97630b745268aa917622aac28684c315462acc5524bed93322f8680b8fc297632ab4297881510262a940488fd713852ea674682e689e713cc8b64b95897e43d24bbc4bf12ed25c6264897088e7130423945c18a4617025c4c08123290f9e26783e69703130c610473b8a461cea5b2c4471ebd2d7e14d8fb296b30c4418a820f07152d5e1bb908496ab004404f446b88da11ac12e476985821da25a8c4c921e92b6e16882b912a52a1e90086068b1b163431d4a6d8caa2a42535c4a7055d297e1a48b5089571954072852b0626036c3a984ab210929261aa903694871444528499788d2424a4c6cf0b1c8a) (ReplayFast.packedGroup 6 0xa1c495413586da0da41af8099026a2c9415b8500826b0264196906f0f2a3f84316864b099614443c5844506d20d7c3758845108604d476f8b1b12b22c7210dc76f170a108c8934135848a04d204cc07906ca0da44a084cb06be2c1c5868a9d0132333c4b64099908220fc4ac821b161d01e61b4835f00f22c8c1b68b2506ca2c1c32582fe80f30264055836506d20db41968079162e2c544208f71247248f47eb8059161e2c2c2718b1280f3026403c836906da0cb43218b4f0c5a193c361850d097e12c4160878a8d870da442f8fd71695190e04c836906da0ae432188631fae14045a646438c9e0bfe17f84b185c204d217fc62900f2130c19682c105fe14343c5409980f20d7c1b2836906da218441f884310ba130c80f90170c6901e61b4836d065a01e404c82b11eca12c2280cebd169d12c65a48b4709921bd204cc07901560d7c1b2836906da0cb41608099098e3d945888b49163e18b432785110f1502664d5884b109a1dcc59a407981560da425880990a020e9c4d580788a0344ec29a8b34813312c4055836506d214b442c885b166e2d147da84dd009a26ac233809905c2070479f801289630da42588f65168912c61f08079074e12ca03cc52d06da0da41b280ab09b6320c22d80d9008201e42a8855b10aa0f7c31d8f7480f302ac26d80d922a601cc03c42ff81560da47b881ed05ea2164838907502690bd626d8ff51abd0b0605589ab06d21c7c17a82c1166e2d042238b3c8583092c055836913561c7c16182ff088a0d9478e89ab05860bfc3b9807301a2023c16084b108962c2c5c08b3489632c3c5c08b3e85ff212c225885085eb111434486c885872134225885285832ce42258b42851f32740b18d6c826b0d7c1b48065051e04d4091811d0ff63914421428f86d201942a387fd025a0da41af88450022156482c8e44826b09fc1b48f7701c20d7c0328135015641c40dc812b00263a4c12d85450aa6171c34f82898656190a09acf7701c20d7c1b4836d065a019481e8289026a2c92144c62d205a1e3c7b0828712861d7c58f42878c5a40b43c78f8312da1bac4a441359692253c28a84c501260adc370406580ca0a1c09a832d06da0da41af8aaf12561bac54f421ba15648e209ac287026a09fc10d8815170d09d686281bd0aa6097210dc52d00d629048ad8cf9047e086c28084a7097209d42a5858f239d086e0358a41047e1b0c10d4287826a019412a827f03b604dc1439021056a0a241748e0085130a24143813506a21a1441e8b8685130954143827f026a076c81081371c2a0d0c1a88289159e092c4734289896220745c3428784aa0194196836d06be0a2415a8286851324bc56780a50ed23fbc3c8906e850f0db41968255026e0194143893f014a41e4582828f09a21b943b69068850f0cb412a8137203e1e447f7824f051104d603282550f3e029416088370c5204d44098137050e0cb41b6835f051e20ec87f881a850f04d440982550242047c09180e710360bd46fd41358242047c0358369047e086a073c123148203a41af90c480cb092c0558cf9237e095407382b5026e0b0c31482871fda325c7da900b009a023c03290bd026a48f475e8832826b206c09a8ac8850f09548df80ab19f2039c15a8137058618a4125827f0a5a0bfc40e881b158636a456c84cd158e1db43ba852107a61b9437382870dea2b3c342836d0f8231f2143c81b04fe0cb4832828720422b3c39f8685188d1b9e40d827f05120cb4832891520422b3c09c86851bf90bfe09b864d0686093c19082ff0512489c37342c3a37e2b34726834305121bbc3738fef09ce3e0c3c8901f20e5039e0718a9f05862ab203cc0e700f23c7283fc3470dd718b4375901e8ce30d44338507b8f261c9c70e50798c5a18a4582415b82b639c27ecc6ff00251bae3758fd898d31a0c6344fd9814a093c7ec4b818c522e0283bc62d1a6941ce05591bf1fd22944567506780d60e1280ac0ab23b93b0e80789a71f0a24cc761800315d204244e5851b08c62b9c29982d709a2129c82086f487030e0480a4ec39f0a24cc2978ae71d86272c0488ade9d872b9c41188250f8a3ffc4e08ae9156a2b0c0528ec287eb13041e1844707a60fd27a5c6e51e9541961a88347153d418e08589389c4726ac02380a90025381e087893c9bd338140b88dee83e737c468e81f31c452d961e18b6485eb04dc1a18de905ea381a6fdc1371bf5412e10b8c56a0931e7c08587cca0670a6462b46f3821e000a377cacd0c9a393419086ef0511141e08281030972141c3795021829e31142a790da9bf70d0c6fd500d8482460a7edc45521013f3e0498b509efb0cbc7ed4c638a3614da628cc5108964082628cae508922b7a604c93f0216275a5f8c109127906d689d800680bf01540fc842b00be06d2103c20722cd04660b5858307e2159c62881189767057c2c1802118c523662c485c681a704545138f7d01a63f3c60940d39efa034c6078115144e02ac7b880590a2a236c46c923d00da2fc4604914d07a6112c3a4874b0e423e0c5d984309f9f236c46c8fcb89b63f2c6af4f7d822a289c1c7899505ae3f3c0478f7c9f9f034c6078115144e14548738a3d0c5233ec5bf8783148a35845d740d381a627f460940d3871e0454513810f132a0274055882101a647ba7bec0e117a626547e7810f1825)) (q (ReplayFast.packedGroup 6 0xb7452746ab8e962562248c49106da408a248cfd50dcd098605087f70e62132424882610436042c35587b88e63098427fc09111a9124613080a10e6213fc17780f30ed213241dd8de5192e447443b8871092221ba3b4cd63002223e43428f990e7f0b747ab47318142358c1dd8de504c203cc1778c9703da25c416e8f99096246847e382f684c3028410d82610e62358c3f6873f0eab11243f1473f877637943f48d6301aa1fb2355c6ab12b11cc6130879b09a2028410d87e30a2e1fdc56887ec84c30284066824b1ffe038429682ef08d21c944f6851d17520982392cfff1fd20db434284a7076a46ac5d446e588922342340c449170918fe71e8e27039e35fa30fc7c513d913fe16e81ec84c315642a3861905de0044130840d82662d5413640cd85de00442ac80a11ffe098429683bb0a8e379482280ab06da07b46418007019a04b430f826a865f13241dd8de5009a12c4206859505960bdc3a687450c7d0bde89c8f8711a1028637280a109fe086c17b832f192e1324087810d0f721e6c4ac872f0e9247b43e5432f85ee1b9405084ff0e4a3e143df88d502121fb429680e10e5e0cbc47c42f78dca028427f82f7192e3e1443d86810c52235428b86eb0dde23a2375c6eb1fb90cbe17784690cd2477c4f6851d11d10bde37280a109fe086c39282f7021e1ea217bc32f057e18a426482ef0022156413085210776153c006810f216211843dc815305d61e7420a850f089225647578f6f1c0631843a4875502ca0bdc8124725992e0282378c0ab13551bae15390c28dcb13fc37588f50142325c37246eb9f0a0282373c0ab1905028627f80a1134e118c29382ef08d21b9c28d8d5f13da1c3c07086eb0f8e04243f846eb80321fa48ef87f48dcf0bbc29384690a3627b446b801901c21f8a050c4ff0436028446488c5099200643f086e7119646f43ca8fe112b222e2373c8c90a22043c39787b510de18a415f84b117051b9608787c689f7043c3e540a1843613ec050465386fa194a364ce471d0e071c78646c380d6401227dc44b0a2213ea050c8d50436028427f4135a2de088a050c447082a23d426683d300321fb40508f7100b210c439287270e8a1e4c8de88f90e5e266443d40a191ea133429084a7014202dc43d8629026a46ac4744535821a1fc227fc6e50d9222bc27f8683100222cc1dd854f0a8e0034259853522761ec445085a500a6429c2cb803719d913fe45986c9115e13fc36146c99166086c36486eb0d86144437346eb88922292373c8b3116e189c32784c90f160d1c1a586e68d931b9410d88b30d861bac45088c10f62228445986c911561bbe26a91aa8d931cbc452886b08921b22375c8011166112c8a5874d0e8a2b64397886a8dcf21ac8e488488dcb086c1dd90b111421b9445788a508c60eec2ac8547088e1c3c85386191e4d1b9645283bb21622284287844b09f51b860d680028d933e1c3a687451e891b0e00c87dc89f713ec8a5467d9e86419c7b84519882a21c227fc2ef05eb15542ac865b0a36397a10dc8e30a32239410d88a705ea1f9427f888f0e5e21cc33dc32f0de113fe28c88e509fe1954319c5270a3603944cb42f585ea1ef410d8109114d146617a87bd0436229c31988df0cf61e0c3a2851911c519ee10d88a70cf60ca4416467b8c66237c28a8c268c87131419389028c670eec8ce84ff85ea1ef410d84ff114d146616b8aaa89ff043c47042f584360bd43f2801911c50bd627f88e109b6149c05592050a3221cc5528f71053a0bd228cc4ff11c2149c26d80ab0a3209fc641451989fe167c47044ff91c60eec6f288df097e086c45381150fca411419684ff11ca1bd41ce8aa089ff086c45381150fca0de4397888f10e60c743268629057e1dc212fc52d01d2265a10dc8e309fe238412f821b0562146446f8633011e2edc85e88e50c4a0d8432a86850cf518ce10d82b10a32238c46f84ff11c2097c07280f1119a140433e88e48a0314442648fea843713fc47088e304be14441dd85590a8e140428c88df0c32491476c88e50c96189c466821b2185146627f88e104be0eec6f291ab0f7a129c0858ff90fc9140647183bb0a02379416887bc8a0313fc47088e30a22132446f88cd156622f447183bb03da42c43de82d9101113fe12f88e3077615642a3851b23ae2d74472808f0c36189c28c88df217a0ebc158832d09fb1a241d8425f911e097c46f85590a8e13f4439861b11c60eec28c88e109920c8452185110f0e1e0c7f087450a62111427f8ed105a20b3c3de8809015e39a48c944ff91c60eec1de82b105b618fc40485950b2e259c45e44fda26a238c15c86290776146460b88e084bf00442ac825f111e238c2a3846f234e13f443982b9049e3acc0038809025a369c093882c89fb238c26180110ab2097c44785150c9a0c8427e84ff011e1cc227fc46f234e151c099826da27a3aec133826d1b6513f644783210c9a238c26182dd12061ef2258c4452322464a24ec4ff09fa12ea1fbc5b522b90da65a6833117750bfe06083f681ab144406a40998a4210543a0863280f30da404c87f716960db41b480990fee2d3403c836516260cb426882c1858a1bd2143c521026b111c1e984650a260f0c24e407986da0da403c894f06be250c1b28941065a0a1a04cc07906be0da41b6832d013204d44a1894f050f) (ReplayFast.packedGroup 6 0x42c3d640ff84c202843fb8897099200341dd810b0f5a3794288807b91162acc449400d84c201ec05080ff0f5a13441618897001a038428d825f110a0b5c14e9055233e219c4498629202642ea14ec0a101fe003416182f5112d097e00680a1058603fc44b851b01c214b4234861e81ff01ec161800d04c203fc3df825f1ffe3fe443d84a70c520b148d588e91d16003412f835f0ab22d7427c8b5e84bf03fc161800d04c201ec3df84d1115e0b5c14e887b0c52097c47480932175097e28e825f0caa26645f088f8853b291400640ff801a291407f84a720110406080839907423a22080ce7307363b5207fc00d2006003403d852d04c2320c25e80ff1ff23d343d8886b116e0cb416040ff84c200342968c8309a612f403d8f4d065a03fc3d4888105ae1bd207fc32d01d218a415f80ff11e2146c8e940ff857e1bd203dc00d0a5a02ac03d80ff0202136c27d410181fe003403d91bf01560b0c2968261115e23e45228fd310f6320c19682bf097a1bd207fc00d184a01ee00682c30142225c2cf851b0a9e02ac29684db240a156431d853301c202ac29684db240a040407f829d00f63342161c00d0a5a0284161832f237e101c44384dd01c21242203c0a1065e46fc20383e1015614b4130821b077603847ff8de5208a3fa40f6849111260e942868730880f1da4197c2610142086c203840d110e0cbc7ff88670c5210c440288448863144438e85a911390cbe10d840701421034443844b07a61eb413084c90a42224c2328f870e920cbc31480a50e71103652285590022151c21891a704ba2ea42064431882e3fe2203c6ef080e0d7c130821b1ffe0f9421887a90a2218a43dc844917060ac491a44319ffe098410d843110ee18a416285110dca2e0a218c40706be3d0c253826107ca3ffc10d850d099210c45238f610ede1d2c7a2895910e110c62868059018610cc7c38b830e92125c31487210a3210c2219c3bb077a11140398408880f0984050821b0f5a14447ff88670c520b145c1844911150cbe7ff88668587003405082c3110a1db4050800d0586221413084c904360eec05580e11bca41147b88893065a0164286832f110e4534271874d113a1d1482a899910cd0cbe19782608587098410d840708660b0c45b86270a2246ac25384d511421c748ee884889f7291464142c3948210cc8d584d5094e101c28e83bb1bca13ec72f864904c2132410d86270a22140416190410f15140638e8d35117110ce203852f0d1610cc28085590a8e1864288850b148a29043ba88408a0310cc2ac85470c3214bc203868b0a16290442444338866101c45b88f104c2034c286825f0c920984264821b12b21d2c7c1920a8867101c280821b04c213243aa89590e923f1421984a7208240da3aac5590a8e186429784070d16142c520884e8a17086c2aa854f03b6172c2ef8f388867101c2198501916e236c10d8261099225643a687451332291444044338a16101c13084c9043610cc45289590e963e0c760443384c2132410d843311a2192c4ac874b1f061fe4418443384c229142968c830156043c3d487b9057e1402203c0e907760ef41bc865504be142c8018103094e12e402c90531fca17242f685e7080e098426484332326228a27ec4fd1fc910ce10d9193086610d41e988b88c67414c27ec4b92005003610d84fd0fda18cc1308011001a1e6c8f384c9077637943aa87e9245e3e1a3cdc4fd0fda098410d87bd0fba1f0410d80a10fb213f43f686330f7a1e6c006865509321be4548848706e63ac403887d10bde13743f0844b1e3634cc0f58e9c8f831fd4313875505962e123dec0a10fb218cc3d2c2dd21591e6e1dd91a88c67098427e80a10fb218cc10d42ff85fe1f72319c7ed0f36144426487550a621d343a287a5226a1ef40478c4b0c661fa23d2c51d0f491ef63f6879b077612143d2d04f0fd118ce07283bf08d246ac28e84a10a1219543fa862720d113f68cf826109fa1f7405087d90fd2145431986550fea189c16590c30ede3e0c7e644fd81421f64130919f0a361fa45ae91d70986023c3fa83af0c4e0cb485d82b109f91e7608487ac8ef714543bac3271f511db608787ac8e9f1e9464b884c8e4b1124287848d092e14c43a7877a8e270d748a840d7809a035a17fc10f0f350aa642783c310990986050889904c20aa417f88f5202a1fc438988c91182043445982e103d91c4e46b826105fe23d4263850f0776379455988ec85ff403c13042a984c20aa480788f48553086c050889904c2217c15488d7001a0bfc3f880710776379442f85590a9e151c006810d116607b400382dd0c32203c0a8887d026e344217fd1bf184a22cc47e8a4520ee21f2154c05900b640d43f842618436098447a87c701422264085810f0fe222cc1af8fff1e86129c8d585590a8e1864476887d0f8e2ea45aa8093056e3562130c7c711ae10547c2919f1072232487688ed0b860f4c22384cf07860aa4212871305fd0336072851b00223ae2050c2610142086c3b688f50eea1fc40668fff10fa193440288d710be0d0c392848b11f91c9612587248eeb09843b688f5043636c406f864d077637944768465097e26fc46b476d8fee02822d4c3bb0ab2151c34285a90f8246623b4c0ab19f11cc6006854f02aa151c17080cf0b4a04b43a3880310221ff4814871c8dcf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x303c31a8bcd1fae3ffc4e0898f16f241fc5d54635981a303c21a8b791f861e443a28f8517d6133431a471f86422722384c42f0fee2f32274c8d1119e131c2658beb247a263a21bc43717d510e61bc865501c214b428d8f4309fa32bc2568438886b10d42748b3a886b472421a44e9878e10d6510842f822a30321e3c3c70b92172c3fe8c06878f10bc1e38c0a885f2344467842f1f96263a217c45b180e3e145f583d309d21e4c393864b099e10bc222843489d3192c7e1866f16f20cb455244359abe1c7c4c782d718190f1e32588d1119e1444087898f01561c2491e92390cde2fac60383c70f2910be217843509d2016482e8f71016e2de238fd11b18191c2619683351fa62eaa10ac2151f25174e7b182068ba3192c8948fae81cf039c88f43db8ba60f6a23fc123023a09aa20fcce31b8605dc78341038ffa17442ed85d70e3e01b43e8845d0ff6152408e81210ab648e425384b7016e1db427b85030a0a040c38483850496186c078809f08fe171c1e58289083e019440b480385ea0b2416389269003175c3fec06d08ba10fc3ab850515451fee03680132156471413d47cb85ea3d023e3c1270f3a05946cd463f8c7e1f2c0e487c68f971f2c6dc47f585c241d23f4c04d09ba410c8cd92148dbf05940f38fb90dbd1f9600f8583221d1f7666181c919651f666a581c31a911e6e18a85050f3603aa3e8c3bf0f351f2e31f81c51b251f1e71e81c31cf91f067d287c114763a1a3e0d0cd038a36723dfc3bd077e10ec00647bd877a0efc006845d0f6310ec62485db184210f2317c5130c5d1eb63d68dab1c6a070c73647ad8f5a38840e78d788f5b07240e28d8a8b0f18242c3860c8f53314457a8aeb089a2b823cecd671ad207146b645ad8b5a379c0e18df08b5b073c0e48de280bf00842d6805e8f370ef43b6800c8ddf3ee4377468d8d1a306c4f0834b14711dd60f38de68edb117421e468d98362802180c60508c248020d6c64f035a0d2c18090968cc72b241a689d08a9f060c09543f5882a0fd2259d13b0966027a23ec30d08fa0c4a277c2b91d5913b67638db509da09cc774819f1ab513b67638db504ca3ad21a7c9b114a50ce67b086aa85a7145432582d70c4e40ac86142bd8672153c15e8343069e27da15eca5f13cd0aee15e8f8105a60aec4af42bd857a247c7c08926857b0af452e82c514f50af615e8f8114c906ce0e381e10d1a06ca214c4ed09de198c21447698a0613e4844853287d743c41f584bf098a26923a7c92d0a0224f239fc28b24963a3239cce4703e2384a33fceeb1d7e0bec72343b58e9e32b20c3c367030e19fa15bc2b70e710ab616880931ab1061e16e82ad0e7e32541da8089030e0342057c0af12b51d560a182ae8e9f1d3c70643c5878a384a3a7c1771ad91ce61278eaa8e63083c0dc46ef83d21bba394c1650dbd1c3610a8c448b1f163c10b81548ddf161409d46e5895a127c06c46e383323e6a36fc5831b591b362b2815f0b06166a11bc237021e00f2249c1e909251afe233861d189d197e00e803a8c8b191461d81cd185519160ea81c91899190624f8d4c8b53108c2d4463d8b0a296c2e6c65f0b990c1e1838bd28c77119c514462f89823ec230fc64b23590c1e0698c14851734fc183828b1ab90c1e69f828b04de350a182c3e108bd081e1838304830f061c10345a98a160fbc3868729089d0aa6006845d055111a6288861e855311a4431800d077a0efc21d85c90552216c2d4851110be187e26490fd202116a6154885b001a0efc1de843d00da1f44085874f089a213a154c00d077a0efc22c843b0b9231a443185470e1e217c42b86272022130c28a878f0f223d843a284710c7a16546b282a88acf0fc467a407980f2411226bc4b909ad153e19c8b088a530de478545219762038a212c51508490a7600d829c8a0f0db428342ad815e0ab228cc637154d142e2b386cc8a030ae475e44fb808a3d7a271c50f14e506ce0e381b28963085c8194491831a45da234cecf00190a968c7800c82970a940a5425989860962219c5f923f910c6124908c884b130c317440d899a1912203c4d120d10fd628984248733130c31a432f8a2a294217bc04f224108ee021823a85eb0b2c36f42c386821b8a160c51d079d0a762b586bf022d081e012820684c30e1403c838c84bf3174884845e8433086461941b383c201540d9421b8436097c6c981651b9d097e0af81591d31086e70b8df302e235ba109c06b037105a60b482131eaa05ec0bc8cb0842705a46558def02fa38120b4c1690426058c0b28cd2842705a4660816b1ce105a60b0816902ce33220adc21302b634040b081691b29084e1098de902da05d46fa42139ad635a40bd8d7082b705640af815a83db16d411740ff8ad23cea066d2010c0902861098f5280f70d7c03683e4801b097c03d80a1001a0984066810b0a521ee2066c0a1001a13fc130407b814201ec130821b1aaa07b400388c1019a23a446a880b118a145c2cb83f4819b01ec6aa8261014207b400388c112e20b7415884b105ee1d343a286410c52189c88a88808143358c03d919f019901ee0068261014203fc12f83bb0d12225c264851102161eb464b8de500f6221a12fc00d0032098207fc0a104be03fc0068897110a12cc3ce425f814203fc442810d001903fe05087f7112e003407f8887192e) (ReplayFast.packedGroup 6 0x44451b86f914720cb467b4111941e2784050811104923a1c11489d2822f01448a3911506b606648a3835b04963a1c1db900d18e631dc0d680070a3a036c7238383022d06b643d857c83330cb45118a3913e2145c8d2906e826f008c09b82bc822f2cf40488b4a822326f44f08c7318ee0e2c4f881371c26412c05ad247094a1c02050ceeb014202d437c87930ed62f9205ac6af10cd02864f08a0f0f260cdc37c89f080a3401c0d680e11eee01441c08243100a01ac1bd867d0fa202c40099185023a21da028c1ad0142014405b92391e863dc405a8e871cee0a64115843100ee06e478087a90f823f0436440b5816e02d2028c1ad01420e3c028811105ce39da088c38f04920aea028c1ad0142038407980bb203204443588f9103ce3a1c73b822b02ae014402583c919c63bdc1b584b907e208a478381170332370a0f3c0ab016b038434f40a1816a02dc7ff86cb24723dc45968be5172e2f5c2e58f11014208f472340b583ce08cc12591471d0e09841c180b50426391a0f3cf77054a079c17b8369115a104c23090e10a490bde1b6914683cf3ddc7b88507094e12dc596836916ce0bdc20a8a78816b34a405a8f7080a30f840ab80bb00a20dac67140b5816a07bc0f38f110b1e384a25ccb3d166e0f0c5a24415829a40ba209cb67165a31148178a78870b3f7c783436b92d204421b4cbcf115a22bc5e290e1079221c2119c3851dd60da41198851165908ce5dd8b8d06862d320d6c1ad04650aee15d82eb1da50d8e609809118450af65bd8091171508ce8038232847b1b845964233857a08cc42f8a0f147228dc5008335237a1e5c383823d10c23a1a11ec225047a0e8c16a89bc846708cc15ec01909c223d4479848309d108ce5078a370466280451b8a0f057a27841988eeb06c6244c16b8ed30532384c1b5824910a63a1a1b5ca0f146e244c16b82ed1da50d8e51187eb0fda120c518836314360f243fd43638fda1fac120c4610fd108ce6ab884913e106b6803836b035a08cc437824118e231d41d983630826304c25c8b7a8827037c0488c231716193c80f85170f1e1cf4209841509ea3062119ca3706d628e45118a01035a090474381db071e0ecc1968f4f0f1e3e0c08986b312da08ca0d6c65d0d1a3bac1c6824b1d0e0edc14c82db035a384c4268a968afb15f4011465d8d1a28045118a39146e3d3c3c78f830cb921ee743884d1c2612c42488c430c0a3edc20f484d82ca05640b18f07109a370a1b5d00710f621bc06f8c7b228e0cb41b5887d169630449248b0090fb024488e8b7a90f721ec4898a01144628dc28b84d118f627c416290e890f721ec41084e890f7092c152914708c20edc80582e10e621fa409588778f8220ca18bca25062e28ca36dc6db13fd21ce4ba809112f921c63fd8bdc90df2eb40488bb890d7006427043c585ce3b4a0d6c09118262eb459e862701be06b4576438383ba07840f183c4857b0af41c18eea90cf2f3c0488be290c743047dd48618032283c511839b19ed217e1c4868d1dd521762de865a90b7192c262427d824e0b3c13e485986a241ba42bc1271b75214e0f381dd03d234a472380a11e2121461a5835116b5213e1a5880a909b066c671484b874e0ea47364793924a1e4c51c43c59e220f1469448498cf6280233bc00d088701b43e841058a5a0ef41df800d240a01b42218677020921161e48eda8e070afc38189988dd718a415f85150dd5200e3df91b88e130e3c40142bb871e0aea2d4c0170b51135e1588e8c895b12b426b436786ce1c22074c65501d1142e00b850a8ecf02bc91943698ece0da2420c565176520fe2ba88d8898b1314481463d812628fa0fec42b03fa18f2416c5a502b5205648c8475882a11d20a3c0b9028e0aaa408d01d0901203e006845d0f7d11d622384749017172c83d9158901310f400647fd801a42e23fdc3c31ded1e9619a834114051e4e19f834113c11db619d834113e11d9e19f833516411c9e0369034834708240d140d9815a010406c46db93f20f0c4fd4591897616447cb437b86f629c218bc3c3143903a61bc80e9062d123e00480a915a91236159895c850b3aac6ff82851d8d093e127876704f21b6c247848d1e9517762ee8b568ba3170c2e8471f89ba013460f44f588ba13d2384c2dd192919c60378f8f044118d631686708a0b140c282831089d31874789443791e223bc009443583621f02217c27115ad0f1e00390c8830f0f1c5e68187181e10d41e38bcd085e28840c38c0f0c6a302c5bc862d0a22043c21b898e878f1c2451083c7175618d46058fff16f214046064437a08a0cb40558187181e0f1c5d5864f0c6a302c46888cf09d248f491c84370f151c261e38bab030e303c1a6863518163034294cf4f19e6290a25cc34d01be193c38f43c7878e12e45108a45237e0d7c5d48f78897312e43d28635181630342648187181e25845bc44b98c6a12e460543c7979a10bc5108187181e29041e38b3a8973042c4c74187897228842178bcd030e44545d54187981a12e4510842f179a1a1431a8c0b09722884085898f085e2f3488e818716f112e6384898f181a12e45d58635181641141bf85288e131c2431a8c0b181a12e45d58fff0a5314045bc44b9897230944c744b986f21c247f484b90a520f92384c6351816043c5e64635934e1c2451088d1119e)) (q (ReplayFast.packedGroup 6 0x144c5b241118c96189c0888fd0880b145c0c343ff8986187a1fbca1301222f4a1e8c87312110f3628d90270a650f16220843f094613dc29943b9a3162cba1daca0b1426172c4ee436b9e52372c0e58e5086d3145426191b4853b0a741b4429f8a820daa09bc29f026d0e0e2bc85c686f7043c53a436b8a96171a166c2cd089a11245e0408b811604e21b4cef919b20fc477641e583ba079471c4363877a0efc40442f7844606c2166cbc5088e2f5a100c00f013d045e10081171be1046e08d8d8d198605dc73f41f383d23ee424941b3836607ca164ce931fed080608b82011b190af671a8ecd039636aa15dcdbf0396390a153c1f914ad0a7614e8eef07e6335a150c44914fd0a761f683ef19b508de11b8f02851f3be46dc817719b10a1e64e8cdd039632d2133c2731b42099c6a0427384ca09cc6a8422b84563bea130c2f50e120b344be42479c7236d40e58ee6846308c41da423da312053a11bcdbb039638fa118c23102be05ac64e42339a12072c68b42319b76336c0ae8e0c845738f40e58db884270f84420420587e22102100c15d1985079e8558f70836706cc68b81dd1a1d06ce0f0877482e702cc155416d8b4e07f209ec1d11e05046e08d8c9d02fa36ea08dc17102de336a08bc28f02de056465640b587e202d207dc5850b9a4582046c12108223b5a028c2350daa1a548b140018eb21d6c3b1870b027a00041dc403980a200e407d807d011903ee7e08e87011a370c03f80731a5203ec1f0804f022e1784783817102e61f0412a41178c161efc0228dc31d0e31cc63b83ff080a045c0b681591da6384c1e89039023e02cc25d40fb811a01cc694807f1e02370c743845f1dee046c2f08f0702e20fb40b98e470f82078407d417383621b040ed88411c25046e30587bf1b863a1c08b815702da05647698e13023e00948b7801300a63d9c14980c91d25045e78880731a521b1c7438e470f82457a07dc11b0d7208c2046cfc1011a338c6e1801501f63c0408b8f07083e0fcc2b280751a52007401d86990e86166c2c085e51e21045e2fa808c81f717ec046cfc1011902d600b85630cbe442c8b2408d9d0e338c6398c771b8600540b781b31e02045c78383f30aca1f94709811f016a102c1dd8c5d0aee097c16084b707ae0f640e08f67207610b47d6808d0c26157205ac1171e0e338c6e1801503663c041f98e8702de15943f28e1308be3bdc07d80b51a520fdc3e041179b863a1c671856d03ce045c0b941e78ada06cc6e18ce31e8e3bdc08b80b58ad63c0405a8e8702de0054297882510461ea476f853b021a272a0d9c0771a5217cc78380fb035b118422f40fb9b861594671801d1d0e05bc00a8ef71fbe197c07d86930d321f043b187430e52459470986c11e2105ce0b785a304a9045e7c587c0807300e403e8116826f0a8425d41178072045c03f819b0c19045e743803918e631dc6e1811702ae05b40b881591da63c1c709802522de0f44149829f084e014c0648d44822f3c347438dc303a215a401c807f04aa1834743840303423bdc00d8172807300e408b81370333055c0954137832a04746718f0d026e020420583bb20da13543bf90e0826f020403a8f011a5200740cc41178072338c743811702ae05f47cd8f06822f04dc7df89a31e1a3c1c2b086c919c63e7c77b8fdf002e1f9408b8e1283333e7c05a8ef7002e1c4428541379f7e18347438f0d1e0e01dc69486390366384c72381178d82181207fc01f0b26124a01ccce31e1a01446e181171d0e00e400a81d102de03fc35e869707c215a40cc803c8073338c08b80511b863a1c0b78f0d03a203fc35e86970d721b4c09b8e8703a205bc07f86bd0d2e15a400a805100ee34a400e80390333043c29d41739cee14ea09bce871e0202d411b41179b86338c7868c7318ee045c0e58e47026e055c20f815d02e6384c769858b040212440dc80db029e0a4c52541379e1a370c08b81cb1c8e338c0cc813707c2072c72382051e22005403a8d29003a00ec34c872b0b86113a0ccc137040a11140cc8ef71e8e180a0ccc0b51e1a108c1248a7c822f045c09bc0811e01045e6e18ce318e631dc22281171dee04dc0ab841f02ba05cc7a3840107fa384c76991f50b1612b47e482a10486491a09bcce3002a03fc35e8697026e15ec789413799c60f2c1f0803b003a01d469441179b8615a467183ef0846142c14e83cd083e1d842e285eb1e2102d61f983ef1e0e3d1c77b4051a00e0142050c655093501460508051148a02d2088c2a7241502d60508051016a3fec4738247022102d60508051016a2f3c0728be3022e411480c8c25065a2f748ea8be4822f2f8c5b3897b058a0f1205ac05101ca02d480c84e8816b02d41e24111a37e0ba2050c051022e028205ac2c90919028605082431d0e02d4088836f07363baa088c0b50142090c73b80a1048602d40888e1f01ca04dc1b182bd014e18b443580192032012c47a8c1111e6307423b8241183230042608286826f0ac470f80e5147228dc3b690cf1dd6319451187eb0fda40641208a310cca286a088c2e51ced02d64338a0e814302840888867016a092473b82df10d502d62be8867022a2c04093812b1b8502860888867022a0444050838b016a09247438867169608a458040b590ce31cc63b8115169604dc7098c57016904460508a23141e) (ReplayFast.packedGroup 6 0x271c08584e7125d0f8e3138abe84b3407c05ec78f1f060cba03cc037097e143403c82590496138c1a28f87048a02f449a42458c4e1cb47b08fc50ede091205ec44508ca28f423880bd07c617021a2c6270e921d347e28745048b091415890c284b300dc25f850d0496192c12c89d5106e20e40708fd5100a2afc556862d06a21e2c38e84451dbe2bda12cc079014b439401b407980f20fa412c8345006e12fc29080a506aa023c32887f51bd90fa603c803705620b742718aef12d60d4c55b425980f21c4c12c8345806e138c5774259806e12fc052808f09c61fd4562867104a9091624a903681ef1484556407981ee401402c9045065a01e401b80b10cee192c27182451056112c272424581c23f541a28ab681ef00dc27189cc81c7042c01b40a58c4e12fc28684650a3e2e541d78259189603dc1f4872c806f091462f8245014a00dc2318d5f17e100de1938245014a146c01b80f101c2275201bc0a513aa023c1228ec3006e192c1fc80e3067e19dc22d840d207e3eac7b9808b097a46b2206c827101620aa1fcc24505a701ac23183cc806f029401b8b04814b00dc1fc82d705a61034567810901ca091405280370a36275c52280f113ca2b02206c2d307f2091405280370a3604246b089d70f0e038439a878101e10b4e1fc82d7048a0294169839512d50fe612280a50a2a130c0888037048a403c49f4037848a1a0c01b41b58f06358201bc037036a09121c0c139138d06d6001913b0c3a0c9c7894037848a167c28d8dc70d0e475c0458ec30c3a18ac4978acd095a0b4401b8d31036a0952122cb01070220cc41a90ab1e860cb4122893b0d2a2c0c3978fe920062af4001867b159509164198835048a48f4802848315da2b9402c806d01162bd423a87231ec218ba1c0c38113a5091612289d287030244576436781be1e321a1c355075d09165768091160107062eb868a818f07047e440a593fa022e052834315fa02940458afb0a3603840788831105e470c1968ec3048a2bfc3258627099a46ec3c887451fa102960458afb048a2bfc418882f0006146c7618afd07c213341b389d113823f5c0708fff159224e40788abb203e023c05282c512621e442cb86a304aa031c344800707e221121b3c08b081909160458afb048a000c3e2840d13a109161b38ac9048a27443978afd0cf62aea1b3c08b15f610e41a1c9d1048b045457e408b81160d9c001408b811609144e8827586be44647ff80e1148209d2045c24513a22b241fc872f07022aec554834306ce000c7f4836d00ca022c00384ef15f90d9e1b3810f12710fe61b389390de62bfc1b38939048a27447ff907f15750d9e12289d1200a0164418882f247a01b457181870cea20545794345a0e21fd4032424595fa00641b3824507f22aec1a2911515910fe6122810b0dce24e21b3c0190a2209140858939222a2b2406f83210a02207c55d824d06cd091657f80f3003209141a9866306aa2aec554823f2062418a122c01915fe132412289611575091657f810b1272189c264852f015e091433a87a907f110362488afc848b0b7412243f9a4622bfa122cafd106220bc711818715c60fe412a82450fe90fe6263882f1062388c5718597099a061c068803523c62bec22691390e9a1d1438a83f9092e1032263c82f1062388c5718187048b41c44e88091089a20c441784c704aa091402587f5012e407422e8082898f131c33a84f08da71b240e281d31cc11b2e54786cb1bbe07346c346cb83920754730428f883e046c300828e8d7b073468146b9837238a2359c1b905111ac66108f6d0a111abe1aa8e3082e7047489b826c80230044044817288af01bc3fe42719022003422b87be84df2ed4137827104c634f2350c50d0c791a5626882d10de906ee43181ba809301243bf46518c4e194481b468d8a1e2e0a33ac50f0a1a061a0a0cbb9140202445d641398c9a19d202bc14100ae04e233ed13708fd19d619084c4851b43fc14646718b2e416a332c627217912e625c89a88cbb13648fa4653934a244c04889908afb15f44de44078c4e101a31cc6270c96482486144179ff2105c073425d84ba3a3230fc84b1da5141e87d874886e30dc414d447d889a452a13ec08f04f902c691c80b1020509d613a847c88630de427e84311a5913d612184f48983128426044ad85a2141a130c15704c10d8e1b18ec487a7111c1e9427397da12b2137c26f04e502d60be80b48ac315848b240b9817219d22f0ca6d0ca50c6603f807306c6079a127c319049d123e236848e8b9b05ac3f244e7a3221fa2214c4e7085116b62d6879c8b8b0c647be458f848a01922c2c109144515ae06e847707ba014a29dc10d0a7515a6086917c889f0cd422744f58bb619c427a453b821e241a292c123024203a4441451786fe4112285cfe3126d130624f80da87a70f0c28983d28823130420844f38a2e13ca1e9c3d30ef113ce1e184c121e611c2161c4f30585101628a84048a0f134428a80930ebe1a8431e44e99a560e2225dc02500a5104e20989928557065c6d282aa8973245c0488994895b2b6c7a0449b94f600644d944918122061a246c64f109d113e1a6834b13b90fde1fb8be6884f150c926809485870b0c8b48b6a85870b0c213444189fa0de4074843198920f92213d16b13cd10564b78115120d104e0848a248823))) (q (q (ReplayFast.packedGroup 6 0x284045892f014a18dc3a740a5810e016403280a10116029449b893d00b2021c03280a1011624bc01b84c914861e1c7f089591269029602c808700ca02840458271127a016404380650142022c49787a104aa00dc2808a43125a1e1c9158fe108fa24ca050c52b0a3a119c072912d15a60d8404d80a10c6202f2045c087006e042c3e784cb00ca095402c8511138e29443c38fe12292022c31b80a5139a48ac4ac89ce814b00dc4e5844d1399022e01b810b138e2714280828c80cb01946048036810f019401b808700063ffc13a808b15822b3c2808b048117022c7ff80e122b60db43a888171e3e204c2c78ca881170384032800d246e20f2043c059006e043c0524059806e144404584bf010e000c087810d064e03dc0b9810512021cbc496824f011e24d402c892f215e035427b84490a15016601b837909fa0f942e4805900da24dc2838958849f0acc01b810d021e240425f824f04f224bc1268440820b05cc0438003006e14440458105021a12fc4e68259011e2e5438f8f610d56273a12cc037021a144408287cd0f9e4792082c4dd006e043c08680f70156309439781051f6a1bc491e808f0562206c127881682e7022c01b80870006043c08680f70a5e05cc4e58933200a30940368259158505ce0458037010e000c08784e3126a022c01b84e3010e000c087810d01ee00dc29789cd200a30940368259158903de0328037107a20ec49f89d7247a2bc42718ae8810f03dc0438065107620f401b808b097e2bc42718ae923ca1c7c0478af906722e52043c0f70dce03dc0458037097e1444043911502e60d9c40d881d158a138c56182ad12b2254456342ad8e9a1d141cc8acc82e7119401b85110a3e2ac419780d50c9a037c3be87870e821cd44bb841d156d021e0438173222a271a0b9c087138a00dc28089d481ef022c032803702e624fc582810b0126275c5c080f682e71874045838117520ab41af8123040205ca156c08b0f422d541568838870300dc23285110a3e3ffc1c08901222a24bc52180d50c9a037c3be87870e821cd44bb841d12690e067ff8037021644541c0435f811600dc5d4835f125a042c09c89c508622ac21afc751051a0ae43428ee2851b43ac01b4271806e24d408589cc84ab412401b40f79ffe2b02073c0a501ed02f62ee84aa815f3e8487140a581c2147472780f10f421e7c91d4065814a019203cc2d10ee1019601b807902162754032808b015e0b444e6912d0136189c3e684cb170a446c224844d0b92273c13889ca815f00dc03c810b13aa189c4e380a785a2305a052c065011602f400180790a3a03847ea8f7701e219dc81d80e7103641fc40b407980f224d40578079014e24bc1a680a5006d029e03c80a7125a02f40018065011644b4908809b04aa1e7c01b8cd5127a13243138b852236112422685c9126e09c449940a7806e143c03c80af0f3e1e8405e800300ca022c75b878f0f2a1c647f0847d12661354870804507b2092c23084fb081224dc1e09056814b14a449e407980ca022c05e8003149a01e405e800300ca022c6aa8a4d014a30dc053862d017a000c032808b1aaa293404e87f504aa466c78f881b056a0a321a2cf6501ef1f348cd40bd806e043c08680af80ca022c05287a10f3e3eac48040a580ca022c6f283bb014a1f3424140a580ca3d940454079902e20642414065806e019400180af014a01e4522810f0ef624b2052c0bd00f301e405289d481c72a841ce896a817b02bc0729023065a405452280650006192c3bd900500da00dc54e8ab909162ada057c0370a5e02bc05e80e3200a03dc41b8839247a01b412cc7a901a903de0578065000646f43c78f831ac1038e0328003015e01e401b84bf1a5e275205ec065000602bc19a8037063a2a8470340af959a02960328003006e01ee25f850d022101e60328003021a00da032c0a500f2019405e893280cb01e4052807b00ca00dc16e8ae701c642b456140a580ca02bc03d803702160294313807b00ca00dc286846f01c624bc1ad80f5149203dc1e3825519aa18e42128b85084624d207ac64b097e14343c787911ec23e0c3a28b51085e1982071c627097e193c06f834d23421e3c3c886e91ec21d145a890c3085e425205ec0e300f50296052807b80ca3ffc03c89cb015e240401b824b13aa09147e7406588de096403d87491f8a3adc837832d04963de41a2800700ca275203dc0bd00f200dc2978f8707c6042c07a89cb00f61ea207ac259006e0f8c08580bd097e11bc07a83e906be01940038f7887d300dc4e689c312b2251c4e740f590b203d43c743e3817a01e41f191bf07d21f344e587cf04810fa612c835300f200dc7c384bf0a1a0fa41258adf15ce09143078e3087d30f8c1f48829104e09021f4c3e3006e12fc4ac83e9001a20ac12043e988de1c7a1f1c079017a096401b84bf126624d44ac8937128e01ec495890110b21e4405287450731096640c881700f22ad405e8241125a096407a874a84b32adc01b84bf12b2042c55c807b138902f612c8ab107d20f8c05e43e9869a0d2c4e28805153902f612c8ab1017a40b212cc3e904b2192c3168037097e14341fc878b08922b121fcc35320ca20144e343e980f200dc25f850d07f214c43a48fc5203e2b0c125846107d10fe62228079049609641f4c037103a206c5618ac71dbe) (ReplayFast.packedGroup 6 0x17c42fb87d50bc6086c35c85ad02ca01cc8a0815f228a35dc6828d9905e6017a081c6b30005032e1258747037217c40a540a9988a310c11e80830bee052a023c24b02ae04ac7f983ad0006011c1ad92170372052c3d685f11c52056c0ba817b054636341318d88808f011c02680a90a92154408f882c808f032c07a880d0a96011c2fe815b0412053a023c80d0b7e16ec04186070e62083c90091bf1fb6011c03840cb8be217dc0ad870d010502a6006804d008201fc081846d01521dcc06580f5101a16ec54340cb8be2056c0fb8153029a32142a68add06ba032c12d826c820700347fb40f7856a0b3c5b440f5829603dc0014029801a00a4009403f889e00fc50940e985ea1c2453d40b7801a2e1a005c105001622c4082800b016e1ebc074852f023a048c89b810b0fb6040c13340b7820a002c074855b0a9202dc30d9045065a486445480f5116a040e39785250a0221a207ac0f5206d02de082800b00321f6a04cc51109920442005c67d011e002c074800f021a080404c809d016e224425f8b9502063d8444686ab111102de074800b0cfa043410080990a92156c04e8621208a0cb405d808f001e19347d981030d8623740c38255091623bc05b88eb0a0221d204cc0e9001619f40868201064e14442ab800f0a920704326810f0206000c2e387b70f76170c2248c6b08520262100c7d704021934047809d1f661f9a005c0e901ca1bfc27c86490016043408780f10f32023c19391af20321f9a005c10501d20994072852f0ab604742a481230016406431082678d163fc2005c0e9021e0a6c1ba83710016003c3d187a702061eec31a87b680171bfc32484f904ca0394007800b064e043c07887c9011e02748d7843684ab1e8c90c88548403043c3cc41c1821e1eaa074c1210246070412a820104ce1fac07480b7112a21e433d88f284cf045447940b78c6e047c091837f016e0aba132c6550dfd095608288ad0403269c0e0c10504aa070410082590fb6006445842558382080412a826504ce09bc13889d90f3109c634a87ee84df0424100826f1abe04543e1426f81020702133c00f216612cc13386010e1d099e00790b30966038428d82671d71099610081c104ca0966070869f094e0962133c6011abd09963f98105116a045447d425981023dca12ac1050242048c196830d04aa22d444d85c5066621fc55287f284ab0484091832d061a041411f8883068e0d2c1a68869108e47243ed423f8242048c196830d067e0d0419d833510861f5c8e488648403041410041c1820a0704100c8ad11ee08fc0828201115908fe1a0833b066a1fac43c8a45112908064698cf711e50706090811d0296146c2ad85490382136c2698621040211fa0f8c6410a65070629985f70d1d05ce137826682970a2400141058006048409181f106560474122810502e6070433f8da1039617e47194105801a0484091830d0ab6155c08e800f023e1524082823f108609541d584ed02962194140828484ab048408f87391dd507c60f88244849f15242ab85c683e3000c1d4832b03e1091600182398aae048408e854901cd07c60018121023a048c6e18ebf1c8e1f0413281c3074a187a082c12102460c34001811d023e3ad47178df91b4207c40828127108608e43ff41c182e6000c18f812102460c3408e82fb09da0eac775417380060c7c090811d024638bc6bd82651c6a0eac33f4105823a048c73340f787521b2a073c5c7051102f61ee806923fd0296006823f0fea012c7d381450cd9003605280e7001a0eec6f291ab233e129c91c80bc814b0414073919f01ee0292082c00301ce0eec6f291ab09aa04143da87b9025311f4487874a820b039c8d584a7000604143a58f830216003491c86910fc5041607391ab09aa129c006810b020a48e43f0410581ce46ac253800d08fa48e43f140f781ce46ac253851d0aaa156420b8fe90cb6397a073c00d01ce41ac07b80e70ab2151c30c800d077e15541de80030b8e11643d887bf0bde0ca44c640f781ee003407384590f7e176c2ac85470c32155445280030d1206f42e38f131cca073479b40f781ce003463484590f7e172407b81050d1222cc45588b7114240446758646820b003407384590ab2151c30c83bb0aaa3cb40b98f3281ef3e14073c00d077e039c07b8105116622ac45284e3114204a47ed868b0b920912082c105001a070408a84430fc50706407810501ce00342e481c10bae091607b85590a8e186400683bb1e5a0914799846908aa417a122c3bb0ab2151c30c8f2d0aaa05ce21185c71e6d041607b800d0fa201b429a40e781ce03de33b80a481cf0a941de800d01ba19dc154880f0b921ef4125845d000615542a385c701ee039c46b818711b61f8c45c84c9048a11a41aa897707da1942073c5110006170c073844d0ccd03de3de85590a8e18641dd90b1025a3612073c8c911961abc3f040bd814a02f400c82fe817b36c43f840a591ea13fc3f640a181420e7c1d08ecc81433a041ce8e7281170fb4674408783aa3672032c6d30d9238b40e68ea480b30e7c73a4037806e276c5928341163100de01b833d173500de502833f13ed000e02c8065000629346aa8087233600dc288881b06ce205a043c065068a0162001c05900ca02ec01b8003021a039a032c037010e01942b4800280cb021c0328059006e)) (q (ReplayFast.packedGroup 6 0x118c12c82d31ee6130424f80e703ee109c19c42ada01e118c7c2870f055a0d0419a87a5120e1b6c4ff862705ae1092156c09519ee118c7b984a30e1e3e141e480950cd20e3c1568a03143a28cc18b831d1dca46341c480dd14590ab63348095201e118c7c2870f07920ab428d838f063a04244d08989231a0f0c4cd84e91dc90ab6084896e80b30164768402d863600b204ad00f01290a261c59060812b146c334838f0a4e0ccc070846304b2116c00182d31ee6127c35880e703ee0ce42a085430a8a177c04a82ad0cb60a24522856d05ce252c19743398a4e04cc353828881cf152408e855701cd0cce4fe8187066624343258642866727f40c3834101c6104a164c3af07fe0e44332419d8fba326a0c9c2c91989064619981911916346c6898197039234120c8c1911a2a32340e481931a0d06460c8819d190e072464443339a3a323c0ce8d1e865f0bac3e587ac857b0af41978d7903aa38da197c1c9039a36ba180c30b10b90bfe17f8c2f1876074c61a42ff85fe073c0ea8c5885ff31b40e88c528397191435f8c6d039630d217dc4f70cd50bce1798b4e856b0ad421d42f78a4e1164037851b1842036c25487b085eb11641e242f39d2a278a037c4590bb601bc1e242e185c23a6a16ec2f305ea0b7464d42f583a2074c64e42f3999632940e78cdc85c307546c942dd83aa330a168c4590be2318a167c1cf1b950b260e78c9e858b073c6e442b589463dca156c13304db3f0413642a994aa246c087810914b20f344d642a581d60c5214dc3730d1509862528a6a81d3098407441f59d4e38ac0fa8df6852337ac0f48e62851f11342248a16843b0a4c148821c851b01ac1b14027804e2f3a140c911021e28c213ec9f1021e241213bc53b140109d608a8b8a8197032c0c3427185da1294253875484df3eb42bb85c684af09bc12b8e89038a392212bc1d304ad09be7738e39038e39e2136c5730c0d099e2b183f10b9909961148002817f111c1e1851308ca10447ae87170e361ab467d80bf08e5098e0e381c31dce3f046da425b8d7e096c0e281c31869096e62981c9185d00e6195803884af073471242558266150c406424181de41f211ecefb1b72074473e4221928e15aa10dc6851eb211e42e781bc84031b040c68604801b00348f241f7801a25320f3c00d1f550236006808c838300340f34199801a42aa0afc00d0859051e0068fd8827b00342db4107801a470a07ac00d207502ce00680b281d7003407540d9801a438205ec00d207d02b60069070815300343b940a7801a3f9a052c00d1ecd025e006810680f300342ae4013801a004a023c7f70082011c6098097144e26547ff8b7f0c521444053863d00f22eba04bc7f718260104085899480f3105c0c34047808e13443fb8079012e288c7ff880516f62cf416283510de9025e268800305a2101c195896110b625fc3b78b7b030e2eb436e9211225a09f454440798006189c023864b065601e2023c003008e0cb47bc82b1012e061c1958368812f003419691471ef2092c02087b7000643847d58009121a0d541a9894912ae0d6422b814905b6260411189210256179c195859710ad011e02087f71322000c81b878f1f060cac4bc4041808e0b840204047801a358c02391e10082002c120809705ba0ac40018405014a46fc2be8023205202a40c389bb14c2174454a40a9a1861dbc7c1832b12f21a4454640a5880a0cac0528a9b15262a0c2798a8a814b406c4b89029214a1dc45374097a3c21874001832b0d0a3c4a020c00d017a025c0058013017a027405480d9093e128430e80ed01de01047e08fad0b8e151439f404184960eb406c84a3008202b405e800b012e02a4052810301ea115c1048032814b002c0548133014a04aa05ec00b233602f2054cd55015202f63fa812b0c3a0a2a054c24b001a355430e83b72002002c04b80e50e2603bc0098ff701b21b9425080db027a04ac054814b017a3eb420d846b1d1904f6006800b012e3fdc37280ef0e26004c06c84a101b6355430e83b7000610cc088c32b13190296006854500961ddc83a8097249602940a38012814b003483a9071014a3fcc7bc868507190416025812a819f033c6ea81c91cb5033e0ea81cd1b0103360668dbb027a39fa066c0cd039e075475040cd9baa074c6ca405f838a3262023c05f05ba011a065ca310122307202fc0cd0496055c0018199008e052c02f87c1074e178c08280a880bf066406680cb05de092c00187c102962e2431f85ad0be2178c714874702ca057c0398d771a0a017c6cc40cd82ae04ac12580cb008e03341d981570006033c11e820b0d8205d422285fd022105d604185ab22de0a7c30340cf8496032c02380cd07661a14005815702ea033c2f884e70d6e092c001812702b737046ee81d31b35033e00687471852033c020804d00e63fdc075815b04ae070417b860683831d4c2c685db0baa123a0bac5fd00fe1d1a066c24b02ae0e9c1ae8c5b0ea60334406415b801a032416440cd8602441a065c1570256055c06580cc829b118427340cd84960ecc00187c1019a1cc480540cd80061f040dc8c5b037e084406640cb801a002c12581570006032c0a581bf0b7609049008607088a044603f832b051d032e7ce85e3008e0e9c065824b02ae0874082c221053e09da065c24b02ae000c05480cb0206) (ReplayFast.packedGroup 6 0xcc0c083a701c23e8c0df4181855600240198281075a20342de85bf00060aac07ac2ff187a0384057c24101cd00ce095829705020aac00481c9000e06047b481331f42150c0de80af226203d404d845700650a5e1408295855609541d6428180060aac004819f829604467d08110828f3a047818d250dbe383a023c685008d038614b82810c260aac0019125187a0bfc7bf82a10112067c86380ef20a20c2c8189001052a051c0e1829101c20f7423d42a18502184c7bf873301e10a5e155800902950a06004828085233dfc07880891d710a1e32a8ed685030aac001815b8502056c0ea81d11d090a06751800284f7170c51142779892181a133c53f03ed098e1d086de83b3076438283a284bb09dc4fb41e3850228320eec29103c6077470d423d9d4a3a1c6ce81d5000508765048a07141a138c507421b89c200644de88ff093507960f281d103a636fa102c2110ea5079678481cf1bb5073605982ae807f009c5044037806e00fc198844f05e5072608e81210295070e7c685088353146c293814b01da3d8c0918508810b08f417081d3039e3742014c029010a400a014c379200600a46574173852e05cc0e681d51b05057e093815e833b0a1c15681d5039232f20ccc2e502eb01a412e415598e630fc0ea8c7e824b04940aa8175055906460c8811903aa33fc69b8e191e6a081479541199e1a3c1c77b8e130232338a0c8cdd91b9a35d465381191bbd04960ea81c9024a08dc0bb8cbc82eb05ac133417385760a5a07bc0f7058e0b2c1598a6481ef03dc53d82b914b9057e6ec8d7502d6329a0aacd731baa05ac65240e782e62ed206fc32706422e42065c5bb0b5e052a064c5c31e19031e15f896a8183037c339805b061d01a614580891d19002612580088047102c62e825f07b20362004c0031f8200241d98c5b0f810026060800900460324076808f1f82000c1d3868900d204840d885b51f3a0664039807f0bc6171c1118575031612ec01281750442057c14983eb0622192406380cb02160cac8d68dc1024e248a065c32b1b82349c77f8f0f024e10ac4dc40c78ca6032c19584c480d300241d380c11f82000c03480e7020d008e3fb80030072002c06080ed00123f0415883a7020e01a40d88f9d00d216d4020800b053e171c10d85f10bee11dc2bb840b0106082c22b8067034e1d1c04d808501120f7c2be84df0622127402980230c4a2e1202fc19d039e017a060c0c10b6a3f041c985c70aea031c0aa800901823e742da85c70aea28ac0038c5b0362048452583b30bee0104041845704a20ba20aac00901823e742da85c70aea28ac003829f18b606c40398b5d228e292c2f18223052616aa063c0f11efe09aa060c0091f82000c005803900d20e9c05b409f82aa031c04f80c100bf017c64d415582aa064406087d883231f740e18cb482ab35040608c9c818f073c0e48d46813f34ec0e28d388013027c1558c31013e0e4c14f85f1055620fc0058f79001220141b283191eee05540d48fb7043a0a2a004c09f107e3f04004409f9f820e4c41f828b043a0ec2034c2bd107e00260c882d300060aac15e85f11c5203b4077825b185a039c1c9829f0bee18fc2f18685074e3eb43fb804100120c3486890610112038428182db05260a5404f801304f616b4063805306564512029c0230afa0a8402340098006039c07680ef0082096c616865b0a1208a427a806900e6120440180090136001c02940698082000c041806901b2001c7c985ad0e8e0d3c17c8d8f04c60792169c2ab03220af41d68393043b4144746419185160aac15e8a2b074e1a142f185f1072609ac7bf80f12246000c714800700822ea410e82930f8e0d3c6c781911c950a8622682a0857b052c155c3a907563de20ccc1991e9909666e781d51e5d00ce25184a70065091e12c82468467346411981d5055508ae11582bd039a07546bf42bd9cae07246e842ad9932073465242ab8d7a346214bce5d1e1207246ed4289820e42ca138cc21040e06e211bc0cf046d09b61c9908684cf07346b3423f847e1f02131c191039e35f212cc259039a07246e242599afa075472441038faa040a11fcfc100c908a67b19117029502fe26780be83230714131413f802e099a09dc44707e9048e30b830081c30a5c30a40958246184c03c40598652000a010d007071e19a40708259012a403c0018021047e1bfc32480590fde04243e1405980b246ea038c02b0105008628d80e108c60394078870f0006403c04a809f0112008417b830d062a0cb432487690b9219bc02cc78f1f061fe2010c51b01c2039407884630e1e403c04f80891ee6127c1c785270042090c038836f0ba609cc02c4071871e39bc13882e680b318741868c6500b1008628d80e101ca03c4231870f201e027c0448c671ee6127c001838f0cd20964293807101b61e6c3248021049217e438482ed02560af2010c38f0cd2038412c851b01ca03c4001852708c63dcc24f80db051209fc387900f013e02248628c6700e2187425e84a7094a3e140418339006a014c2af85a1055638a426b8157065a19a41c787ad22f216b42c1826d0b321d643b1813f02760084114819084db189c86e425981ca146c293845b148229140018463201e09647b9849f0d6209cc17383390f5a15042a185df04d9038628d86690a4e0ab4070845b0006)))) (q (q (q (ReplayFast.packedGroup 6 0x3c342f385ff1e1203fc7404001849200040238f030b4616841e58ef100923bec0508cdd07de36f400d814b1d0207240ab8c6d18de020c6248f0901fe383c0c6820b0056457461080d90351028602380411e05011e12480010b2a028403f804b0c1a181c00180cb02961b0402381a4814316540508d25049200040a58dbd1d02072466e81a7027a1b042308f09016a3bc41e584890a8603640a281bc81430924000814b00e601dc15640498bfa3c32000c00304923a040af8f03000233740398183032e349470780a10dbd000602480011de101260af8249039241b47cf846109aa012406c400182be3c0c1248e81000201dc7868d250bda056a000c24900023a020aac1e102a9057e1248e8102ae168c0cd81851e8e33747078ef1003e005c78685e70bfa3c2477d849307de164a0adc0b51e11055611a8f210cbd04f600a8efb1e06181c1f985650b9a1b04707413582c20a0c377413380ca1f042d7838282530c9c77f41199f4207b4616825b045e16c42d98240822703b40f840af8006179403e80750102002c2fa85c7048617e401185b50b660f2c21f832b1c8e34a4788829d1e0207e42158b32811b0204124824b0486000c01a813302aa1b2c6408095037a06046108f6d0c76180c2a9824121de0a2c0cc82ed0ece480201ac0030016150c01a8243037a092409586cb00fa01d404082490486150c0de80030bca17d42bb80230656391c6948f11053a107c1534035826a15142a181bd037e00d48068128806b150c00181bf01ca06f470f8119200e002c2ba8009006a118422e80bd222e31047f88123060618ec0578325027a3baa01ac543000606fc07281bd0ada182c2ed91170232310470f85751fe2048c31d800b200e00246248083006a08441468f231d523ccc1cd8113200e000c00580af1bc202342738421095a1aa2094c1290c1a182402081479892020a094c1190a86000c0df81bd0016118403f8077017a051c09485e90ade06647f8825106de1cdc009412983b6401c30282110d82450c0af823d03220e6c27589b3025229e20a3c5a1035608040d341198006150c0de81db0af215cc2bf860d0c0a01fc360832b023104d611f8002815f087400c808d17bd02563a986ca80a30e8402840019f7e3e847828fc1033e04cc2a18f691f7e3e847e081bd03b60ab477a81330abe04ac0ab8fbf1f423f040398cf10a9e000405081468003384404a83ed0846000204acd2304c63b2a000c5830002166a046c8b117c613840a68bc709c62f42020c07d000601fc0cd814b0082441c2c3860901961aec10880e502b615bc0468095062101060c785e7000e01f40cd814b039201cc020814d0096480409a40418006066c03e814b03460104001819b00fa0bfc0a585bd187a16fc120854b0a86072420180af051606bc2d286fb21dd06be02180d91ef5068e003819b00fa063c2f3814b00e604d60de81bf0d160a1c54883770269063e2f38003033601f461e814b05fe01fc039851b201e3e1438783c501b6068c7b181a9037e174c111818f097506a62de90ef04820a2a0d1c1a12402011a064c32b019104a608680f30a5e00fc085812912e5062e06c809b1ff904960928236830303940dc413d87363a1a096c1dd03e9044e5ee8bd50892061a081c51b22560a4207ac4a52105029e77e81d51ba5022e14f85c7014e173c33c40619e7a3282029c05319ce3c541f88f1880a7014c67283f31e2d014e1f7808a808f33c400382e700fa0bfc0df80e5037a01fc1b78047050e2a42023c0070d163e147b9851b00de03c40d48261031612ea020c04100fa01fc0038046808301040db85bb00fa0bfc61e848701b6146c01940418b7601f4039800703720104111818b05d901060dc807d00fe001c020837d008f0bac2dd81a10c0d01062dd85bf0b7a01f403f812100663e147b9851b0c8204f454340338d16001e0038281055600240018033074e20342a185bd0b7e04b407a4033855600241408033039202dc00383ad0256000c155914301c201fc042807300820ba413f80530806040c0238d971d0209a4735404780060e3c02381cf1a4a03e40f58061000a10ac2f381e480c31a6c36881270469011e070838f1b7a34346d180f903d60bc41ab86fd0d3a1ad4089804708920016030800500c5040e00182ab2286040c0e881d31b6e342421181808207000c15591431b22108c0818d05030303e4023c0471449040e0ea8d1d01f2049c4db405380060aac04287f7071e033434286070ea61b042ed81db020606040d181d5024e37c468e821300a5068e1958d8c8303000c1c781d103a635b436f8d0882070cac0a3400780660aac00481c90206001c02180d882070a0414a828105560eb4004880d0b7e16f407a800280670a0415580330302040c0d181af0206060400482ab0392001c06c85fd047506be081818100120aac01981c90d4a06ac06c80068207060414082ab006603840818f6d035e06ac1d38fa2835f0a0415580331eda040c0708fa305020aac019810303020e9c1ad81af0bfa020a0d1c1a3075906061408009055600cc0708181074e0a8414b8f6d057201040e482e90c2218742b782ad00ee17b415982228573000c01980090556056a159c14901b10ab613b8082854314147c74297852e002401982ab00060bfc61e80e10482162413542978502) (ReplayFast.packedGroup 6 0x35c07082d71432008450f900f1e9203a44f480e70a2a0dcc84f83270126093413c40e98a2a18a431e40e7827227e2070c2d72166023c07080e7220603a2073c0e701d300845ff40e7a166023c1648a3d16ee33ec52287831ac22e9a070d0b3011e1cbc0708b7110da28f40148cfb036a2d4a070d0b3011e0b5c88188bf005219ec5d040d7a01e3d244c2890b2166023c1648a3d13163d84397876f13322552068c007178222ec0688bf517ee03845fc80d7142e0a24397837916de19ec5cf40e1800e2f04068802117e9035e0038bc101a22fd480781091305034600380d7173e2f040688a1711762fdc0f38a4517e629045b78b33057e0cdc4b5843117f1035e0688a1717ee132400388bb1782079c5f98be91ac2477c3c18bf90e8a1cbc4cc8b6e81a3001c0868bc0818b17c42f9809c816739f466183ef1cf502b601e8df102e235b202fc63f1c520fcc02f829c812f0394927406380c60a8c14c8096813f1134780409d9dee338c1f78f00801b001c00682e3000e027c04e800d015a279c06b8b66815b003404e809f04fa003404f810922fd027e04e809f000e269c01080c513e9027e00380e713cd02760058319013a02cc7bb852d01de000c0838013038211b40358c4500ea04ac13881170f5a16b40b3805e813b001c00680b3016e000c18c8267038201ac622807502d23e6c08b90470f5a027c1ce8952801b0034802809d001602b403980d0813b001c172400d800e003404e80b30c3a0b9407b822700050036003900f01fa0034434810d0fa5003680780fd01c2466c00680e881fb001c4f8827516cd03a607489ef13d226744f940e9800e0434073c01916d1038600389eb16c604545be40d78216254a062c019171d02ce00380b314c6297401089a714cd02ce0038a5d016604344d740b3800e29741728327016603dc7b281308167001c52e810f123900766618e7f18a6315400081c90296363408d8015055a117423080770bda3474741801d010e36441f8910d0ac1021e00383c90c460f2c06c851d0a86036c0df86a501ca174c0e18223061603147464039846608ac2158172801313540c54007807200240038003010e02cc12a8064819710d404340b3800e0eca054c055010f02cc04380a91b85021e043922c81673a1c0438ea4815307440004039855600e4001408783a6021a050c0e7012f04647464071824a08c2031c2990546039a02ac7c10b6a015202ec6c70f81015601a85c6809301241f78cbf038a3332024ce97038a394a023ce9f038a396201ed1451cfe05646dd403b83d20e5c09a403181de14fa017c0fd040e06ea015c22d0005006e28a8f5a800300ec740807500360004015803b1d02090c8b38f0902a2152c0178047006206242058cdd1de23bec1f78d2507b610ac59981f9037a390201dc04719ba00bc77880311df60fbc015801700360004112803d1a4a015461c80490c12083401d405599ba00741128ef11df60fbc00b8f030816181c0be91670cbe076c10b820d0bb21a4c7738e41150a1a6c02a815506820172024c01d0bce30e478481db0856028432f86930d321a5c34d872b0db2018c228810d046900f611280310036000410c86070e7600ee7cd814a806300bc778804719ba0004231846100923c3478186010bda0fc42b18e811e1205f454091650eba1a5c003837b007900ae0178ef1008e337400d802b1a4a00c40248f0d1e0618042f6815b1d0100c600d802b008e020c0238cdd005e3bc477d83ef003600ac692803100020894125824300063c342ff85ef1e06102c7848757085629fc5998bc102ee05fc0ff81d8805f011c66e800100e23c0c017812f00ea02046de8d251df600540bb8565003a0fcc01d86990e86166c2c08f090bde0232017c0711e06011c66e801b023e0004740817d015200bc059860d0c0e001c10c91670dae12c410685d905263b9c04b830d1c6629a2059c02f0036047c23080d9079100be054804700e2006c0008031005e02cc2308f0d1f3e001c0a580c58796150c0de84eb02920b8a059ccdd18de0312054c04719ba01c47818e8102fa006c0008c6f1d9a02cc018802f015203160628dbd027a052a062cf9f20da03d47e440a99d9a011c66e801b023e0004222846107923c3400380a9241a0312059c0b30dae054c303854108c20f2a059c11f025e004c05980691ed6188c07380d7134603840744071808e337400d800118da31bc2c58f4708020ff478685ff1d0201c461c9173026e3b340bc80cb042a01ac00381010935032e02380491e1a17fc041407180923c342ff804700e2006a050c17902de3b343718dbc808f01f403f80470082181a023c01b004a00048b3820d0256052a00dc0011c1e006c66e80a11de2100c78180471d0201fc30380731a4a1b7c097839b029608147734047808e383a050ce0f00363374050807d1e06006c66e8e81019601cc69240cb82ca158c2c1801b19ba1ca436287430b360fb403f8efa8143383c00d804119b9011e00d807d19b9006e00d816302ba05ac7408dbd032a3c0a00dc001008e006c1f080a11de23e7c7a38f0307e63bec2318f0d0c0217b4740814b1e120f2c31181f30a861514003839b1dce06fc14d8198814304fc1f78f0300923bea023c017002a011a00dc01f000200ec34c874300363c0c09f86cd008f3bc40978dbc8037)) (q (ReplayFast.packedGroup 6 0xbc0dc83030061044623080288207167403c40d18006052c2f88c5d00b102ae1ea8028813305fc068914280f71364014406f9c7638f41f783ed196a38fc0cd85f1015500de22c807b006e0264055806f1ee61d4c2518c21087502ae03e814a81330bdc22c870f08b202641e483d50cb902660018453005200dc03d819d006e01ec0a58459045601d41f983ef078a17ac1b540378a36000c01b8fbf08b201ec03a8073055a044201bc12b1f7e01ec22c80ab0c0e176c01b8c69023a1d4c041845b0096010c0758533094610f428182a50132040a003c00704b90636003821a8317001c0f1403f800e00fa0c4c0070551060e00387ca804f001c0134181800e126a0bfc007058505f6003827282f3001c1da4177800e0ee20b8c00707ed05be00383d082d7001c1664169800e0c1a0b3c00716b10066003801882cb001c6cf4163800e45520b0c0071161057e0038bd282bb001c53b415b800e2f2a0acc007141105560038bd08293001c5e74145800e2f6209fc00717b504f60038b288273001c5054137800e2f7209ac00717bd04c600389b28253001c53d4125800e25d208cc0071731045e0038b92822b001c4b14107800e0bb2080c00709c103fe0038b2681ef001c59540f3800e2cb2074c0071289039e0038b2e81c7001c50840e1800e283a06fc0071419037600389f681af001c4ee40d5800e284a069c00705d503460038386818f001c5f340c3800e2f8a058c007166102ae22c90070bde0f1201bc03708b20bd42f78536806f3efc03d84590c0e176c63481b90006001c29783cd006e0e2412b407b85a201ea04cc007062a0c4c129838a80f7116463185e30bf201ec7c4845908be000c04c8059070616cc15a409980de06c2049c00705cd01ee22c807b0bc601cc1e2407b88b201cc29c82fb0a6d017e026802880b3017c02bc40b005100b61c285f7053900a602c802d0052024c4b24029805201ec4d380c7005a043c02b89890cf6255202bc07b0e5e015a049c02900f6269c06b4057805a015c485807b0052035463480d6805b015c04980ab00f6167c063850d08ca015c0498a1d099201644fc851f00520c743268d61235e1df43c387830f0a1e240478fe10e6a1d1436787071f0e25dc4cc800313d22a6450a89b50846107416a822d005a1d0417e81d6812701ec02b80590052024c5d2880101c1024e03d8f650052167c06380571002034404c8bfd01ee2fba02bc02900ae041a03dc07b005202c4063900f1316042405880c700f6024c60240b180520434014807b143e038c297807b005202c406880d318090166014805700b2039c02b80c70052016421880fe80af01ec4d38c0500f6269c807898b00ae024e049802881571f7c8cd8a1880f701ec33480290042040203dc0070cd200a401080c700f61a2c4638ba5021e26248cd8fbc80af0424014c007178e00a400c8a068053001c44f802903ce2f0a014c007178e015c5e486270052031c06180ab0d4225ca061c007177e00a405882cc8157001c822832d0052031c286862709921bdc2988b910e9a354c3a2839916c1015e0038029177e015c40082cc80af1cbc0038bbf113e079c5e18bc716c218a401480c718961a3404782b1018616e483a89728053001c8078973177e00a45038d9f178d00a60038bc700522f24003900f12e6227c144832d0d2900a6003900f12e642cc28d889f0e5e00a45b082e71722015c06f82b680f7031c086807b01d202ac91c809880f7031c086810f0f66242c0f3807b1309016602c80f281af043c063405980b20de4822810701ad016608380c701321bb44f4805913be47c425a80dc80b3099419b84c900b21c0a083c10d018d03ce00380e701e602c40838101800e031c07380f30162006407440f381ce04040798098820f006450f4101800e006406a40e7818e039c07fc10d143903f622e8757087e0f7427b892901e1039e60280c7021e29144c48b750d861c9c3168bef167234d406840c7800e2f1406380fd1435031e00380ff1746039c0798c01178a031c06bc0990dda035a073c0ff1746039c5228b7281cf001c6018bc50676300c06380e71801031e0038c0101fe2e8c5e281011436354c7b2904516e630945fd832d018d03fe003810701fe286a083c007178a041c5b9867b1801041e083872f1805041e600800711862f140808a1b03ce25c46974101800e03fe5e280fd822a300206aca1d0133024c04c8a1b0a2203544f482bf0c5203fc5c140d58132024c50d80fd143204044fc80ff01a9040600380fd0c3a02640498a1b01d2287c24c812901ff0a3c50a40fd8132024c50d80fd021e242a07ec7df233503a63ef807b1432043c8cd890a8133024c06880e101a6026460180e7065a0cec5528b7281cf1a544c3409981c2034404980d30132038e087898a81a7001c3458f65208a0cb40698d5301ce03a40718fbd174d039e5fd8c0317460c7455040d3a08a0cb47b280d316e62fec063c0c71805034e822832d1eca039c06980e981322ffa069c629057e4114196896b170a112406940e796ee038c5b840e1812603440708f650a2e309407380e916e22d4c5b680f788920352074c2bf0c5219ec3408b9c81cf2e8c5b986eb17f5038604980e10e5e2dcc087895481c309fc06b867b1746043c4b240d7800e0de431984fd0bde0b9c737409393fa) (ReplayFast.packedGroup 6 0xfb41f98cc4807f102c01f80288073102c0148015008200e402283ef1992073c6514045859e3a42020c40b00520054020804507e60b1400b404583260052020c3ed07e214f201fce9919920fbc748403b8ae6040c7cd40399b9e073c74c40358316058c4cf8109026d00c60248014805b011c78040258a5e05bc01084b8804713740144019832e034a004c0190c0217fc2f785f90486000c1248075003a008c012802d02420024101402d80ea00642f78003048617e42ff8601049201f400e8025025e00b4014848101ea00e40e58031079e135420784b7095e0f642c88071100e0362018c0190bf2000c12482430bde17fc3008075003a0094097803900fa00b40148481004600bc2a085490af600c4038818113723e1427380408063053c14c82a31d1900b61f083cb0a8606f40ce822b07e6033a012c07d081600a4016812b004900b603e812b081600a412c802d03aa0182016c5671e49009601283f307da327c0ea8cee804b00940ea8dcb1bae328c2d48d0a804b33f41f78f2880470064124801d00ea000c2f785f9005e090c0118025025600b2012c0230032092400e80030bf217bc2ff860100fa01d401282431f2a0e54610843f081600a40178031006a03e40ff81590272111c0538f30806b090c01780190bfe1804124807d00ea007401285ef184210fc0188395081600a46488c93006a04e40ad835502d6269c09f40358b96111c225815f134e0522018c395081600a401880ff027a111c6484031872a03e406b40258032092400e80750c0217fc2f785f9005e090c001812f004a00b6119817301f207fc1ca80d680470924001807d003218042ff85f90486008c0978247004b04840dc8009837a150c07283cb079e0b0400480f08047014c02b4019811a00d40574007800e14ec20c40179d1e0fc474c4015802e00542f58024802b00540118015002e020403a80190bfe000477b8ce31e0234a42d48f10804b0054011c0170102017200cc015002e17ec2fa805c802b005400b8243049204bc040801d18e631dc04a86cb0c0615c416080da802b005c00a85fb0bea097a00ac45f002e0f641eb83fd07f6090c2fc80150492054200bc01700323174233845f0472008c012825f0be2168c7cd80a8804b005c0d68018804715dc16084af07b202941374019802e00b40148461003201742f880a8802f008c00b80250c12181c2d1801c804b00940a58023028d009600b80231ed2006602e90b11f35005e011802900323e7c00b809c803300a416e808500320fcc7a380cc8047072403b846108ba008c17f8c3d029602a42fe85ed010e005a011c4611f3e3efc2308029002e0e1200fc0250046016200cc2dd00020114059401780520074000801908c6017405985e703a2007c00b8db70062020a00fc157000232740c2803100990066014801d02ae000400c85fd0bce02cc0e881c700de00fc00b8eed1de636dc2d386e3030a3b2470481e901f600ec0fe844708963b94690820f1679005e0ab83ef002e3bf404286e3030a3b2c705801f03d2014201fc1d11f7e327200cc0290002017400c80770bda074401f8fa100d5006666180191cfd005600a80291e0e338c1f98f00802b0f8402e8249025e3c1c6e18ce31c26159400a85cc809b32b466f8cd902da323a012c025132100f601e80f2808304348c3403d81d2042c06b401d801a007403e86010bfe0174275800b09cd007600281c9001a00040a68003201e466c01483c9003a010403f86070142071c03787530bb200ca00ec00d000a07248cd814d079200a401e85fd0256000c000801d03a200fe16e80cd07e236da01ec04d00b900360028001000600f401f8527134e3e1428d80371ee61c3c01483c9093e1294026805d00fa12ec0e486070142071c03787530d76084407281c302460734006818301a60a12026c003000a00042ff80411f3602cc16e8045810a07441f78db6807f00bc00180050056000201ec02f000600140008463005702d403640258b0a0522011c52f021e00fa00cc3f11cf500162f885f7000a01cc00c845f0016008a00cc02d00ad00162f885f70bf200640028083005e0094807804d0052117c41081810afa04344db89bb089a4132012c02f00063edc0228180803300947db80191b190096041802f0302000c7db8045015a13ac0508028800b001400cc1270005001611285f11f6e046c01e85e31b7e36ec6b6817b004a36ac0398d0903de00ac2f18fb71b7e17dc6dc8d09085617c46dd8005016e35ea002cd091ea21d9434e8005003203e46da829902a60f6c0a240b79f6e342408f81b11f3a082452080eb1b6a03e409c80fd044102b67c2802f009a0632050ce7d1cfe0fb473d404580fa015402284bb00fa01cc03f85e3015a16d40d88f9d0b8e088c2ba830306de034c7464045849e01f4039807f0652011405480d90026178c05b8089020e028205bcfb70726421c135828b01a609441498f9d015b087c0d98e29015a0622016c0c5005902d605a8109021e09ea05ac5c300b22642036c5c3007d01ae7428d271dea3c1478780b519c10176205829d00510166486810d024900c6001807300ee3da4018402f9eee002c05b81c100d607dc03a806d063202f406c8003005e3f040d88c5d00b2034402e402f805e41b4018cfbf081600a4195829c805f11b429682290296))) (q (q (ReplayFast.packedGroup 5 0xc8c006400f88c6146c29984a30016003c008c067008602e2007c00b0286118c022870f0012014c001851b0a66129c25282450026003c044861d055e015c035831f00e6068469380a11c221b7c782400b801603fc00482450022466c80780f701e600b401984e3009d0046005802f01d200f400580ff005e118c01b870f008a00b407380910161002e0118011000600a4341802f02b2009c0058029001200c4020400b80fa1d4c005404182960e4c0fd85e3025a018c0ef4031820a01aa008c023000600bc0ac8009048a00440af814906aa192c28881550066189c264810b009e032c3c58125088a466c01f910700a600c2011c023005b000c014802d0362170c04a402d805a170c000832300820122016c02f0d06017c00485f70bc6002c7e0863f089a0c8c02e8014805318dc00482450196146403285790115008e017800900220234001802300be00cc23e844d0e921c847e2802d08ba00a409c8a49027d00b6883802c812b0cac000408d802200cc027c0090222000c065910700ca04cc7db804f0c15021e06a85c30c96353c06f405f810e038202dc0331f820322014c4751c3a016c0bc40238022030c063850f00461174088814502ee1c9438e40238022031c01780e306aa0584061864b0202122c8cd8145026a138c055802300be00a2008c02f0a5e118c01b851b201e1c3c022802502e2004403080f10006023c046809102ee051409a85c307a502460b28627027202fc06f408d82b205541a18186802302340ac815502b6028c3138010811b123409c80910289021e0a480910185021600183230039003e00791f9002502061778098800f0c24003407d85de06e203dca6d000d01de0b3800680eb0bbc92640718cb2001a037c657000d01b6185800680c30394003405786de001a01fc04b0336015a00bc015002e071401f40578c1a3edc054404186e6001a01fc057008200fa02ec04d003901268488006808b146c03d85328017121c003c02f0092002c05d8007134e002c024805d0092002c05d802f00420112024c119005e0374005811702160242005c00b005e0122005c00b00a301ac001400b80c200bc807800b233627fc028805f13f62674501406b86560052030d00f00a2000c19580150096017c03f810d003a027c08b405d821e01460178140805300a48f980508077047401d405981de044a00dc4c3003500461a480c0801f003c008405387c20f22014c40f005101462048028809f168c014404d809e00a2024c4150229011e1948014808b14bc0b484b9140a05945de404199720fb41f98cb6807f395472883ef1975005e2058029007e010400b8cc68083) (ReplayFast.packedGroup 4 0x1c3c02280830a661a0c24f832300a601840788017000e17c401c4017a19601dc038806f070600ec13b801680330034004802f001600442938463006e146c631870f0a661a0c24f8023000e0064012800900160034008802308c600bc29380370a361c3c63186830a66127c7d08006804b0024005800d0022008c231802f0a4e00dc28d870f18c61a0c299849f000e066c022805302fa3b6477083ed1db9001e0a582290102024c30e80071d19008e231851b0a66127c0048c630d061c3c01b8527048a0a7c1c9826d222e3f0401280790046142403a809300d23a34009806d0086060c3d6402381da008a012c51b0a4e16c47d680590047025c1354011801a00bc00f800d0656002c2e1800107263f0441f809302e90036001800d00d6003e00480a900fe00fa006c00300a2012c195801c8017000c006900f0012002c008800f01510046095800902860b7c025866c801b002c004802f001a000c00880a91aae016c00f4011801a002c007c03300f61784042400d80160024122802f08c6146c6318c790a66128c0128003001e03c403080a500220032007c463000614bc0058c79005e05c4022870f006e023c0078023004e056404380e2804f148c051802702aa061c31382d907cd009e0b28145026a170c09d402382ba04a40b28130801b)) (q (ReplayFast.packedGroup 2 0x28bc8c68a348003000c00080070652011c017800d020100060038003008e000c0048245005e001c194800d003e00ac0008005009a0c14021800b002600d428e809b107e1212002c0091f6e001402a400d80960074007400b8b860f0c00d40078006004400c8015001a00bc00580090a4e118c01b851b18c6) (ReplayFast.packedGroup 1 0x2f000e00042978463006e403c631870f008a008434184b902d2000c19480530212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28730 : (runProg 6 (evenMask 217) (s28730,get4 s28730 0) p28730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h58 h62 h64 h70 h72 h78 h90 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s28730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4276,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1175,Z5263,Z1175,Z1175⟩,⟨Z1877,(R Z5808 u124 124),Z1877,Z1877⟩,⟨(R u120 Z2886 120),Z7523,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4512,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1361,Z5385,Z1361,Z1361⟩,⟨Z2203,(R Z6700 u64 64),Z2203,Z2203⟩,⟨Z3263,(R Z7656 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z773 u80 80),(R Z4922 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1490,(R (R Z5500 u86 86) u124 124),Z1490,Z1490⟩,⟨(R u109 Z2324 109),(R (R Z6883 u58 58) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3615,(R (R Z7786 u64 64) u94 94),Z3615,Z3615⟩⟩,⟨⟨Z1017,(R Z5021 u102 102),Z1017,Z1017⟩,⟨Z1618,Z5687,Z1618,Z1618⟩,⟨(R u49 Z2576 49),Z7418,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4332 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,(R Z5286 u102 102),Z1198,Z1198⟩,⟨Z1949,(R Z5861 u124 124),Z1949,Z1949⟩,⟨(R (R Z2997 u90 90) u126 126),Z7568,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z512,Z4556,Z512,Z512⟩,⟨Z1395,(R Z5421 u86 86),Z1395,Z1395⟩,⟨(R u107 Z2227 107),Z6787,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3433,Z7678,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4944 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5537,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7138 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3680,(R Z7815 u58 58),Z3680,Z3680⟩⟩,⟨⟨Z1035,(R Z5044 u124 124),Z1035,Z1035⟩,⟨(R u16 Z1642 16),Z5719,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u120 Z2667 120),(R Z7435 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4376,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u120 Z1236 120),(R Z5316 u86 86),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2047,(R Z6348 u64 64),Z2047,Z2047⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7601 u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4600,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1421,(R Z5453 u86 86),Z1421,Z1421⟩,⟨(R u43 Z2244 43),Z6819,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩,⟨⟨Z962,Z4967,Z962,Z962⟩,⟨Z1582,Z5567,Z1582,Z1582⟩,⟨(R u113 Z2506 113),(R Z7193 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨(R Z1094 u69 69),Z5207,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1731,Z5754,Z1731,Z1731⟩,⟨Z2734,(R (R Z7459 u58 58) u94 94),Z2734,Z2734⟩,(R Z4109 u124 124)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4418,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1306,Z5357,Z1306,Z1306⟩,⟨(R u120 (R u72 Z2094 72) 120),Z6545,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R Z7629 u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4656,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1456,(R Z5474 u86 86),Z1456,Z1456⟩,⟨(R u45 Z2297 45),(R (R Z6854 u58 58) u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3569,(R Z7761 u58 58),Z3569,Z3569⟩⟩,⟨⟨Z994,Z5001,Z994,Z994⟩,⟨Z1602,Z5663,Z1602,Z1602⟩,⟨(R u49 Z2523 49),(R Z7270 u58 58),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3816⟩,⟨⟨Z1151,Z5230,Z1151,Z1151⟩,⟨Z1837,Z5778,Z1837,Z1837⟩,⟨(R u120 Z2867 120),(R (R Z7488 u58 58) u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4288,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1185,(R Z5269 u102 102),Z1185,Z1185⟩,⟨Z1885,(R Z5822 u102 102),Z1885,Z1885⟩,⟨(R u120 Z2890 120),(R Z7532 u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4522 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z5392 u102 102),Z1381,Z1381⟩,⟨(R u43 Z2211 43),Z6735,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u120 Z3310 120),Z7663,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 Z783 16),Z4927,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1509,Z5522,Z1509,Z1509⟩,⟨(R u109 Z2328 109),(R Z7073 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3620,(R Z7791 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z1022,(R Z5026 u124 124),Z1022,Z1022⟩,⟨Z1622,Z5697,Z1622,Z1622⟩,⟨(R u113 Z2604 113),Z7423,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4340 u86 86) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,Z5292,Z1203,Z1203⟩,⟨(R Z1967 u6 6),Z6296,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u43 Z3009 43),Z7573,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4566,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,(R Z5425 u86 86),Z1409,Z1409⟩,⟨(R u107 Z2232 107),Z6794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3460,(R (R Z7687 u58 58) u64 64),Z3460,Z3460⟩⟩,⟨⟨Z906,Z4951,Z906,Z906⟩,⟨(R u62 Z1534 62),Z5544,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7144 u64 64) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3691,Z7823,Z3691,Z3691⟩⟩,⟨⟨Z1040,(R Z5055 u124 124),Z1040,Z1040⟩,⟨Z1660,(R Z5725 u102 102),Z1660,Z1660⟩,⟨(R u49 Z2687 49),(R Z7443 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4076⟩⟩,⟨⟨⟨Z177,Z4384,Z177,Z177⟩,⟨(R u120 (R u72 Z1246 72) 120),(R Z5320 u86 86),(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2051,Z6404,Z2051,Z2051⟩,⟨Z3105,Z7608,Z3105,Z3105⟩⟩,⟨⟨Z605,(R Z4612 u124 124),Z605,Z605⟩,⟨(R u26 Z1425 26),(R Z5458 u86 86),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2248 43),Z6824,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3519,(R Z7734 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z979,(R Z4971 u102 102),Z979,Z979⟩,⟨Z1586,Z5576,Z1586,Z1586⟩,⟨(R u113 Z2510 113),(R Z7218 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3758⟩,⟨⟨Z1100,(R Z5212 u86 86),Z1100,Z1100⟩,⟨(R (R Z1779 u66 66) u102 102),Z5760,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2787,Z7468,Z2787,Z2787⟩,Z4118⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4474,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u26 Z1312 26),Z5363,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3211,Z7635,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z660 109),Z4676,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5480 u86 86),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2306 45),Z6858,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3575,(R (R Z7774 u58 58) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z998,Z5005,Z998,Z998⟩,⟨Z1606,(R Z5669 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z7399,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩,⟨⟨Z1155,Z5249,Z1155,Z1155⟩,⟨Z1843,(R Z5789 u102 102),Z1843,Z1843⟩,⟨(R u120 Z2872 120),Z7493,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1189,(R Z5274 u124 124),Z1189,Z1189⟩,⟨Z1889,(R (R Z5829 u102 102) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2924 113),(R (R Z7537 u58 58) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4530,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1387,Z5403,Z1387,Z1387⟩,⟨(R u43 Z2216 43),Z6742,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3339,Z7668,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4931,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1515 u94 94),Z5526,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7093 u58 58),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3641,(R (R Z7795 u64 64) u94 94),Z3641,Z3641⟩⟩,⟨⟨Z1026,(R Z5031 u102 102),Z1026,Z1026⟩,⟨Z1626,Z5708,Z1626,Z1626⟩,⟨(R u113 Z2616 113),Z7427,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4348 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5298,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2018,Z6304,Z2018,Z2018⟩,⟨(R u107 Z3037 107),Z7580,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4578 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,(R Z5443 u86 86),Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z6801,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3471,Z7694,Z3471,Z3471⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z4956 u86 86),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1574,Z5550,Z1574,Z1574⟩,⟨(R Z2456 u64 64),Z7158,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3710,Z7837,Z3710,Z3710⟩⟩,⟨⟨Z1064,Z5197,Z1064,Z1064⟩,⟨(R (R Z1674 u80 80) u94 94),Z5732,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2712 113),Z7450,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4084⟩⟩,⟨⟨⟨Z187,Z4394,Z187,Z187⟩,⟨Z1292,(R Z5326 u86 86),Z1292,Z1292⟩,⟨(R (R Z2074 u8 8) u56 56),Z6456,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u109 Z3143 109),Z7613,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4628 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1429 26),(R Z5464 u86 86),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2252 43),Z6842,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3545,(R (R Z7739 u58 58) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z985,Z4991,Z985,Z985⟩,⟨Z1590,Z5653,Z1590,Z1590⟩,⟨(R u113 Z2514 113),(R Z7239 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩,⟨⟨Z1108,(R Z5216 u86 86),Z1108,Z1108⟩,⟨Z1784,(R (R Z5765 u102 102) u124 124),Z1784,Z1784⟩,⟨(R u120 Z2816 120),Z7475,(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z4200⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4484 u102 102),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u26 Z1319 26),(R Z5370 u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2176 u58 58),(R (R Z6597 u64 64) u94 94),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z3236 u64 64),Z7647,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4692,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1467,(R (R Z5487 u86 86) u102 102),Z1467,Z1467⟩,⟨(R u45 Z2312 45),(R Z6867 u58 58),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3593,(R Z7778 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z1002,Z5011,Z1002,Z1002⟩,⟨Z1610,Z5674,Z1610,Z1610⟩,⟨(R u113 Z2551 113),Z7406,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3860⟩,⟨⟨Z1159,Z5253,Z1159,Z1159⟩,⟨Z1853,(R Z5795 u102 102),Z1853,Z1853⟩,⟨(R u120 Z2877 120),(R Z7503 u94 94),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4324 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,Z5279,Z1193,Z1193⟩,⟨(R u109 Z1930 109),(R Z5844 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7563 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z489,(R Z4544 u124 124),Z489,Z489⟩,⟨Z1391,Z5411,Z1391,Z1391⟩,⟨(R u43 Z2223 43),Z6780,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3359,Z7673,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4937 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),Z5532,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2356 109),Z7103,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3672,Z7803,Z3672,Z3672⟩⟩,⟨⟨Z1030,Z5037,Z1030,Z1030⟩,⟨(R u16 Z1631 16),(R Z5714 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2650 u56 56),Z7431,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z4054⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4360 u86 86) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1232,Z5306,Z1232,Z1232⟩,⟨Z2038,Z6332,Z2038,Z2038⟩,⟨(R u107 Z3045 107),(R Z7597 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4592 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1417 26),(R Z5447 u86 86),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2240 107),Z6812,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3489,(R Z7701 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z957,(R Z4960 u86 86),Z957,Z957⟩,⟨Z1578,(R Z5556 u124 124),Z1578,Z1578⟩,⟨(R Z2486 u80 80),Z7189,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3716,(R (R Z7852 u58 58) u64 64),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z5201,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5744 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2719 113),(R Z7455 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4092 u102 102)⟩⟩,⟨⟨⟨Z300,Z4402,Z300,Z300⟩,⟨(R Z1301 u90 90),Z5335,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u120 Z2083 120),Z6478,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u109 Z3151 109),(R Z7622 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4646 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1433,(R Z5468 u86 86),Z1433,Z1433⟩,⟨(R u107 Z2273 107),(R Z6850 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3550,(R Z7752 u58 58),Z3550,Z3550⟩⟩,⟨⟨Z990,Z4995,Z990,Z990⟩,⟨Z1595,Z5657,Z1595,Z1595⟩,⟨(R u113 Z2518 113),(R Z7255 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3793⟩,⟨⟨(R Z1121 u6 6),Z5223,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u107 Z1819 107),(R Z5771 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2822 120),(R Z7482 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z4212⟩⟩,⟨⟨⟨(R u72 Z385 72),Z4494,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R u26 Z1330 26) u58 58),Z5377,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2196,(R Z6622 u58 58),Z2196,Z2196⟩,⟨Z3258,(R Z7652 u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z732 16),Z4708,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1473,(R Z5493 u86 86),Z1473,Z1473⟩,⟨(R u109 Z2316 109),(R Z6872 u58 58),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3608,(R Z7782 u94 94),Z3608,Z3608⟩⟩,⟨⟨Z1006,Z5015,Z1006,Z1006⟩,⟨Z1614,(R Z5681 u102 102),Z1614,Z1614⟩,⟨(R u113 Z2555 113),Z7413,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3866⟩,⟨⟨Z1164,Z5259,Z1164,Z1164⟩,⟨Z1862,Z5801,Z1862,Z1862⟩,⟨(R u120 Z2881 120),(R Z7513 u94 94),(R u120 Z2881 120),(R u120 Z2881 120)⟩,(R Z4256 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4280,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1176,(R Z5265 u124 124),Z1176,Z1176⟩,⟨Z1879,Z5810,Z1879,Z1879⟩,⟨(R u120 Z2887 120),Z7525,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4514,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1365,(R Z5387 u124 124),Z1365,Z1365⟩,⟨Z2204,(R (R Z6710 u58 58) u64 64),Z2204,Z2204⟩,⟨(R u120 Z3298 120),(R Z7657 u94 94),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4923,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1503,(R Z5502 u86 86),Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z7069,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3616,(R Z7787 u94 94),Z3616,Z3616⟩⟩,⟨⟨Z1018,Z5022,Z1018,Z1018⟩,⟨Z1619,Z5688,Z1619,Z1619⟩,⟨(R u49 Z2579 49),Z7420,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4334 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R Z5287 u102 102),Z1199,Z1199⟩,⟨Z1955,(R Z5867 u124 124),Z1955,Z1955⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7569 u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4558 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1397,(R Z5422 u86 86),Z1397,Z1397⟩,⟨(R u107 Z2228 107),Z6788,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3434,(R Z7683 u58 58),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4946,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 Z1528 62),(R Z5539 u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7139 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3682,(R (R Z7817 u58 58) u64 64),Z3682,Z3682⟩⟩,⟨⟨Z1036,Z5046,Z1036,Z1036⟩,⟨(R Z1647 u64 64),Z5720,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u120 Z2673 120),Z7440,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4066⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4378,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u120 (R u72 Z1237 72) 120),(R Z5317 u86 86),(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2048,Z6356,Z2048,Z2048⟩,⟨(R Z3076 u58 58),(R Z7602 u94 94),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u16 Z577 16),Z4602,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1422,(R Z5455 u86 86),Z1422,Z1422⟩,⟨(R u43 Z2245 43),(R Z6820 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3501,(R Z7710 u58 58),Z3501,Z3501⟩⟩,⟨⟨Z967,Z4968,Z967,Z967⟩,⟨Z1583,(R Z5569 u124 124),Z1583,Z1583⟩,⟨(R u113 Z2507 113),(R Z7200 u58 58),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩,⟨⟨Z1096,(R Z5208 u86 86),Z1096,Z1096⟩,⟨Z1742,Z5755,Z1742,Z1742⟩,⟨(R u62 Z2754 62),(R (R Z7460 u64 64) u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R Z325 u8 8),Z4420,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1308 26),Z5358,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u120 (R u72 Z2095 72) 120),Z6552,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7630 u58 58),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4664 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1460 u90 90),(R Z5475 u86 86),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2299 45),(R (R Z6855 u64 64) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3570,(R (R Z7768 u58 58) u64 64),Z3570,Z3570⟩⟩,⟨⟨Z995,Z5002,Z995,Z995⟩,⟨Z1603,(R Z5664 u102 102),Z1603,Z1603⟩,⟨(R u49 Z2525 49),(R Z7288 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩,⟨⟨Z1152,Z5234,Z1152,Z1152⟩,⟨Z1838,(R Z5780 u124 124),Z1838,Z1838⟩,⟨(R u120 Z2868 120),Z7489,(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4224 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,Z5270,Z1186,Z1186⟩,⟨Z1886,(R Z5823 u102 102),Z1886,Z1886⟩,⟨(R u120 Z2891 120),(R Z7533 u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4524 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5394 u102 102) u124 124),Z1382,Z1382⟩,⟨(R u43 Z2212 43),Z6736,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7665 u58 58),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),Z4928,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1510,Z5523,Z1510,Z1510⟩,⟨Z2329,Z7077,Z2329,Z2329⟩,⟨Z3633,(R (R Z7792 u58 58) u94 94),Z3633,Z3633⟩⟩,⟨⟨Z1023,Z5028,Z1023,Z1023⟩,⟨Z1623,(R Z5699 u124 124),Z1623,Z1623⟩,⟨(R u113 Z2605 113),Z7424,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4342 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,Z5293,Z1206,Z1206⟩,⟨Z2006,Z6298,Z2006,Z2006⟩,⟨(R u43 Z3015 43),(R Z7576 u58 58),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4568,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1410,(R Z5426 u86 86),Z1410,Z1410⟩,⟨(R u107 Z2233 107),Z6796,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3462,(R Z7688 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z4952 u86 86),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5545,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7150 u58 58),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3696,(R Z7829 u64 64),Z3696,Z3696⟩⟩,⟨⟨Z1041,(R Z5193 u86 86),Z1041,Z1041⟩,⟨Z1669,(R Z5726 u102 102),Z1669,Z1669⟩,⟨(R u49 Z2688 49),(R Z7444 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4078⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4386,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5321 u86 86),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨Z2054,(R Z6416 u94 94),Z2054,Z2054⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7610 u58 58),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z606,Z4620,Z606,Z606⟩,⟨(R u26 Z1426 26),(R Z5459 u86 86),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2249 43),Z6825,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3521,(R Z7735 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z982,Z4974,Z982,Z982⟩,⟨Z1587,(R Z5578 u124 124),Z1587,Z1587⟩,⟨(R u113 Z2511 113),(R Z7229 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩,⟨⟨Z1102,(R Z5213 u86 86),Z1102,Z1102⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5761 u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2807,Z7469,Z2807,Z2807⟩,Z4120⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4476,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u26 Z1313 26),Z5364,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6585 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3232 u64 64),Z7639,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4682 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1464 u124 124),(R (R Z5481 u86 86) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2309 45),Z6863,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3579,(R (R Z7775 u64 64) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z999,Z5006,Z999,Z999⟩,⟨Z1607,Z5671,Z1607,Z1607⟩,⟨(R u49 Z2532 49),Z7401,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3854⟩,⟨⟨Z1156,(R Z5250 u102 102),Z1156,Z1156⟩,⟨Z1847,(R Z5790 u102 102),Z1847,Z1847⟩,⟨(R u120 Z2873 120),(R Z7499 u58 58),(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4314 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1190,Z5276,Z1190,Z1190⟩,⟨Z1890,(R Z5831 u102 102),Z1890,Z1890⟩,⟨(R u113 Z2928 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4532,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1388,(R Z5405 u124 124),Z1388,Z1388⟩,⟨(R u43 Z2217 43),Z6745,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3351,Z7669,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4932,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1516 u94 94),Z5527,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2334 45),Z7095,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3653,(R (R (R Z7796 u58 58) u64 64) u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1027,(R (R Z5033 u102 102) u124 124),Z1027,Z1027⟩,⟨Z1627,(R Z5709 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2617 113),Z7428,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3884⟩⟩,⟨⟨⟨Z139,(R Z4350 u86 86),Z139,Z139⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5300 u124 124),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2020,Z6312,Z2020,Z2020⟩,⟨(R u107 Z3041 107),Z7584,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4580 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1414 26),(R Z5444 u86 86),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2237 107),Z6806,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3472,(R Z7695 u58 58),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z4957 u86 86),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1575,Z5552,Z1575,Z1575⟩,⟨(R Z2483 u80 80),(R Z7161 u58 58),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3712,(R (R Z7842 u58 58) u64 64),Z3712,Z3712⟩⟩,⟨⟨Z1065,Z5198,Z1065,Z1065⟩,⟨(R (R Z1675 u80 80) u94 94),Z5738,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2713 113),(R Z7451 u58 58),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4086⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4396,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1293,Z5329,Z1293,Z1293⟩,⟨Z2080,(R Z6458 u94 94),Z2080,Z2080⟩,⟨(R u109 Z3145 109),(R Z7617 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4630 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1430,(R (R Z5465 u86 86) u102 102),Z1430,Z1430⟩,⟨(R u107 Z2269 107),Z6843,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3546,(R (R Z7740 u64 64) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z986,Z4992,Z986,Z986⟩,⟨Z1591,Z5654,Z1591,Z1591⟩,⟨(R u113 Z2515 113),(R Z7246 u58 58),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩,⟨⟨Z1110,(R Z5217 u86 86),Z1110,Z1110⟩,⟨(R u43 Z1789 43),(R Z5767 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2819 120),Z7476,(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z4206⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z4488,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u26 Z1321 26),Z5372,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2177,(R (R Z6598 u64 64) u94 94),Z2177,Z2177⟩,⟨Z3237,Z7648,Z3237,Z3237⟩⟩,⟨⟨Z724,(R Z4698 u124 124),Z724,Z724⟩,⟨Z1468,(R Z5488 u86 86),Z1468,Z1468⟩,⟨(R u109 Z2313 109),Z6869,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3595,(R Z7779 u94 94),Z3595,Z3595⟩⟩,⟨⟨Z1003,Z5012,Z1003,Z1003⟩,⟨Z1611,Z5675,Z1611,Z1611⟩,⟨(R u113 Z2552 113),Z7407,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3861⟩,⟨⟨Z1160,(R Z5255 u124 124),Z1160,Z1160⟩,⟨Z1856,Z5796,Z1856,Z1856⟩,⟨(R u120 Z2878 120),Z7506,(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4326 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1195,Z5280,Z1195,Z1195⟩,⟨(R (R Z1939 u69 69) u102 102),Z5846,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7564 u58 58),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z492 78),Z4550,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1392,(R Z5416 u124 124),Z1392,Z1392⟩,⟨(R u43 Z2224 43),Z6781,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4938,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,(R Z5534 u102 102),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7108,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3674,(R Z7806 u58 58),Z3674,Z3674⟩⟩,⟨⟨Z1031,(R Z5039 u124 124),Z1031,Z1031⟩,⟨(R u16 Z1633 16),Z5716,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2651 u56 56),(R Z7432 u58 58),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4056⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4366 u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1233 72),(R Z5311 u124 124),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2043,Z6334,Z2043,Z2043⟩,⟨(R Z3047 u124 124),(R Z7598 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z565,Z4594,Z565,Z565⟩,⟨Z1418,(R Z5448 u86 86),Z1418,Z1418⟩,⟨(R u107 Z2241 107),Z6813,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3491,(R Z7702 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z958,(R Z4961 u86 86),Z958,Z958⟩,⟨Z1579,(R Z5560 u102 102),Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z7190,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3719⟩,⟨⟨(R Z1090 u86 86),Z5202,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5746,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7456 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4094⟩⟩,⟨⟨⟨Z320,Z4404,Z320,Z320⟩,⟨(R Z1302 u90 90),Z5339,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u72 Z2084 72),Z6480,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z3153 u126 126),Z7623,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4648 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1444,(R (R Z5470 u86 86) u124 124),Z1444,Z1444⟩,⟨(R u107 Z2275 107),(R Z6851 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3563,(R Z7753 u64 64),Z3563,Z3563⟩⟩,⟨⟨Z991,Z4996,Z991,Z991⟩,⟨Z1599,Z5658,Z1599,Z1599⟩,⟨(R u113 Z2519 113),(R Z7257 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3794⟩,⟨⟨Z1148,Z5224,Z1148,Z1148⟩,⟨(R u107 Z1827 107),Z5773,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2823 120),Z7483,(R u120 Z2823 120),(R u120 Z2823 120)⟩,Z4214⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4496,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R u26 Z1331 26) u58 58),(R Z5379 u124 124),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2197,(R Z6625 u64 64),Z2197,Z2197⟩,⟨Z3260,(R Z7653 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z750,(R Z4726 u124 124),Z750,Z750⟩,⟨Z1477,(R Z5494 u86 86),Z1477,Z1477⟩,⟨(R u109 Z2317 109),(R Z6873 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3609,(R Z7783 u94 94),Z3609,Z3609⟩⟩,⟨⟨Z1007,Z5016,Z1007,Z1007⟩,⟨Z1615,(R Z5682 u102 102),Z1615,Z1615⟩,⟨(R u113 Z2556 113),(R Z7414 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3868⟩,⟨⟨Z1166,(R Z5260 u102 102),Z1166,Z1166⟩,⟨Z1864,Z5802,Z1864,Z1864⟩,⟨(R u120 Z2882 120),Z7514,(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4284 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1178,Z5267,Z1178,Z1178⟩,⟨Z1883,(R Z5815 u124 124),Z1883,Z1883⟩,⟨(R u120 Z2888 120),Z7526,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4516,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5389,Z1371,Z1371⟩,⟨Z2206,(R (R Z6712 u58 58) u64 64),Z2206,Z2206⟩,⟨(R u120 Z3299 120),(R (R Z7658 u58 58) u94 94),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z775 u80 80),Z4925,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1506,(R (R Z5507 u86 86) u124 124),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z7070,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3617,(R (R Z7789 u58 58) u94 94),Z3617,Z3617⟩⟩,⟨⟨Z1019,Z5023,Z1019,Z1019⟩,⟨Z1620,Z5693,Z1620,Z1620⟩,⟨(R u49 Z2588 49),(R Z7421 u58 58),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4336 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R (R Z5289 u102 102) u124 124),Z1201,Z1201⟩,⟨Z1964,Z6006,Z1964,Z1964⟩,⟨Z2999,Z7570,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z522 43),(R Z4560 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1407,(R (R Z5423 u86 86) u102 102),Z1407,Z1407⟩,⟨(R u107 Z2229 107),Z6789,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3437,(R Z7684 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z883,Z4947,Z883,Z883⟩,⟨(R u26 Z1530 26),Z5541,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7141 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3683,Z7819,Z3683,Z3683⟩⟩,⟨⟨Z1037,(R Z5048 u124 124),Z1037,Z1037⟩,⟨Z1656,(R Z5722 u124 124),Z1656,Z1656⟩,⟨(R Z2678 u124 124),Z7441,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4068⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4380,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1244 72),(R Z5318 u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2049,Z6384,Z2049,Z2049⟩,⟨(R Z3077 u64 64),(R (R Z7603 u58 58) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4604,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1423,(R (R Z5456 u86 86) u102 102),Z1423,Z1423⟩,⟨(R u43 Z2246 43),Z6822,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3506,(R (R Z7732 u58 58) u64 64),Z3506,Z3506⟩⟩,⟨⟨Z968,Z4969,Z968,Z968⟩,⟨Z1584,Z5572,Z1584,Z1584⟩,⟨(R u113 Z2508 113),(R Z7201 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩,⟨⟨Z1097,(R Z5210 u86 86),Z1097,Z1097⟩,⟨Z1754,Z5756,Z1754,Z1754⟩,⟨(R Z2757 u56 56),Z7464,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4111 u124 124)⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4470,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u26 Z1309 26),(R Z5360 u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6561 u58 58),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u62 (R Z3183 u58 58) 62),(R (R Z7632 u58 58) u64 64),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4672,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5476 u86 86),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2300 45),Z6856,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3572,(R Z7769 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z996,Z5003,Z996,Z996⟩,⟨Z1604,Z5666,Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R (R Z7292 u58 58) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3824⟩,⟨⟨Z1153,Z5247,Z1153,Z1153⟩,⟨Z1840,Z5782,Z1840,Z1840⟩,⟨(R u120 Z2870 120),Z7490,(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4302 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,Z5271,Z1187,Z1187⟩,⟨Z1887,(R (R Z5825 u102 102) u124 124),Z1887,Z1887⟩,⟨(R u120 Z2892 120),(R Z7534 u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z455,Z4526,Z455,Z455⟩,⟨Z1383,(R Z5396 u102 102),Z1383,Z1383⟩,⟨(R u43 Z2213 43),Z6738,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3318,(R Z7666 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z787 16),(R Z4929 u102 102),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1513 u94 94),(R Z5524 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2330 45),Z7078,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3635,(R (R Z7793 u64 64) u94 94),Z3635,Z3635⟩⟩,⟨⟨Z1024,(R Z5029 u102 102),Z1024,Z1024⟩,⟨Z1624,Z5701,Z1624,Z1624⟩,⟨(R u113 Z2612 113),(R Z7425 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4344 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1212,(R Z5295 u124 124),Z1212,Z1212⟩,⟨Z2008,Z6300,Z2008,Z2008⟩,⟨(R u43 Z3018 43),(R Z7577 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4570,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1411,(R (R Z5428 u86 86) u124 124),Z1411,Z1411⟩,⟨(R u107 Z2234 107),(R Z6797 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3465,Z7689,Z3465,Z3465⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4954 u86 86),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1572,Z5546,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7152,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3707,(R (R Z7832 u58 58) u64 64),Z3707,Z3707⟩⟩,⟨⟨Z1044,Z5194,Z1044,Z1044⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5727 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2694 49),Z7448,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4080⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4388,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1254,(R Z5322 u86 86),Z1254,Z1254⟩,⟨Z2060,Z6434,Z2060,Z2060⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7611 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z607,(R Z4624 u102 102),Z607,Z607⟩,⟨(R u26 Z1427 26),(R (R Z5461 u86 86) u124 124),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2250 43),(R Z6828 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3524,(R Z7737 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z983,(R Z4976 u124 124),Z983,Z983⟩,⟨Z1588,Z5580,Z1588,Z1588⟩,⟨(R u113 Z2512 113),(R Z7236 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩,⟨⟨Z1104,(R (R Z5214 u86 86) u102 102),Z1104,Z1104⟩,⟨(R Z1781 u66 66),(R Z5762 u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R Z2810 u56 56),(R Z7473 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4478,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u26 Z1315 26),(R Z5365 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7643 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4684 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5483 u86 86) u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2310 45),Z6864,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3589,(R Z7776 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z1000,Z5007,Z1000,Z1000⟩,⟨Z1608,(R Z5672 u102 102),Z1608,Z1608⟩,⟨(R u113 Z2549 113),(R Z7402 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3858⟩,⟨⟨Z1157,Z5251,Z1157,Z1157⟩,⟨Z1849,(R Z5791 u102 102),Z1849,Z1849⟩,⟨(R u120 Z2874 120),Z7501,(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4316 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,(R Z5277 u102 102),Z1191,Z1191⟩,⟨(R u45 Z1892 45),(R (R Z5836 u102 102) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2934 113),(R Z7545 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z479 26),Z4534,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1389,Z5407,Z1389,Z1389⟩,⟨(R u43 Z2218 43),Z6758,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3353,(R Z7671 u58 58),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4934 u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1517 u94 94),(R Z5529 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7097,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3654,Z7797,Z3654,Z3654⟩⟩,⟨⟨Z1028,(R Z5035 u102 102),Z1028,Z1028⟩,⟨(R u16 Z1628 16),Z5711,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2628,Z7429,Z2628,Z2628⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4352 u86 86),Z141,Z141⟩,⟨(R (R Z1226 u8 8) u56 56),Z5302,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2021,(R Z6314 u94 94),Z2021,Z2021⟩,⟨(R u107 Z3042 107),(R Z7588 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4586,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1415 26),(R Z5445 u86 86),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2238 107),(R Z6809 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3473,(R Z7697 u94 94),Z3473,Z3473⟩⟩,⟨⟨Z936,(R (R Z4958 u86 86) u102 102),Z936,Z936⟩,⟨Z1576,Z5553,Z1576,Z1576⟩,⟨(R Z2484 u80 80),Z7164,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3713,(R Z7845 u64 64),Z3713,Z3713⟩⟩,⟨⟨Z1068,Z5199,Z1068,Z1068⟩,⟨(R Z1676 u80 80),(R Z5740 u124 124),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2714 113),(R Z7453 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4398,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1296,Z5330,Z1296,Z1296⟩,⟨(R u120 Z2081 120),(R Z6460 u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u109 Z3147 109),Z7618,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4632 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1431,(R Z5466 u86 86),Z1431,Z1431⟩,⟨(R u107 Z2270 107),(R Z6847 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3547,Z7744,Z3547,Z3547⟩⟩,⟨⟨Z988,Z4993,Z988,Z988⟩,⟨Z1592,(R Z5655 u102 102),Z1592,Z1592⟩,⟨(R u113 Z2516 113),(R Z7247 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764⟩,⟨⟨Z1113,(R (R Z5219 u86 86) u124 124),Z1113,Z1113⟩,⟨(R u107 Z1815 107),Z5768,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2820 120),Z7479,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4208⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z4490,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R u26 Z1324 26),Z5373,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2178 u58 58),(R (R Z6599 u64 64) u94 94),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3246,(R Z7650 u58 58),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z727 16),(R Z4700 u124 124),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1471,(R Z5489 u86 86),Z1471,Z1471⟩,⟨(R u109 Z2314 109),Z6870,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3596,(R (R Z7780 u58 58) u94 94),Z3596,Z3596⟩⟩,⟨⟨Z1004,(R Z5013 u102 102),Z1004,Z1004⟩,⟨Z1612,(R Z5677 u124 124),Z1612,Z1612⟩,⟨(R u113 Z2553 113),(R Z7410 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3863⟩,⟨⟨Z1161,Z5257,Z1161,Z1161⟩,⟨Z1858,Z5797,Z1858,Z1858⟩,⟨(R u120 Z2879 120),Z7507,(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4328 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,(R Z5282 u124 124),Z1196,Z1196⟩,⟨Z1944,(R Z5854 u124 124),Z1944,Z1944⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7566 u58 58) u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4552,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1393,(R Z5419 u86 86),Z1393,Z1393⟩,⟨(R u43 Z2225 43),(R Z6784 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3388,(R Z7676 u58 58),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4940,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 Z1523 62),Z5535,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7109 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3675,(R Z7813 u58 58),Z3675,Z3675⟩⟩,⟨⟨Z1032,Z5041,Z1032,Z1032⟩,⟨(R u16 Z1637 16),(R Z5717 u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u120 Z2661 120),(R Z7433 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4060⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4368 u86 86),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u120 Z1234 120),(R Z5313 u86 86),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2044,Z6336,Z2044,Z2044⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7599 u94 94),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4596,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1419,(R Z5449 u86 86),Z1419,Z1419⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,⟨Z3495,(R (R Z7703 u58 58) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z959,(R (R Z4963 u86 86) u124 124),Z959,Z959⟩,⟨Z1580,(R Z5561 u102 102),Z1580,Z1580⟩,⟨(R u49 Z2495 49),Z7191,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3721⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z5203,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5751 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2725 113),(R Z7457 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4096⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4410 u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1304 u90 90),Z5353,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u120 (R u72 Z2085 72) 120),(R Z6492 u64 64),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),Z7627,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨Z618,Z4650,Z618,Z618⟩,⟨Z1445,(R Z5472 u86 86),Z1445,Z1445⟩,⟨(R u107 Z2277 107),(R Z6852 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3564,(R Z7757 u58 58),Z3564,Z3564⟩⟩,⟨⟨Z992,Z4997,Z992,Z992⟩,⟨Z1600,(R Z5660 u124 124),Z1600,Z1600⟩,⟨(R u113 Z2521 113),(R (R Z7263 u58 58) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3799⟩,⟨⟨Z1149,Z5225,Z1149,Z1149⟩,⟨(R u107 Z1828 107),Z5774,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2833,(R Z7484 u58 58),Z2833,Z2833⟩,Z4216⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z4504 u124 124),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R u26 Z1333 26) u58 58),(R Z5382 u102 102),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨Z2201,(R Z6626 u64 64),Z2201,Z2201⟩,⟨Z3261,(R Z7654 u94 94),Z3261,Z3261⟩⟩,⟨⟨Z764,(R Z4728 u124 124),Z764,Z764⟩,⟨Z1480,(R (R Z5496 u86 86) u124 124),Z1480,Z1480⟩,⟨(R u109 Z2320 109),Z6874,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3611,(R Z7784 u94 94),Z3611,Z3611⟩⟩,⟨⟨Z1008,(R Z5018 u124 124),Z1008,Z1008⟩,⟨Z1616,(R (R Z5684 u102 102) u124 124),Z1616,Z1616⟩,⟨(R u113 Z2557 113),Z7415,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873⟩,⟨⟨Z1167,Z5261,Z1167,Z1167⟩,⟨Z1866,(R Z5804 u124 124),Z1866,Z1866⟩,⟨(R u120 Z2883 120),(R Z7521 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4286,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z5268,Z1181,Z1181⟩,⟨Z1884,(R Z5817 u102 102),Z1884,Z1884⟩,⟨(R u120 Z2889 120),(R Z7531 u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4520,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1372,(R Z5390 u102 102),Z1372,Z1372⟩,⟨(R u43 Z2210 43),Z6733,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3300,(R (R Z7659 u64 64) u94 94),Z3300,Z3300⟩⟩,⟨⟨Z776,Z4926,Z776,Z776⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z7072,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3619,(R (R Z7790 u64 64) u94 94),Z3619,Z3619⟩⟩,⟨⟨Z1021,Z5024,Z1021,Z1021⟩,⟨Z1621,(R Z5695 u124 124),Z1621,Z1621⟩,⟨(R u113 Z2602 113),(R Z7422 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4338 u86 86) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1202,(R Z5291 u102 102),Z1202,Z1202⟩,⟨(R Z1965 u6 6),Z6008,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u43 Z3005 43),Z7572,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4564,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,(R Z5424 u86 86),Z1408,Z1408⟩,⟨(R u107 Z2230 107),(R Z6792 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3439,(R Z7685 u58 58),Z3439,Z3439⟩⟩,⟨⟨(R u26 Z894 26),(R Z4949 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5543 u102 102),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7143 u58 58) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3684,(R Z7821 u58 58),Z3684,Z3684⟩⟩,⟨⟨Z1038,Z5050,Z1038,Z1038⟩,⟨Z1658,Z5724,Z1658,Z1658⟩,⟨(R u49 Z2682 49),(R Z7442 u58 58),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4074⟩⟩,⟨⟨⟨Z176,Z4382,Z176,Z176⟩,⟨(R u120 Z1245 120),(R (R Z5319 u86 86) u102 102),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2050,(R Z6397 u64 64),Z2050,Z2050⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7604 u64 64) u94 94),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨Z589,(R Z4610 u124 124),Z589,Z589⟩,⟨(R u26 Z1424 26),(R Z5457 u86 86),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2247 43),Z6823,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3517,(R Z7733 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z970,Z4970,Z970,Z970⟩,⟨Z1585,(R Z5574 u124 124),Z1585,Z1585⟩,⟨(R u113 Z2509 113),Z7215,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3756⟩,⟨⟨Z1099,(R Z5211 u86 86),Z1099,Z1099⟩,⟨Z1771,(R Z5758 u124 124),Z1771,Z1771⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z7467 u64 64),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4472,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u26 Z1310 26),Z5362,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6565 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z7634 u94 94),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4674,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5478 u86 86) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2301 45),Z6857,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3574,(R Z7772 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z997,(R Z5004 u102 102),Z997,Z997⟩,⟨Z1605,Z5667,Z1605,Z1605⟩,⟨(R u49 Z2528 49),Z7398,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3825⟩,⟨⟨Z1154,Z5248,Z1154,Z1154⟩,⟨Z1841,(R Z5787 u124 124),Z1841,Z1841⟩,⟨(R u120 Z2871 120),(R Z7492 u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4304 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1188,Z5272,Z1188,Z1188⟩,⟨Z1888,(R Z5827 u102 102),Z1888,Z1888⟩,⟨(R u113 Z2921 113),(R Z7535 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1385,(R Z5400 u124 124),Z1385,Z1385⟩,⟨(R u43 Z2214 43),(R Z6739 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3325,Z7667,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z796 16),Z4930,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1514 u94 94),Z5525,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2331 45),(R Z7086 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3639,(R (R Z7794 u58 58) u94 94),Z3639,Z3639⟩⟩,⟨⟨Z1025,(R Z5030 u102 102),Z1025,Z1025⟩,⟨Z1625,(R Z5706 u124 124),Z1625,Z1625⟩,⟨(R u113 Z2614 113),Z7426,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4346 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1223 u56 56),Z5297,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2017,Z6302,Z2017,Z2017⟩,⟨(R u43 Z3019 43),(R Z7579 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4572,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R Z5430 u86 86),Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z6800,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3467,Z7691,Z3467,Z3467⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4955 u86 86),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1573,(R Z5548 u124 124),Z1573,Z1573⟩,⟨Z2435,Z7155,Z2435,Z2435⟩,⟨Z3708,Z7833,Z3708,Z3708⟩⟩,⟨⟨Z1063,Z5196,Z1063,Z1063⟩,⟨(R Z1673 u94 94),(R Z5731 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2708 113),Z7449,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4082⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4392 u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1255 26),(R (R Z5324 u86 86) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z6442 u58 58),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u45 Z3121 45),Z7612,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z611,(R Z4626 u102 102),Z611,Z611⟩,⟨(R u26 Z1428 26),(R Z5463 u86 86),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2251 43),Z6833,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3531,(R Z7738 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z984,Z4978,Z984,Z984⟩,⟨Z1589,(R Z5585 u124 124),Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z7238,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩,⟨⟨Z1106,(R Z5215 u86 86),Z1106,Z1106⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5763 u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u120 Z2815 120),Z7474,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4480,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u26 Z1318 26),Z5368,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2155,(R Z6588 u94 94),Z2155,Z2155⟩,⟨(R Z3235 u64 64),Z7644,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4690,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1466,(R (R (R Z5485 u86 86) u102 102) u124 124),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z6865,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3591,(R Z7777 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z1001,(R Z5009 u124 124),Z1001,Z1001⟩,⟨Z1609,Z5673,Z1609,Z1609⟩,⟨(R u113 Z2550 113),Z7405,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3859⟩,⟨⟨Z1158,Z5252,Z1158,Z1158⟩,⟨Z1850,(R (R Z5793 u102 102) u124 124),Z1850,Z1850⟩,⟨(R u120 Z2875 120),Z7502,(R u120 Z2875 120),(R u120 Z2875 120)⟩,(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4322 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1192,Z5278,Z1192,Z1192⟩,⟨(R u45 Z1899 45),Z5838,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2937 113),Z7552,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4536,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1390,(R Z5409 u124 124),Z1390,Z1390⟩,⟨(R u43 Z2222 43),Z6779,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3357,(R Z7672 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4936,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1518,Z5531,Z1518,Z1518⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7098 u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3671,Z7798,Z3671,Z3671⟩⟩,⟨⟨Z1029,Z5036,Z1029,Z1029⟩,⟨Z1630,Z5712,Z1630,Z1630⟩,⟨Z2648,Z7430,Z2648,Z2648⟩,Z3886⟩⟩,⟨⟨⟨Z161,(R (R Z4358 u86 86) u124 124),Z161,Z161⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5304 u124 124),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2022,(R Z6316 u94 94),Z2022,Z2022⟩,⟨(R u107 Z3044 107),Z7593,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4588,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1416 26),(R (R Z5446 u86 86) u102 102),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2239 107),Z6811,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3488,(R Z7698 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z941,(R Z4959 u86 86),Z941,Z941⟩,⟨Z1577,Z5554,Z1577,Z1577⟩,⟨(R Z2485 u80 80),(R Z7169 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3715,(R (R Z7851 u58 58) u64 64),Z3715,Z3715⟩⟩,⟨⟨Z1083,(R Z5200 u102 102),Z1083,Z1083⟩,⟨(R (R Z1677 u80 80) u94 94),Z5742,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2718 113),(R Z7454 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4090 u102 102)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4400,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1299,Z5331,Z1299,Z1299⟩,⟨(R u72 Z2082 72),Z6476,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u109 Z3150 109),Z7619,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z615,(R (R Z4640 u102 102) u124 124),Z615,Z615⟩,⟨Z1432,(R Z5467 u86 86),Z1432,Z1432⟩,⟨(R u107 Z2272 107),(R Z6849 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3548,(R Z7746 u58 58),Z3548,Z3548⟩⟩,⟨⟨Z989,(R Z4994 u102 102),Z989,Z989⟩,⟨Z1593,Z5656,Z1593,Z1593⟩,⟨(R u113 Z2517 113),(R Z7248 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3773⟩,⟨⟨(R Z1119 u6 6),(R Z5221 u86 86),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u107 Z1818 107),Z5769,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2821 120),Z7480,(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z4210⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z4492,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R (R u26 Z1329 26) u58 58),(R Z5374 u102 102),(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R Z2179 u58 58),(R (R Z6600 u64 64) u94 94),(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨Z3255,(R Z7651 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z730 16),Z4706,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1472,(R (R Z5491 u86 86) u124 124),Z1472,Z1472⟩,⟨(R u109 Z2315 109),Z6871,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3606,(R (R Z7781 u64 64) u94 94),Z3606,Z3606⟩⟩,⟨⟨Z1005,Z5014,Z1005,Z1005⟩,⟨Z1613,Z5679,Z1613,Z1613⟩,⟨(R u113 Z2554 113),Z7411,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3864⟩,⟨⟨Z1163,Z5258,Z1163,Z1163⟩,⟨Z1859,(R Z5799 u124 124),Z1859,Z1859⟩,⟨(R u120 Z2880 120),(R Z7510 u58 58),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4330 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,Z5284,Z1197,Z1197⟩,⟨Z1946,Z5856,Z1946,Z1946⟩,⟨(R (R Z2996 u90 90) u124 124),Z7567,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4554,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1394,(R Z5420 u86 86),Z1394,Z1394⟩,⟨(R u107 Z2226 107),Z6786,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3432,(R Z7677 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4942,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u26 Z1524 26),Z5536,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7128 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3677,(R Z7814 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z1033,Z5042,Z1033,Z1033⟩,⟨(R u16 Z1639 16),Z5718,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u120 Z2666 120),Z7434,(R u120 Z2666 120),(R u120 Z2666 120)⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4374,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u72 Z1235 72),(R Z5315 u86 86),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2046,(R Z6346 u64 64),Z2046,Z2046⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7600 u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z567,Z4598,Z567,Z567⟩,⟨Z1420,(R (R Z5451 u86 86) u124 124),Z1420,Z1420⟩,⟨(R u43 Z2243 43),(R Z6817 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3496,(R (R Z7704 u64 64) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z960,(R Z4965 u86 86),Z960,Z960⟩,⟨Z1581,Z5566,Z1581,Z1581⟩,⟨(R u49 Z2505 49),Z7192,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3722⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5205 u124 124),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5753 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2726 113),(R Z7458 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4104⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4412 u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1305 u90 90),(R Z5355 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u72 Z2093 72),(R Z6533 u94 94),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z7628 u58 58),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4652,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1447,(R (R Z5473 u86 86) u102 102),Z1447,Z1447⟩,⟨(R Z2294 u124 124),(R Z6853 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3566,(R Z7758 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z993,(R Z4999 u124 124),Z993,Z993⟩,⟨Z1601,Z5662,Z1601,Z1601⟩,⟨Z2522,(R (R Z7264 u64 64) u94 94),Z2522,Z2522⟩,Z3800⟩,⟨⟨Z1150,Z5226,Z1150,Z1150⟩,⟨Z1833,(R Z5776 u124 124),Z1833,Z1833⟩,⟨Z2839,(R Z7485 u64 64),Z2839,Z2839⟩,Z4218⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z4510,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1360,Z5383,Z1360,Z1360⟩,⟨Z2202,(R Z6698 u64 64),Z2202,Z2202⟩,⟨Z3262,(R Z7655 u94 94),Z3262,Z3262⟩⟩,⟨⟨(R Z772 u80 80),Z4921,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1489,(R Z5498 u86 86),Z1489,Z1489⟩,⟨(R u109 Z2323 109),(R Z6880 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3613,(R (R Z7785 u58 58) u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1009,Z5020,Z1009,Z1009⟩,⟨Z1617,(R Z5686 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2558 113),Z7417,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874⟩,⟨⟨Z1168,Z5262,Z1168,Z1168⟩,⟨Z1873,Z5806,Z1873,Z1873⟩,⟨(R u120 Z2884 120),(R Z7522 u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩,Z4270⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28730 ok28730)
