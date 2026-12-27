import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s27043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 8191210140627843104910) (lf 7600896320263237877800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 7674584199774221926408) (lf 140200686117023) (lf 140200686117023)) (lf 778319)) (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402149) (lf 9371810780636921724982) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 8707745985290935238668) (lf 128107132035269) (lf 128107132035269)) (lf 6912794663)) (node (node (lf 7600770206283894702214) (lf 12886237248) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 1004417075240370184) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 6272640672762163413028) (lf 44535388905489) (lf 44535388905489)) (lf 1908945)) (node (node (lf 954862087049461892) (lf 102264782405656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 1004400584578973734) (lf 105015642841239) (lf 105015642841239)) (lf 1777815) (lf 3219847))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 1008911880453030032) (lf 116559507521576) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1581217) (lf 8560090965708674318344) (lf 1581217) (lf 1581217)) (lf 15101206689)) (node (node (lf 7379454313395251101828) (lf 10201096216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 109963645616186) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772278987) (lf 1071934784022118414) (lf 15772278987) (lf 15772278987)) (lf 15638257833)) (node (node (lf 10035244958226898321416) (lf 14228414548) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816485367955) (lf 1004417075508805644) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027432137) (lf 7674728330355460833316) (lf 14027432137) (lf 14027432137)) (lf 13724904574675183108148)) (node (node (lf 12282159251) (lf 6862945487022662680606) (lf 12282159251) (lf 12282159251)) (node (lf 105565331554456) (lf 1004417077522071594) (lf 105565331554456) (lf 105565331554456)) (lf 794713) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 123156845821996) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 7231790286609372577804) (lf 117111478853765) (lf 117111478853765)) (lf 1990851)) (node (node (lf 1140957195) (lf 11543085091) (lf 1140957195) (lf 1140957195)) (node (lf 7315234829) (lf 9371873836529263165504) (lf 7315234829) (lf 7315234829)) (node (lf 130305886822541) (lf 9002812830075578630164) (lf 130305886822541) (lf 130305886822541)) (lf 9224444023324234301610)) (node (node (lf 7674566190327676371080) (lf 92368640737296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3557072917) (lf 1071979316391034894) (lf 3557072917) (lf 3557072917)) (node (lf 1728659) (lf 1071950177184907306) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 10805780617) (lf 7084369466302363254814) (lf 10805780617) (lf 10805780617)) (node (lf 1126002723126591642) (lf 134155384815664) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1007699) (lf 3522847))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 1035920284480454790) (lf 7822347327737772490804) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512007) (lf 747674507178983436) (lf 13490512007) (lf 13490512007)) (lf 16443580645)) (node (node (lf 918828891447050372) (lf 1144013269854871604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288653839) (lf 139653010145376) (lf 3288653839) (lf 3288653839)) (node (lf 113813078204559) (lf 1062942981286101034) (lf 113813078204559) (lf 113813078204559)) (lf 8523735119)) (node (node (lf 3556974613) (lf 139647641436176) (lf 3556974613) (lf 3556974613)) (node (lf 11437260579116744491030) (lf 104464342736958) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 8707800055974254477374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087)) (node (node (lf 221197) (lf 116558836432926) (lf 221197) (lf 221197)) (node (lf 8523358271) (lf 639585917098639368) (lf 8523358271) (lf 8523358271)) (lf 2056395) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 7379562412976084877352) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551833759) (lf 7010510420318724866056) (lf 140200551833759) (lf 140200551833759)) (lf 1827023)) (node (node (lf 110512261111943) (lf 1597475) (lf 110512261111943) (lf 110512261111943)) (node (lf 15637749925) (lf 113261912113206) (lf 15637749925) (lf 15637749925)) (node (lf 7969930299079227113608) (lf 747685508603494414) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638257831)) (node (node (lf 927828394254614662) (lf 927851487487967304) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941055115281) (lf 1004380791624548364) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396644407632368042000) (lf 765702099828031524) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8255332403)) (node (node (lf 2080579607) (lf 7822284261949826400280) (lf 2080579607) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 1044957720237375526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2023647) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 139649252048936) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 7674728314962298044424) (lf 1614019) (lf 1614019)) (lf 942187)) (node (node (lf 5033271307) (lf 10603487262) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 123157785346106) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 87970862727188) (lf 42336231399437) (lf 42336231399437)) (lf 1049465172316979368)) (node (node (lf 10035389090457605734408) (lf 15033983072) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213631667) (lf 122606285078542) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432081) (lf 936839987327270950) (lf 14027432081) (lf 14027432081)) (lf 134706416615604)) (node (node (lf 6715326495144419672198) (lf 7822176178857304195102) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 1071979318270083114) (lf 1531963) (lf 1531963)) (lf 729113) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 747685508469276684) (lf 125908377182341) (lf 125908377182341)) (lf 1876069)) (node (node (lf 5167521805) (lf 819754099167117364) (lf 5167521805) (lf 5167521805)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 90170691289124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1639370194458083372)) (node (node (lf 936836693155217544) (lf 98965710602256) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12148170917) (lf 1004396185324437524) (lf 12148170917) (lf 12148170917)) (node (lf 102762089264516544363790356) (lf 1062953972912341040) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 206716105818200)) (node (node (lf 253979) (lf 9371765731446508404766) (lf 253979) (lf 253979)) (node (lf 483373) (lf 1062977070374420584) (lf 483373) (lf 483373)) (lf 104576584825608356753915930) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 8560054939110678544396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676933)) (node (node (lf 2080514063) (lf 12214255651) (lf 2080514063) (lf 2080514063)) (node (lf 7449485327) (lf 122606285029384) (lf 7449485327) (lf 7449485327)) (node (lf 8191291231262545068174) (lf 129753110380592) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040911055)) (node (node (lf 5704687637) (lf 86871619387416) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503480342) (lf 1004393987374891044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 680007) (lf 14093884494345342271550)) (node (node (lf 10551960965571011592206) (lf 139648580960286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705591) (lf 7674512142180183867400) (lf 69823216705591) (lf 69823216705591)) (lf 1810525) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 7600959370658021179432) (lf 123708011454623) (lf 123708011454623)) (node (lf 1144019871287689374) (lf 7010528434717234380808) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 12986944728738600517712)) (node (node (lf 92919001325701) (lf 10939924496) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 9371900852629469298742) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 1071944681774759950) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577781927)) (node (node (lf 44531361898509) (lf 927853686511222860) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 1004393985764278284) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 855774093315014692) (lf 114912858316945) (lf 114912858316945)) (lf 16846348531)) (node (node (lf 3691175955) (lf 112160387203096) (lf 3691175955) (lf 3691175955)) (node (lf 12953510057) (lf 116009885630506) (lf 12953510057) (lf 12953510057)) (lf 2023575) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 8781587002582412951560) (lf 46734412161093) (lf 46734412161093)) (lf 1990885)) (node (node (lf 11476770955) (lf 1144021518340046878) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 8265042170506912530496) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 6567779561946705330196) (lf 59928551661581) (lf 59928551661581)) (lf 16040960235)) (node (node (lf 88520417992841) (lf 83572547584016) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929043885775664726162) (lf 1004396184921784334) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206673) (lf 8560172046994641551398) (lf 15101206673) (lf 15101206673)) (lf 2023543)) (node (node (lf 1261056275853262868) (lf 7822194193255813709854) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 3959840811) (lf 122608297689136) (lf 3959840811) (lf 3959840811)) (lf 15101272265) (lf 3440925))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 7527136372163099492404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 882793497290637324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258149)) (node (node (lf 95117487743109) (lf 927840490224205876) (lf 95117487743109) (lf 95117487743109)) (node (lf 129753983303820) (lf 116561923440716) (lf 129753983303820) (lf 129753983303820)) (node (lf 61028197556295) (lf 1062939682751217700) (lf 61028197556295) (lf 61028197556295)) (lf 15906676909)) (node (node (lf 10134659219) (lf 7379562399781945344016) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 1098994317488193556) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 1044949469739221040) (lf 134704738771141) (lf 134704738771141)) (lf 8523833459)) (node (node (lf 2080595987) (lf 7600923336363444011038) (lf 2080595987) (lf 2080595987)) (node (lf 1423172670513905708) (lf 6272523563778688778248) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 2056413) (lf 3211559))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128487) (lf 139650057355316) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 882782497342357516) (lf 57729259986953) (lf 57729259986953)) (lf 15369543845)) (node (node (lf 87420906365067) (lf 1144021519950659638) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449600043) (lf 950352988990685192) (lf 7449600043) (lf 7449600043)) (node (lf 1712209) (lf 1098976176351641650) (lf 1712209) (lf 1712209)) (lf 1958125)) (node (node (lf 99516071190661) (lf 7822194189957278826520) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388631) (lf 1004407181514620964) (lf 12282388631) (lf 12282388631)) (lf 974919) (lf 9408965512754617893054)) (node (node (lf 86441664369572064459407374) (lf 8264952085320225423400) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 936836692550746120) (lf 4228309023) (lf 4228309023)) (lf 6241820749) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 864779649745617040) (lf 9371864816135868874792) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 175926223028272) (lf 936823494652854280) (lf 175926223028272) (lf 175926223028272)) (lf 1585320401457315920)) (node (node (lf 110512261177481) (lf 900827138058944536) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944578930204834) (lf 7822284280641524072506) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99740291179273090748661770) (lf 7674611224670521081870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7047258185)) (node (node (lf 26939175837705) (lf 13825065027) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 122604942131212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15101206735) (lf 1071946878650023972) (lf 15101206735) (lf 15101206735)) (lf 2007157)) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 12953493657) (lf 1004407181917274154) (lf 12953493657) (lf 12953493657)) (lf 5973385289) (lf 3440913))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 112161729380396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 639588116121894924) (lf 117111747322053) (lf 117111747322053)) (lf 1990887)) (node (node (lf 13624270987) (lf 11274616867) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 9371864829330008408128) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 936830091722620948) (lf 112713566560397) (lf 112713566560397)) (lf 16040943819)) (node (node (lf 114908697043081) (lf 6715371526736136437776) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557187621) (lf 1004407180038225934) (lf 3557187621) (lf 3557187621)) (node (lf 942163) (lf 882798990016774186) (lf 942163) (lf 942163)) (lf 17114783987)) (node (node (lf 10805780631) (lf 8264952079822667284510) (lf 10805780631) (lf 10805780631)) (node (lf 855786745484361882) (lf 127558314950704) (lf 855786745484361882) (lf 855786745484361882)) (lf 761931) (lf 3408159))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 6912663591) (lf 109963242962996) (lf 6912663591) (lf 6912663591)) (node (lf 6912811079) (lf 6272631652368769122316) (lf 6912811079) (lf 6912811079)) (lf 7852564549)) (node (node (lf 774698310208405636) (lf 12080144436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259883) (lf 123159127523406) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929432590) (lf 882796797167697958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 1220629) (lf 112159850332176) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 116009886548010) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 1099008059235991600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816699)) (node (node (lf 12550660251) (lf 109961766567966) (lf 12550660251) (lf 12550660251)) (node (lf 4362592311) (lf 8559919828922833928200) (lf 4362592311) (lf 4362592311)) (lf 1826971) (lf 3162419))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 9371783759039157452854) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1071933684510490636) (lf 57729796874249) (lf 57729796874249)) (lf 7986815079)) (node (node (lf 113810124972175) (lf 12482797626) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600015) (lf 855758701561626632) (lf 7449600015) (lf 7449600015)) (node (lf 53331750412361) (lf 1071964474192019524) (lf 53331750412361) (lf 53331750412361)) (lf 1958097)) (node (node (lf 810731505810817156) (lf 7822239225953552613400) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454263) (lf 950352991003951142) (lf 16577454263) (lf 16577454263)) (lf 1777875) (lf 1843393)) (node (node (lf 105014166282391) (lf 7600878305864728363048) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691405495) (lf 6125057697579801018376) (lf 106115691405495) (lf 106115691405495)) (lf 15101305037) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 8264979106917989695528) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911309471) (lf 8560027915313891016712) (lf 105015911309471) (lf 105015911309471)) (lf 1040479)) (node (node (lf 92918464454791) (lf 3473791) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766217) (lf 109963377180726) (lf 11342766217) (lf 11342766217)) (node (lf 128106595131529) (lf 8560226075896518934540) (lf 128106595131529) (lf 128106595131529)) (lf 16040927463)) (node (node (lf 927820697673220230) (lf 13087801408) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477609) (lf 1044957718224109576) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395921) (lf 747687701318516772) (lf 53331750395921) (lf 53331750395921)) (lf 130857723298000)) (node (node (lf 954862087250813060) (lf 7379562404179991855128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802505322675) (lf 1004407181648838694) (lf 135802505322675) (lf 135802505322675)) (lf 1728711) (lf 3227907))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 9371900844932887904296) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 7231979435594699227144) (lf 1597507) (lf 1597507)) (lf 8302034753247350751392)) (node (node (lf 7379454317793297612932) (lf 13087473688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288703019) (lf 112162668904506) (lf 3288703019) (lf 3288703019)) (node (lf 13893197963) (lf 1098956382188994574) (lf 13893197963) (lf 13893197963)) (lf 15638241481)) (node (node (lf 10035389073414974177288) (lf 14227767363) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 1044957718492545036) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912724066449) (lf 8560226089090658467876) (lf 114912724066449) (lf 114912724066449)) (lf 134706483601589)) (node (node (lf 10671546503) (lf 7084306415907579953182) (lf 10671546503) (lf 10671546503)) (node (lf 100067639099544) (lf 1044951123436044330) (lf 100067639099544) (lf 100067639099544)) (lf 6510288921) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 139649520484396) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 8707529812508821061644) (lf 125908377247941) (lf 125908377247941)) (lf 1990819)) (node (node (lf 5167489035) (lf 11544059948) (lf 5167489035) (lf 5167489035)) (node (lf 95119232770189) (lf 116561118134336) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 9002947938064399990804) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613)) (node (node (lf 936828446616682632) (lf 9371702673355143708688) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7852171301) (lf 87970863013908) (lf 7852171301) (lf 7852171301)) (node (lf 1744981) (lf 8707718980185845383210) (lf 1744981) (lf 1744981)) (lf 1144050111280365750)) (node (node (lf 14563942553) (lf 7822239229252087496734) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 1044957721847988286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1007691) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 113261777895476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 8560036924712169029644) (lf 15503843527) (lf 15503843527)) (lf 15638241477)) (node (node (lf 918828891648401540) (lf 1144021519816441908) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485351) (lf 116009886015530) (lf 7449485351) (lf 7449485351)) (node (lf 131405532717199) (lf 104464342564912) (lf 131405532717199) (lf 131405532717199)) (lf 17114718443)) (node (node (lf 5704458261) (lf 6346391613663047041048) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578662) (lf 122608298491966) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729159) (lf 8781587035567761784900) (lf 729159) (lf 729159)) (lf 14093884496544902529118)) (node (node (lf 172045) (lf 9371900839435329765406) (lf 172045) (lf 172045)) (node (lf 69823350956063) (lf 7674485120582419595272) (lf 69823350956063) (lf 69823350956063)) (lf 1663131) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 7527136365566029725736) (lf 123705863954585) (lf 123705863954585)) (node (lf 864796144299327646) (lf 7674593206973476683784) (lf 864796144299327646) (lf 864796144299327646)) (lf 2089183)) (node (node (lf 84122371432581) (lf 878285499884830736) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 9371873831031705026614) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 765699907113009166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577847527)) (node (node (lf 1187857) (lf 954873085252239432) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 87970326142988) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858317001) (lf 7674611236765148987428) (lf 114912858317001) (lf 114912858317001)) (lf 16577896691)) (node (node (lf 1677910023) (lf 105563317338136) (lf 1677910023) (lf 1677910023)) (node (lf 12953510069) (lf 1062972118746890278) (lf 12953510069) (lf 12953510069)) (lf 1826967) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 8264952087519248678956) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8560172030501967134728) (lf 1630403) (lf 1630403)) (lf 106994141370981130044981282)) (node (node (lf 80396297311661228071944203) (lf 10940039198) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3020251149) (lf 139650460008506) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 855771900063236116) (lf 59928820162629) (lf 59928820162629)) (lf 7449976939)) (node (node (lf 79724190736521) (lf 17046986878) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945163411) (lf 1004392886386851854) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101206729) (lf 1044926379994775590) (lf 15101206729) (lf 15101206729)) (lf 134706416484532)) (node (node (lf 1253401) (lf 8264898036627138740254) (lf 1253401) (lf 1253401)) (node (lf 4228341811) (lf 1098994318964588586) (lf 4228341811) (lf 4228341811)) (lf 15101272277) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 9371765743541136310324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 765699906978791436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315726437)) (node (node (lf 95117487743115) (lf 837768497676632116) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119165653132) (lf 116561655005256) (lf 95119165653132) (lf 95119165653132)) (node (lf 8707854107422429315212) (lf 801730904363253796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726093)) (node (node (lf 3422724115) (lf 9371756716550672252944) (lf 3422724115) (lf 3422724115)) (node (lf 12148170901) (lf 122605479002132) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632852) (lf 936856480001851440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 206716105719896)) (node (node (lf 221203) (lf 7084387480700872769566) (lf 221203) (lf 221203)) (node (lf 532533) (lf 1099008066416705644) (lf 532533) (lf 532533)) (lf 1827037) (lf 3309861))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 9371900851529957670964) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 8707628891700623392780) (lf 1646665) (lf 1646665)) (lf 15906676901)) (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228210727) (lf 1004392885984198664) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125297806) (lf 134151156957232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718415)) (node (node (lf 99516071190675) (lf 9371657641756916432920) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 950352990869733412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 974931) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777399830) (lf 94569274638376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228341791) (lf 9002677715489687502856) (lf 4228341791) (lf 4228341791)) (lf 6510321749) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 1138823) (lf 1138823)) (node (lf 106113677861009) (lf 8265042157312772997160) (lf 106113677861009) (lf 106113677861009)) (node (lf 1144019871287656606) (lf 7674611221371986198536) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 12986944728738600517712)) (node (node (lf 110511187370117) (lf 13087408144) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 123157516910646) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 738668407435853838) (lf 1663051) (lf 1663051)) (lf 15503777959)) (node (node (lf 26939175854089) (lf 954875284275494988) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 950352989259120652) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085573321) (lf 936838887815643172) (lf 123709085573321) (lf 123709085573321)) (lf 16577880243)) (node (node (lf 3691241495) (lf 113259898847256) (lf 3691241495) (lf 3691241495)) (node (lf 12953510041) (lf 122606955397162) (lf 12953510041) (lf 12953510041)) (lf 9076798002143725928598) (lf 3293449))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 102266124582956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 9002947931467330224136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876163)) (node (node (lf 13624254603) (lf 810740302842593320) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 109964048269376) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 7010501419716539875348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726091)) (node (node (lf 114908697059465) (lf 6198817656675055681552) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 116008006582286) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8265082710607389065360) (lf 8560226090190170095654) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1040503)) (node (node (lf 10330573011789929414664) (lf 94568603549726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 116011630624816) (lf 105015911276715) (lf 105015911276715)) (lf 15101272217) (lf 3473693))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 7600923348458071916596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 936836692819181580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852630117)) (node (node (lf 112709673787525) (lf 1008905283517022260) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 123158993305676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 1098968479770247204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906480301)) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 122606553661476) (lf 12148056213) (lf 12148056213)) (node (lf 134704738771093) (lf 1071971067906097200) (lf 134704738771093) (lf 134704738771093)) (lf 8523833451)) (node (node (lf 3959676955) (lf 7822284265248361283614) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 630578717843881992) (lf 1564735) (lf 1564735)) (lf 1810587) (lf 3359023))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 7084387493895012302902) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 936825693676109836) (lf 57729796874309) (lf 57729796874309)) (lf 9003074085041038983332)) (node (node (lf 113809185431691) (lf 864793393975787578) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436175) (lf 1004396184519131144) (lf 7449436175) (lf 7449436175)) (node (lf 44535523156041) (lf 936853186835775550) (lf 44535523156041) (lf 44535523156041)) (lf 16040960209)) (node (node (lf 117108257235077) (lf 8264916047727113371672) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577388723) (lf 1004417077119418404) (lf 16577388723) (lf 16577388723)) (lf 581655) (lf 2089185)) (node (node (lf 88521357615247) (lf 98967321215016) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341879) (lf 1044923083607834632) (lf 8523341879) (lf 8523341879)) (lf 761941) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 1008894837821472912) (lf 8265069178910537269288) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953575585) (lf 1044909887320358920) (lf 12953575585) (lf 12953575585)) (lf 123709890961569)) (node (node (lf 110512261243017) (lf 918841536568459288) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 105565599039546) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893214411) (lf 882783596853985294) (lf 13893214411) (lf 13893214411)) (lf 7047028777)) (node (node (lf 44531361882121) (lf 13826023502) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 1004400582834143244) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573265) (lf 7010564478907416199204) (lf 123709085573265) (lf 123709085573265)) (lf 7852679253)) (node (node (lf 10268893319) (lf 139648178307096) (lf 10268893319) (lf 10268893319)) (node (lf 12148088985) (lf 950367284923760682) (lf 12148088985) (lf 12148088985)) (lf 729173) (lf 3457297))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 113261241024556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 7674485122781442850828) (lf 125907840344261) (lf 125907840344261)) (lf 1892547)) (node (node (lf 11476885643) (lf 11275624488) (lf 11476885643) (lf 11476885643)) (node (lf 3020201997) (lf 7822347334334842257472) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871693) (lf 1062930883168043028) (lf 130305886871693) (lf 130305886871693)) (lf 16040943787)) (node (node (lf 114909770817677) (lf 6862945479326081286160) (lf 114909770817677) (lf 114909770817677)) (node (lf 3557187605) (lf 1004417075643023374) (lf 3557187605) (lf 3557187605)) (node (lf 1745107) (lf 936842186350526506) (lf 1745107) (lf 1745107)) (lf 16577880247)) (node (node (lf 88520954912905) (lf 98966650126366) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 129756532932656) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1007709) (lf 3440927))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 9371846808334429126708) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 738667307924226060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852564517)) (node (node (lf 918813498284261508) (lf 13087703092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288686607) (lf 139651802185806) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644899552838074382) (lf 93469226172458) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523735147)) (node (node (lf 1677893651) (lf 113259361976336) (lf 1677893651) (lf 1677893651)) (node (lf 1098977826827436180) (lf 122606956314666) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 7674728344649111994430) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315707)) (node (node (lf 12550627475) (lf 9371846796239801221150) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 720654014831771656) (lf 35738356211743) (lf 35738356211743)) (lf 1728715) (lf 3195187))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 7527136373262611120182) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 1098955282677366796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047274567)) (node (node (lf 113810124955787) (lf 13087752250) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142112670088564097038) (lf 950363984107126792) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 44535523123217) (lf 1098986071956291652) (lf 44535523123217) (lf 44535523123217)) (lf 1941737)) (node (node (lf 954846693886673028) (lf 8264961083723387158552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282290327) (lf 1004396186532397094) (lf 12282290327) (lf 12282290327)) (lf 1827033) (lf 17047486656)) (node (node (lf 105014166282383) (lf 100066832859176) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691405471) (lf 6272631650169745866760) (lf 106115691405471) (lf 106115691405471)) (lf 14832804045) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 8191210140077751713934) (lf 102265856147496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866551) (lf 6272640657369000624136) (lf 140200551866551) (lf 140200551866551)) (lf 778271)) (node (node (lf 92919001325703) (lf 3506559) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749927) (lf 112162400469046) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035209) (lf 9003074034455920082956) (lf 128107132035209) (lf 128107132035209)) (lf 16577798375)) (node (node (lf 927828394321764490) (lf 1144019869408149568) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288670225) (lf 1062972116733624328) (lf 3288670225) (lf 3288670225)) (node (lf 53331750363153) (lf 7674593222366639472676) (lf 53331750363153) (lf 53331750363153)) (lf 7852679219)) (node (node (lf 1237015) (lf 7527136356769936703512) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1004410480183771174) (lf 105015642742935) (lf 105015642742935)) (lf 2023635) (lf 3252619))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 123156577386536) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7674701293364533772296) (lf 565315) (lf 565315)) (lf 942181)) (node (node (lf 7379454317793767399558) (lf 810737553727979550) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 113262180548666) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 738678309751390228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15638241449)) (node (node (lf 10035389090457605750796) (lf 14228676692) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602810945683) (lf 1062965519932293132) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101206733) (lf 765703199339659302) (lf 15101206733) (lf 15101206733)) (lf 134705544077493)) (node (node (lf 12282224791) (lf 7527028273677414498334) (lf 12282224791) (lf 12282224791)) (node (lf 105565331456152) (lf 1062965521945559082) (lf 105565331456152) (lf 105565331456152)) (lf 729161) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 125906229469349) (lf 7822239241346715402292) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 9002677717688710758412) (lf 117111747289221) (lf 117111747289221)) (lf 1597603)) (node (node (lf 1140957189) (lf 11543273516) (lf 1140957189) (lf 1140957189)) (node (lf 130303739125925) (lf 9371900858127027437632) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9003074038853966594068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1639370194860933164)) (node (node (lf 936836693155233932) (lf 94567664025616) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852171285) (lf 1004393986301149204) (lf 7852171285) (lf 7852171285)) (node (lf 64327135043605) (lf 8707908131370195288106) (lf 64327135043605) (lf 64327135043605)) (lf 1693418338862825560)) (node (node (lf 7969714099905612644488) (lf 8264961087021922041886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532539) (lf 1071979319612260414) (lf 532539) (lf 532539)) (lf 614427) (lf 3195173))) (node (node (node (lf 11208417415) (lf 3228021) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981061849222) (lf 9371873829932193398836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 765688905688498188) (lf 13893165191) (lf 13893165191)) (lf 15638241445)) (node (node (lf 1171471) (lf 900827140072210486) (lf 1171471) (lf 1171471)) (node (lf 4228259855) (lf 1004379691844468744) (lf 4228259855) (lf 4228259855)) (node (lf 131405532684431) (lf 114359947362352) (lf 131405532684431) (lf 131405532684431)) (lf 16040943823)) (node (node (lf 46732801155093) (lf 6641539518842936737816) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 130852622024787) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974937) (lf 8781695121958818873412) (lf 974937) (lf 974937)) (lf 14093884496544902398014)) (node (node (lf 1279072873453092876) (lf 123155906297886) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4228341815) (lf 720657313366704136) (lf 4228341815) (lf 4228341815)) (lf 2056347) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 105564391079976) (lf 106113677910161) (lf 106113677910161)) (node (lf 1144019871287689398) (lf 8560036922513145774088) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1826975)) (node (node (lf 92918464454789) (lf 900827137522073616) (lf 92918464454789) (lf 92918464454789)) (node (lf 15637749897) (lf 8265096208204882935862) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 87970460073998) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040911047)) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 122606285062156) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573325) (lf 8560054952304818077732) (lf 123709085573325) (lf 123709085573325)) (lf 16846332147)) (node (node (lf 3691192343) (lf 7822320290746845429784) (lf 3691192343) (lf 3691192343)) (node (lf 12282405033) (lf 1071979318001647654) (lf 12282405033) (lf 12282405033)) (lf 2023623) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 8560226073697495678984) (lf 1663171) (lf 1663171)) (lf 1892581)) (node (node (lf 9597722763) (lf 10603749406) (lf 9597722763) (lf 9597722763)) (node (lf 7315234859) (lf 7527172407557188288576) (lf 7315234859) (lf 7315234859)) (node (lf 44535388872717) (lf 936836693356052500) (lf 44535388872717) (lf 44535388872717)) (lf 7315742763)) (node (node (lf 88520417992845) (lf 17047249022) (lf 88520417992845) (lf 88520417992845)) (node (lf 133603213598867) (lf 1004393985898496014) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 7674701309857208188966) (lf 123709085524113) (lf 123709085524113)) (lf 1103514964915290292)) (node (node (lf 1261021641035644936) (lf 92369580261406) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228341803) (lf 1099000916034355242) (lf 4228341803) (lf 4228341803)) (lf 14564368585) (lf 3375389))) (node (node (node (lf 7231862348606289805445) (lf 3260771) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 7084387492795500675124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 87970325856268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852597349)) (node (node (lf 112709673787531) (lf 864790095440904244) (lf 112709673787531) (lf 112709673787531)) (node (lf 129753983303844) (lf 123158724870216) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707854109071898083468) (lf 855774099891798052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726061)) (node (node (lf 3422740499) (lf 100065222246416) (lf 3422740499) (lf 3422740499)) (node (lf 16443154611) (lf 1004407180440879124) (lf 16443154611) (lf 16443154611)) (node (lf 121510599237829) (lf 1044942872669356080) (lf 121510599237829) (lf 121510599237829)) (lf 206715971502168)) (node (node (lf 221195) (lf 102265185058846) (lf 221195) (lf 221195)) (node (lf 532525) (lf 5239505895649074839560) (lf 532525) (lf 532525)) (lf 1810643) (lf 3326245))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241189) (lf 123157382692916) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 8781415867995595816972) (lf 57729259987013) (lf 57729259987013)) (lf 16443547845)) (node (node (lf 5301739535) (lf 12214362166) (lf 5301739535) (lf 5301739535)) (node (lf 2886000655) (lf 950350789967396872) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125265038) (lf 855781796473192498) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696983758)) (node (node (lf 117108257235091) (lf 7084306412609045069848) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292339) (lf 1004396186398179364) (lf 12819292339) (lf 12819292339)) (lf 679959) (lf 17114816751)) (node (node (lf 10551960982613777399822) (lf 6715425583125804515368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341883) (lf 738678308946083848) (lf 8523341883) (lf 8523341883)) (lf 6510321741) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 109962437656616) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 855758700152225800) (lf 1581121) (lf 1581121)) (lf 1585320401457348696)) (node (node (lf 92919001391241) (lf 878294296514854936) (lf 92919001391241) (lf 92919001391241)) (node (lf 129205167038635) (lf 9371954895824997842998) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302231115) (lf 7674584203072756809742) (lf 5302231115) (lf 5302231115)) (lf 9076870068535266164902)) (node (node (lf 44531361898505) (lf 13691805772) (lf 44531361898505) (lf 44531361898505)) (node (lf 92484965266054652776169490) (lf 1004396184787566604) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14027448521) (lf 1044925280483147812) (lf 14027448521) (lf 14027448521)) (lf 16846315699)) (node (node (lf 3691175943) (lf 8265096191712208519192) (lf 3691175943) (lf 3691175943)) (node (lf 12282306713) (lf 950357389318963242) (lf 12282306713) (lf 12282306713)) (lf 1777753) (lf 3391755))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 105564659515436) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 720654015100207116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876131)) (node (node (lf 10403045515) (lf 954870334661230632) (lf 10403045515) (lf 10403045515)) (node (lf 3288702989) (lf 7600977398250670227520) (lf 3288702989) (lf 3288702989)) (node (lf 100344827939109294114947084) (lf 9002749779680795328532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726059)) (node (node (lf 114909770817679) (lf 8264852992934283558928) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 122605076348942) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728595) (lf 801734195516145706) (lf 1728595) (lf 1728595)) (lf 974903)) (node (node (lf 1261056275853262856) (lf 7084360459103108497438) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015911211163) (lf 122608700391472) (lf 105015911211163) (lf 105015911211163)) (lf 14564270233) (lf 3522845))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1062937482385784844) (lf 1630279) (lf 1630279)) (lf 7315693637)) (node (node (lf 112711552868493) (lf 12080021539) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983254668) (lf 139651667968076) (lf 129753983254668) (lf 129753983254668)) (node (lf 100948774286038799349235726) (lf 91270202916902) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 130307497500845)) (node (node (lf 12013707411) (lf 9371810759746200797200) (lf 12013707411) (lf 12013707411)) (node (lf 16443154597) (lf 122606687879206) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206597) (lf 1098992666072973360) (lf 134705007206597) (lf 134705007206597)) (lf 8523833403)) (node (node (lf 10671579283) (lf 105563719991326) (lf 10671579283) (lf 10671579283)) (node (lf 4362592315) (lf 7231754255613330292744) (lf 4362592315) (lf 4362592315)) (lf 1827019) (lf 3211569))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 7822257256844736544822) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 1044912086343614476) (lf 44535120437257) (lf 44535120437257)) (lf 1892455)) (node (node (lf 87420906365063) (lf 900827140340645946) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600039) (lf 116007603929096) (lf 7449600039) (lf 7449600039)) (node (lf 53331750412365) (lf 1044939577892864062) (lf 53331750412365) (lf 53331750412365)) (lf 1958121)) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292327) (lf 1044957720103157796) (lf 12819292327) (lf 12819292327)) (lf 974871) (lf 2089153)) (node (node (lf 105014166282395) (lf 9371756729744811786280) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672799) (lf 1062937482117349384) (lf 69823216672799) (lf 69823216672799)) (lf 761933) (lf 3473729)))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079192) (lf 113260972589096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581247) (lf 1071931485487235080) (lf 1581247) (lf 1581247)) (lf 15101304993)) (node (node (lf 6198790635083801870468) (lf 10200834072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944578863022218) (lf 9371810782835944980538) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772262603) (lf 936826793187737614) (lf 15772262603) (lf 15772262603)) (lf 13282128667113555558440)) (node (node (lf 44533509398541) (lf 1008922877850550356) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 950363984375562252) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448465) (lf 9002812838871671652388) (lf 14027448465) (lf 14027448465)) (lf 7852564565)) (node (node (lf 12282175639) (lf 6641584558137745408030) (lf 12282175639) (lf 12282175639)) (node (lf 12953395353) (lf 1004410480452206634) (lf 12953395353) (lf 12953395353)) (lf 5973385241) (lf 3522833))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 8265096202707324796972) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 720657313635139596) (lf 112713432342661) (lf 112713432342661)) (lf 1990891)) (node (node (lf 13624500363) (lf 11274838056) (lf 13624500363) (lf 13624500363)) (node (lf 7315234853) (lf 8265069192104676802624) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 1098959680723877908) (lf 130306155323589) (lf 130306155323589)) (lf 16846250155)) (node (node (lf 114909770817673) (lf 7084306408210998558736) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852171315) (lf 1044957718626762766) (lf 7852171315) (lf 7852171315)) (node (lf 1728707) (lf 1044928579018031146) (lf 1728707) (lf 1728707)) (lf 17114783975)) (node (node (lf 10805780629) (lf 9371756724247253647390) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078618) (lf 129757338239024) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 761883) (lf 3473695))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 819747502366670982) (lf 112162266251316) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893181639) (lf 7231862344203410636812) (lf 13893181639) (lf 13893181639)) (lf 6778560549)) (node (node (lf 7527046280383705464964) (lf 1144013269854748707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485355) (lf 123159530176596) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967695) (lf 801734202898137130) (lf 131405666967695) (lf 131405666967695)) (lf 69826438291535)) (node (node (lf 5704425491) (lf 116557896908816) (lf 5704425491) (lf 5704425491)) (node (lf 1499191) (lf 10738098224) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 8560172060188781084734) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846250171)) (node (node (lf 12550627467) (lf 112160789856286) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 6051171642093026263048) (lf 69823350956087) (lf 69823350956087)) (lf 2056403) (lf 3277107))) (node (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11342766245) (lf 7822284278442500816950) (lf 11342766245) (lf 11342766245)) (node (lf 99135754527527676485877768) (lf 7674728317161321299980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047274535)) (node (node (lf 113810124955783) (lf 1144021520219095098) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288703017) (lf 1004407179635572744) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412305) (lf 1098992669026058320) (lf 53331750412305) (lf 53331750412305)) (lf 15906709713)) (node (node (lf 954862087250813074) (lf 100065759117336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16577388711) (lf 116009617195046) (lf 16577388711) (lf 16577388711)) (lf 1777863) (lf 3162371)) (node (node (lf 8191075032088930599054) (lf 9371765736944066543656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117051) (lf 738665108900970504) (lf 140200686117051) (lf 140200686117051)) (lf 123160135106764) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 9371783751342576058408) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551866527) (lf 747672308155727880) (lf 140200551866527) (lf 140200551866527)) (lf 1843423)) (node (node (lf 110511187370119) (lf 3539327) (lf 110511187370119) (lf 110511187370119)) (node (lf 11342749833) (lf 8265069186607118663734) (lf 11342749833) (lf 11342749833)) (node (lf 8560262142083443769540) (lf 666610813397794830) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257863)) (node (node (lf 927828394321764486) (lf 918844288233209928) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477585) (lf 1071979315988381704) (lf 4362477585) (lf 4362477585)) (node (lf 12396644407632502259728) (lf 8560036937906308562980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986896947)) (node (node (lf 1677910035) (lf 7600923333064909127704) (lf 1677910035) (lf 1677910035)) (node (lf 135802505322663) (lf 1004417077253636134) (lf 135802505322663) (lf 135802505322663)) (lf 1827015) (lf 3285391))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 9371954888128416448552) (lf 417827) (lf 417827)) (node (lf 581699) (lf 8560145008904202862600) (lf 581699) (lf 581699)) (lf 942183)) (node (node (lf 7379454317793767399556) (lf 900827138461597726) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 747685509006147604) (lf 1679437) (lf 1679437)) (lf 15638012073)) (node (node (lf 10035389090457605750792) (lf 15033172003) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816619585683) (lf 1071979316256817164) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556881) (lf 855775192826642470) (lf 123709085556881) (lf 123709085556881)) (lf 134706416615636)) (node (node (lf 12282159239) (lf 7600815249972386922526) (lf 12282159239) (lf 12282159239)) (node (lf 105565197238424) (lf 1071972721200316458) (lf 105565197238424) (lf 105565197238424)) (lf 5973286937) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 8264961099116549947444) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 738678309214519308) (lf 125907840311429) (lf 125907840311429)) (lf 8929278100447367282850)) (node (node (lf 3020038157) (lf 13087637548) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707800064226900869260) (lf 765702107344224292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13429720636300764741676)) (node (node (lf 936836693155233928) (lf 6715425569931664982032) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987297813) (lf 950352989795991572) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 855781789896425520) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 206716105818216)) (node (node (lf 1269787) (lf 100066161770526) (lf 1269787) (lf 1269787)) (node (lf 483381) (lf 1062972120760156228) (lf 483381) (lf 483381)) (lf 1007643) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 8265096207105371308084) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 7231889365801174908940) (lf 15503777927) (lf 15503777927)) (lf 16443613413)) (node (node (lf 1140973579) (lf 954870335600754742) (lf 1140973579) (lf 1140973579)) (node (lf 7449600049) (lf 1004380791356112904) (lf 7449600049) (lf 7449600049)) (node (lf 8781650092566125297862) (lf 127554087092272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718439)) (node (node (lf 5704425477) (lf 8264852997332330070040) (lf 5704425477) (lf 5704425477)) (node (lf 11437512780695877238806) (lf 130856850292846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 729111) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 9371954882630858309662) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 666607514862911496) (lf 34638576148511) (lf 34638576148511)) (lf 9224371956932425629850) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 7527172394363048755240) (lf 123705863954577) (lf 123705863954577)) (node (lf 9371810785588751548574) (lf 765686706665242632) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1843297)) (node (node (lf 110510650499205) (lf 918841536031588368) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 116560447045686) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769480) (lf 936836692953399310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040911015)) (node (node (lf 26939175854093) (lf 1144024269602144328) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 1004392886252634124) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448525) (lf 8707628904894762926116) (lf 14027448525) (lf 14027448525)) (lf 16443662515)) (node (node (lf 2080563219) (lf 109961363914776) (lf 2080563219) (lf 2080563219)) (node (lf 12282405017) (lf 1099000915765919782) (lf 12282405017) (lf 12282405017)) (lf 1630359) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 9371756731943835041836) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 8707800026287440527368) (lf 1613893) (lf 1613893)) (lf 1925349)) (node (node (lf 10403029131) (lf 13087522846) (lf 10403029131) (lf 10403029131)) (node (lf 3288703013) (lf 7600959383852160712768) (lf 3288703013) (lf 3288703013)) (node (lf 59928820162573) (lf 1071944682177413140) (lf 59928820162573) (lf 59928820162573)) (lf 7449960523)) (node (node (lf 114908697059469) (lf 7084234350616960499728) (lf 114908697059469) (lf 114908697059469)) (node (lf 6863008549520194945170) (lf 950352989393338382) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027399313) (lf 7674728331454972461094) (lf 14027399313) (lf 14027399313)) (lf 134705476960436)) (node (node (lf 10330573011789929414664) (lf 9371702681051725103134) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8254906427) (lf 122607492284464) (lf 8254906427) (lf 8254906427)) (lf 14564368537) (lf 3391773))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 102266661453876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 855771899526365196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258181)) (node (node (lf 112711552835723) (lf 918833290969448500) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 139651399532616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 1044925284241702948) (lf 61028331806735) (lf 61028331806735)) (lf 15906676941)) (node (node (lf 82814444134824463330082835) (lf 102264245534736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 1062972117538930708) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007239381) (lf 1062957271447273520) (lf 134705007239381) (lf 134705007239381)) (lf 2056315)) (node (node (lf 483355) (lf 9371783745845017919518) (lf 483355) (lf 483355)) (node (lf 434221) (lf 6124949611188743929864) (lf 434221) (lf 434221)) (lf 1810635) (lf 3162407))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786663433) (lf 9371954894725486215220) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 855760899175481356) (lf 40136939708425) (lf 40136939708425)) (lf 16443547813)) (node (node (lf 5301854223) (lf 13087719478) (lf 5301854223) (lf 5301854223)) (node (lf 7449436199) (lf 1004393985495842824) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092016033906830) (lf 936846589766008882) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040960233)) (node (node (lf 117110136283283) (lf 92369177608216) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388647) (lf 122606552743972) (lf 12282388647) (lf 12282388647)) (lf 778311) (lf 17114718399)) (node (node (lf 10551960982613777367054) (lf 7084360464600666636328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 87970057420808) (lf 69823216705567) (lf 69823216705567)) (lf 794717) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 112161460944936) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592305) (lf 882780298319101960) (lf 4362592305) (lf 4362592305)) (lf 1585320401457348688)) (node (node (lf 110511187435657) (lf 878301993096364056) (lf 110511187435657) (lf 110511187435657)) (node (lf 837764100167843978) (lf 139650191573046) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996939) (lf 765690005200125966) (lf 5167996939) (lf 5167996939)) (lf 1908841)) (node (node (lf 44533509398543) (lf 13825064995) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319406406334308386) (lf 116007872364556) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858284177) (lf 1062939679261065252) (lf 114912858284177) (lf 114912858284177)) (lf 9224480056519836713138)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 12953493673) (lf 950363986388828202) (lf 12953493673) (lf 12953493673)) (lf 6510288981) (lf 3375377))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 109962706092076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 6272532573176966791180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925351)) (node (node (lf 11476787339) (lf 1008898686447255592) (lf 11476787339) (lf 11476787339)) (node (lf 7315267629) (lf 112163071557696) (lf 7315267629) (lf 7315267629)) (node (lf 100344827939107644646129676) (lf 855765297221992468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16846282987)) (node (node (lf 88520417976457) (lf 86871082516496) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 1004400582968360974) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 855777391849898026) (lf 696403) (lf 696403)) (lf 8523800631)) (node (node (lf 1261056275853246472) (lf 7822230222052832739358) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 138001528610987) (lf 122609505796144) (lf 138001528610987) (lf 138001528610987)) (lf 1008925627771322520) (lf 3359007))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 3691323431) (lf 9371810779537410097204) (lf 3691323431) (lf 3691323431)) (node (lf 5302198343) (lf 1098966279404814348) (lf 5302198343) (lf 5302198343)) (lf 7315693605)) (node (node (lf 112711552835717) (lf 12080930868) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288686631) (lf 116562057658446) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465358) (lf 855775199403425830) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1067481769849749676)) (node (node (lf 7748434236364146507923) (lf 109960827043856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154581) (lf 93469226459178) (lf 16443154581) (lf 16443154581)) (node (lf 134704470204565) (lf 1062977062656868400) (lf 134704470204565) (lf 134704470204565)) (lf 17114816747)) (node (node (lf 10671579275) (lf 9371810767442782191646) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 7674476113383164837896) (lf 69823350956091) (lf 69823350956091)) (lf 2056415) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128485) (lf 102266795671606) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 1062926485121531916) (lf 57729259970569) (lf 57729259970569)) (lf 7449944167)) (node (node (lf 113809185431687) (lf 12483584058) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449403407) (lf 122604673695752) (lf 7449403407) (lf 7449403407)) (node (lf 44535523155985) (lf 936856485370658884) (lf 44535523155985) (lf 44535523155985)) (lf 16040927441)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292311) (lf 1071979317867429924) (lf 12819292311) (lf 12819292311)) (lf 103367511432038938879508502) (lf 17114603713)) (node (node (lf 88521357582479) (lf 7527091329569755938856) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 1098966279136378888) (lf 8523341855) (lf 8523341855)) (lf 15101305045) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079184) (lf 9371873823335123632168) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575585) (lf 7674647250169005228040) (lf 12953575585) (lf 12953575585)) (lf 15101272225)) (node (node (lf 7379382255801213173892) (lf 10939990040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7822320309438543102010) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1044913185855242254) (lf 13758980235) (lf 13758980235)) (lf 15638257865)) (node (node (lf 44533509398537) (lf 14227767331) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945179827) (lf 1004407179904008204) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085556937) (lf 8707718976887310499876) (lf 123709085556937) (lf 123709085556937)) (lf 7852433461)) (node (node (lf 10671546515) (lf 6715371534432717832222) (lf 10671546515) (lf 10671546515)) (node (lf 105565331554472) (lf 950373881993625642) (lf 105565331554472) (lf 105565331554472)) (lf 6510288969) (lf 3391763))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 95119098552453) (lf 116559775957036) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 666609713886167052) (lf 125908377215173) (lf 125908377215173)) (lf 1925315)) (node (node (lf 1155085) (lf 810742501865848876) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 113262583201856) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 7010564470111323176980) (lf 114912724033677) (lf 114912724033677)) (lf 15772246187)) (node (node (lf 720655664502898824) (lf 7600815242275805528080) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 1062972117136277518) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 1062942977795948586) (lf 1990867) (lf 1990867)) (lf 17114783927)) (node (node (lf 10268876937) (lf 6863008537417445982238) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998013082) (lf 130856849883184) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 680011) (lf 3490079))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981128999074) (lf 9371864822732938641460) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503794375) (lf 8707601870102859120652) (lf 15503794375) (lf 15503794375)) (lf 15906709733)) (node (node (lf 918828891648401546) (lf 1144013272338382900) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228259879) (lf 139652204838996) (lf 4228259879) (lf 4228259879)) (node (lf 131405532717255) (lf 855777398426681386) (lf 131405532717255) (lf 131405532717255)) (lf 8523735143)) (node (node (lf 1677893637) (lf 123154966773776) (lf 1677893637) (lf 1677893637)) (node (lf 34638307680295) (lf 14966587440) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 8560226103384309628990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1144052310303654074)) (node (node (lf 837756402512576650) (lf 113260301500446) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362592287) (lf 6272532570977943535624) (lf 4362592287) (lf 4362592287)) (lf 1728667) (lf 3309875))) (node (node (node (lf 79791760605869320014209028) (lf 3408255) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 105565330604086) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 8560172032700990390284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927751)) (node (node (lf 711647915559436422) (lf 1008913531800387648) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477613) (lf 950373879711924232) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 1099009161700474990) (lf 53331750395977) (lf 53331750395977)) (lf 1941713)) (node (node (lf 7822230218758660702340) (lf 9371765728147973521432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841255) (lf 122606686961702) (lf 105015642841255) (lf 105015642841255)) (lf 2023641) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 7527109343968265453608) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 7231862342004387381256) (lf 106115691372703) (lf 106115691372703)) (lf 794719) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p27043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df41b78c19045e1ae4009801904ca18e419a46b9845e1dfc132801500c20cd45f1863d05b61ae23bfc6370d1e0a7461882dd18251df660c822f18160b846d982e305be2f8c6188c25016e37223b7c2230cb60d0c11a46b9853a304a312c5ad0b25186e3668646899b019c131449180921ae21bbc1dd03b6008a027c4cd04fa013c6d9435f8efa001a197c1db0779013e114804f07520d7c35d829d099a09f460580b7065d013e1af804f183e133413e8c0b065e133413e8c0b183208a405b8ddd1afd013e266827d18160d7c027832e86bf3064266827d18160b8c618432f98320b845f1404f899a09f4605804f06be30941ae841d0ede104c0fd8bf0809f013c2668289185a09f4605867d044a1ffc133832f04520c5c3ee83150c4a18a43828be9000a30cc023835904b619bc12987cf058a0b0c3bf8c2f1bc22f5a027c4cd04fa302c60c8ddb099a099c13e8c0b051230b43ed87810fa2089460c822915fe2c04428835d072a0e441bb83790922217417082e3009e0edc1da840317c630c405b86bb01fe042414d84e309ca0b0c2f385930292186c10e4851899a09f46058c1904520b841718be3186202dc35d829b058608f45eb81e31bbe2fa23ffc29f183208a415a82a3056e2f5c6098c2f0162373a229c4290982114a266cc190452133414f87ff049e010c15a8bd68fff133460c866b056e30ba266c4cd008e21423ecc8750fb11eae0da878f8f1e1eaa266c7ff099921662f084c88fff08a43358dd3049d1fa635586770d8a18ac42c8875109113362668c33185e194c6f38be9065e08a43f48c2d0cca1bd4127825118620d243558c1f0d8a089c382814b10b21dfc3ec83190762376460947e9899a30cc6178be9065e306434b87031bca0d2460f82270e0a052c3ff8c250756105c18c83d10fd21f623ffc41d0ede1ffc6f483a9081a0dd442e8c0a9bd3052c2668c330e0a089c329832f06321f643bf88630e42078c2a28bd718520b0c6e14de58d2e0cbc3c28de49bcf0cbc11483530f0a09443328c2d1bcb122c4f9869b14b1378e21484529ba70b143ff4dc780ce164a3f4c8750fd1371625380da9b8301841304c0990ee1f5242ecc1904520b8c1708c3117c602dc6bf44cd8ffe21741618bd70cde08a4604825106b21332604cbd7008e133242ec66f04520934127835910a3010c6e347ff982630646d982db0ffe01845f147ff982630641148db305ba09843478c308f1b1e3442e46ad90ea1f3a197c337183208a419786ad053e0934125866b008630bc15c8bd68d5b0cdc19782290d5a19ac1268251058a00340238be9068a0cec6198c1f0e1e370419846ad865e1ab23c2c229009619c412846ad8d5a30cc19b8c1904520cf41a28c1f17d2011c12886311ad20dbc1b687fe8d5b30bc19b8c19045219bc128800d004a010c025804717ae30a45f487850d5a304c19d8c1f0e1e371419883b306de1ffe6e98c248f0b30bc32a84b1084a19bc363885b0f0a1ffc21b85430676302460f45538c561e34428432f865e154c60f4de190b21b1c25384b10d7230a22a9c3371bc2309419d833d17d230cc2a98ddf883a377a2a9cde1184a0cdc60c8aff16020cec5f4827d05120e541bb8379008e302c17182e118622f8c0c185530aae164c2458dd18856018c272868d08d10cbe1978dd09bbf2fc40de83a09b83304c60c8db305b20dfc612432f9b822fa40aa8047066e08a46ef8de3065d377e60c83b31bbe30926f1c39502f1378660c8ddf84fa374e16f8c0a9b83374c6098dc11bb30b0c6ec4ddd8766376e16f8c249b833704114833704a6010c6ecc1e317ad375e5eb82b51831375638787289ba70a446e8c27d1b65373e35a829a8fbb052c18a47878f0e1f726e6c429009619c42274dcb8852012c33884509b930ecc6bf4dc797ae13360f18be8898f13342e784c69b8b1c3c1994dc38452012c338824e8f8f219c3e3423b8cae00cc11d4dc18cde0d146194dbf816e36f635d829a982b17dc2d58622982321f43db41078aee1eec437882e820b0414009810698131c3c1a8872c980b30246028c0f05be3042604cc1518120b646034c1585d60b5c60a4dbb816e1ad414e4db98d1e1ac43764db78e661d2c6dac41910da21bc3f94db39816306416b8c129b63181c2d8852d0c4536be303853b0b56164a6d6c27104d2300a6c2c6070a1a126c2744bb58c1236125d9cbb51766164a58ecb1d163e164a6d5c6bd053536a62c985e70e22191c3ab87429b4f0f046d2c75d0eb6191a6d1cd75040a36860eb80229b3f117c2308264892319f412d448b892215f424546b98852155c33684528d6f1ae435b85e69b3b20f46cdc879104536662f985491b2f0794412886f0f6136562f781e50c26364e3d788791079364624a84b29b1f128c2774d8d8b62144c22e8d8b8d4e123a6c4c60908ba126c28584e89b0f181c2898d8588ba13b26c1c45d0c0e144c2744d818936130a6bfc6bb053935f63db887d0f4135ee30281d30eaa07b46bcc7651aef1efc422888487771afc2f343b9877617941dc4d75833e07541024d6f8c0a07246b74d7383b207fa6b8c5a90e9135be1ed8d6a9adb17fc2cb85eb0c2935ae0c981ea8c2317b42ff85030167168c30840af815e02cc2f34d6982aa0cc262ec223046d009e013802f00562f52013cc5d004e2ffa6b3c04101b5) (q (ReplayFast.packedGroup 6 0x932127c229049d092e114824a84c708ac13142658456099214bc22d052d188e303862284c308ac130425f8456097a12ec22b04b9158629d85608ab714ec2ad455f8a76157a252c42d09491136214844c889f10a422744e98c1213a2234c42b08d10a76116829c853308b414c429b845a0a6a275c60909d5139e30484e689db182427644ef8c1213ba3b8c60b0ee130060278c008d731ae460f4333845e0cca19ac22f06690cc611783309ad308bc6b442038c1a080a0fec60d03f935ce3068d7283ff18340ff42018c1a080228fc5b10a3d39862018e609aeb18346ba4ecb832e071223fc50108fd081630682049d93117c2c94ec788ba145c2474ec5831a02ce2d185ff036a38640594ec3893613223d5c7ab108d3aae2048df29d2f06341b44df182ca3a5a6f0c60908ba164a421c60d1be1202621784888a3f181c2fc851f0c4511ee22b8d9108f6202440847a58bfe3784421883f108a21bc43887a51d5538962ff8e249d8303c407a80229d5716a403b869b1d551ede43e87b71c793afe0cc8e328c2b17fc30a4ebd839238f275dc7350e913ae61058de49d6f181c1058c309d6b183c3bd4eb38c0a06240f54e2b845238aa758cc3308313abe0ac8e029d5b1444261480b90de202a3fdce1903591ed63fd87b49d573a540da4ea98332081c04b81c49d4f0f6420c4ea58e9621a443dc87d0c0621ec3b24ea39b921d2a750c7550c060fa439b87649bb317bc3aa81cf07de37642b385651af13a7e0ea8da09c0f183422e85171c0d3a7639a874a9d370c1412b8cd488ff1a6c03a843108fd397e3aa86031cbd3a6606980228a9314dc2a44e658e661d547324e978e3e376a729c6051ca53a562ba874a8fcb1eec43787e51ce139ce40b87969cbb17d472e4e5987c61ccc30281890b5239cc72c4789800e20e43c44e938bde0724711c6051c453a460ee8dbd845a36f2747c18903613a3604b852f028d3a2e03881b49ad718141fa8d6a9c7b181471e4e0b88ba382a744c5b5012e05240a380ad01c2011402084891d0f163c0e2479d8ff61e7240bc87d102d3a1601c80d89b9f08b46e741b7880637ea0d6c1b70ace06b2741c3f31ce13a0672687ee9cff385c3f94e7d8a6e166c0b4871f0be6152a2acc53b0ab139ee06484f7024930be29d8c2e9cf31a6c2d2807508ae13ec23e4def8bfe37ba6dfc73f1b7e382273bc30307c210623f1c3690fc621f43f784189c8b16747224e7587e6095c1828d269ce721f43f788690f4210643a5827b036939c612b83689cdf14545da4def9bde38ea736c303083139ae0c6836704e606d22aec53b0ab936fe3ac840503b236fc7304e6987de35e63018d789caf16a472b4e679ca21d22732c5a10bfe17bc30a883b10fa21ec72f4e6382ee05bc0114e618c1a06940ec82049cbf0fb43b24e5d8192079272dc49b0bcd374e2d08d6d0e3e374a72cc7b710f607ac2e387649caf06c45f187489af335e40f54e558ba2174c1de4de58c1a3792729c1eb1b6736cc20c4df38ba6172c6f94e519b3621aa727c08b0102008a726c87d0fc5392e6f58868905721f441585769bdf37bc20c4de78b8e379a3fcc7fb0ff13926441881b90c2206a723c073036938fe0e486051c7d39160b181b09c870724720c6050b4238fe2f78615107621f43db8e3d87e235aa71dc5a10bde185271cc5ff0e6a1d541f487651bda18526dfcdbf077d38de1b18369029a0c6271ac531182938ce30684071ae515760ba855c9c6314fc2f34e2f8a3a13b2716c43119ed38ae332824c9c4f18347134e298b3e14143094e2787f635ca712c5ef1bc1217629d885c9c4737840c4884703d61f063fd87c09c4317e429386229c3f21bc3f24e1d8bde168c6f08e1b8362386641f8e1790de1e9270ac5770f4221f44154e1386220ef2708c7ef0fee21f442287b7108607ac2de86149c1f0cf443e87e306c930ce619887a90cb219c4324e0d85c60da2705c6eb09cd37de6fb87b69c13182c3ac84070ee1381e07c84e89c0b14ec2fd855c9c0714ec2ae455988721562700c53b0ab137fe42288429afb35f40d840a7834611842c940a5814a00240534dfd8c0a03a40f74dfb86360ef26fcc6e30dce191a6ecc6031bb137de43e883a9beb18341ff8df3834a07fa6ecc615107621f43db887b1bb137c60eb80f103f9376e2ce85371bb537be42188450fed37b641d8deb90fa21ea6f4c6030e6e0f743b24ddd82d237726f3c6030e6e0fd43b24de5880606946b94de18b4618526efc45d091d202643c8808904b21bc4124ddd8be614dc2cb854b1b3a35b26edc54b0362208e41188790f4537660f585750ec91efe42287be8f5f21e43d74dd38e923726421884510e136ce3db8c3390fa1fba618c1991ae530563038c14846f00dc11b4c2f8bf610e42ad4c198b5206d2609c4a31b0530260588dbc8d271a4c3488592899b08ac34984cc97d301040704be390e21ea642287a8960302c406c4aff98121f12071c0bb0bcd037e06f800b01c5217e336872880bf03fc02f85928fd7217c3f5485d8bee1572428c0b70535200621284b1086d1ffe117834d0e1e0cc23edc83910011f461368c0a8f9f01040bc47818d0a191a3bfc46100451df6212854508691ae660c877d0d720dbc117877f04ca1a3c61882dd18260ecc1738c248eff01845f182db18260ecc1728c248d73) (ReplayFast.packedGroup 6 0x2a651a87790151196643d883a8933367473e418380e206b20bec183001a05f2237c503019221320c3c16310cd053e79e84d8815328d44b88fa312ea3ecc30185f30a6e058c3998fb71366083452088c1118a25146b6883b107a20fc6f587af1b36385c73e85490a9628b432c871b1e0e28cc0e787550b9207943b2876301521abc25483ab018a053c0c3818b0f061e2424c86dd1059053e062882b035e053c02a846f1f593ede76f8a409f6b14a40a14fb38eea290a7d1cfa312e93ec6005809e9f5f05844334fad819203042128fab9006001a7d4c04301b13e9e05b80229e0f0ffc7834fa58f6e20ea748c31b0eb23dec39f83b91d221dc27d1ca411c4a20fc70b8f3514613e86058829a9f3f3c3441d4f9d9c9a1e827cdc50f09d53e6601f8de29f2f10b42f34f9580ea049a7c9c42f09893e462f586129f1f1bac2734f8d8afa139a7c5cd770ed137f61f88dfc9f131afc05e829a9f0f074c7c2c3eb03d91efe3f38e1f0f7e379e4408de69f07010c1294f818e661d227bfc7331cbd1e2e3c580069efb1ac43234f7b86363de63ac83bc9eef171425a4a3d81d6048a4b9c1d307d63aca4b8c97312e2168c51e49738b3a165c4b94ec580e23b127bac8030f993dce334844e9ee3075c07d81fc9ad707246b54f6f8a4a30527b6c4690b253b9e0758ee69ed7151c72887449ed317e47b3c5250c45207640e87c103d93d963cf88709e773cec0f44f6381d207b27b0c6390e513d7e353852b091d364e6c986149ebb21c46ff86149eb71c343944f59815a03627abc8110e913d563ac87709ea711742734085810a066c0e24f51892a17227a7c04508993d362f184c89e97115c6d64f4981ee008a76cced90a953d1e228866909913d1603082649e871a6c74e4d818a1e36027a0c3290e2d3cfe3388de29e7b206c4204f3b8ae6135279cc4f51b593cde3d781e49e37032478d4f35831a3912799c40903fd3cc621784b29ccf399c2a54f2f808a113a782cf0511053cb605680dc9ddb14547764f2b807e027a414c73f08121dc23dac821105237ac3da87630b8e0792794c057013d3c9e04f8f25802a05e2791c1b11e4315d43a44f1f807e00e42634f1d898601142284f1b8bea1ebc3f681e50b8a12ca78cc49d0c8d3c4e40b8deb1e253c5e73e871f1ccd3c5639d831f0e2d3c4e2698f118b861d8a787c5c70ec93c366088deb1bcf379c6b54f0b8c8e3c2625086e509cd3c1e0ec831b1cc20ef41dc875d10a13c1640d84d68f2b14dc247848b08aa10bc3ca8d9b0a8d2f8e7748be31d393c0e0ec82049e0300ec04f4eff87e61d9277ec01902f13bee01c84c49df318e4393431d83420c7277bc0b71b793bd67748be31d51202640485469de71ccc3b24ef18e663bbe37087689d5f1c6475744e38d6e138c2524eed88ba13a2775c49f09893ba60c681b49dcf115c26a480d901a214a772c03f08993b8e24e85e690db02b407041a7834e21b2770c7bf03dd3b7e1fb8e929dbb058c2a44edb8bde18540e4883b182207a276ccd9b107a185271cc5eb0e3e38e276bc255051d3b560f18b0a9da7067c0114ed183fa07642064e95900a11bc2a4431d863a055a741c66d089d1cbe24d84e68e571cbc318872a95ff317457f830e9c77125426a4e398c2636742a54e2f833e055a6ccc5f502c639142188d989c53198c2274e1d9c2e20442d48e951c89384605880e09c17012c33882529b5b12542694da38092113a6ccc8230a91365622e84869af73864712487d807600fc2ad4879834e21de02e859290eb1c640ac855e90df011c2af486d8342008a433c5ff1c3921862ff8e1090af18346d1484f8a6e3662426c5ff1b2911fe2cc847e90971cdc74148498b4238e2422c3ef1af520e628a8e0a906f182471748358bfe38a211bc65d046d20ce2ff8e3a814f183405348018caa20023eec26f1b59186611387dc8477088c11d41ed8c0a07b2219c5ff0c310c5e11383168633089c18c4315844e0c52212c425086510d62128434886f109421b4235844608d226ac60109a9152e29b854a8a8f14dc2a346178bfe185a3b2c6030ec907c630281f083d318140f441ef8c0a07ba3b3c6030ecd1d8e30187628ed7180c3b544db8c02136a26cc60109b1134e30084d289af180426b4239844608e2119c22304651e7e422879e8f07219c3c1480d90ee20323fec8770ff91f1643b87c4902b218440a479b90c21e6a402c86f10092046437886c900f21e4403414f90f2053a055c87901551fb643c88108b9321f42e447d390fa1f4a3c5c7ed0f1520c63f6885690071fb4401445b9072116a40fc839103d1e4e41c8792905f21d4417435f90ea0d7a315c84d0c5520be424862a905b213c315480d909618aa2e4c8350b91201e41b85c88aef20cc2bb4805905e15da3cfc8310aed1e5641685768933203424c445b900a116a3c5c80708b5053e3cf814e81571e5405540078f16001a3c1c783000d39a63aa81d31cd1096e112825a9d9f064c0f5c60503d53b362d186138bfe184a2acc5ad0bf615623b4c6030ed13aa639a8d709c43181c7104dc18b6a3aa2618c60d1861214611688509b7708ac6e04c09845a30226d5c22d1b75367e1158d9e9b1f08b46d54d7f8c12363a60fc22d1afd094e114825284a308a4128444b8852112a228c42908a11c5e29f871682af15040ab424d8452))) (q (q (ReplayFast.packedGroup 6 0xd54396503f801a036a686d03f05460abc686503f9a2a0a9c69e503da07a0aac15d8d0ea07b31ac1538c5ea077002c00c817aa073002400a817aa06f179c81ac1f3016a03fa819c01d0022038268fc25713d5344668882af056e347a688cd11057a3522818c66b049d40be3ce8846a05b08240ff502b819204a2126c66f049940a6021824a87471edc1d1502780520e8a812c6bb0531408e8028148a00f09cc6814fbb87ca095c66b4f9f815e401406c4eff8cd60932763c68f1e89313e3b08fba80530e741cb802912ed2d962d0861496af135c2dcc5b90c2525c63538970929717b4309494788023b02061c5bf100900a63bc900701860e5c1c88b57128e099c712883f1c2e168c774818d10ce00a43ba894a96bb03f407d802296af1de480385a31c4a20fc70b8b57031a06d4039886702b2408c3db83971b921c644dd8b6516ba157a5b2c779200e2d5c0c6886703c61de48038b571b921c643db818d10ce05645b285811c06174c702819f03460e5c21085a31c4a20fc70b81b500e610a44088e9d0d2e01ac061841d0402296c7518c4f189a29642208023016e0b646254ea3808a2d825b2c3970f6e1de4803842116ae168c712883f1c2e06340da80731b921c64433815916ba380c2e9841d03fd2d8605680da96bb16b452c4b57872e0e445244b0b8e321562532c0b101b5297e2d1850500e610cc70c8ee890ab215434e480d901a1a7252dc22b04520a3a4dec0470096156a471cea30c25238631a800f0c8605e43948e0281871dd406148dd8e3237221afc2650e7a1a3c3b840c3872e0e445248779200e168c13380c31fee0d7c6bd8ee886bf042c014c0290e6a06342d185ff1b92389441d883f1bd620443a5864d06be201433d805508e23fea3c8c8310d390d7e2e08efe81871cd40c68779200e168c81185ff0f6e0e5c13389bd11c6237c10685ef1b92219c712815b0e3205640af883d107e1fb44088e170e9606d4061880516ba10745b08ec103c60b641738b0b16ae2d940688c08818701ac34b88dd11c2042c22a805508e2296c03d85ad044e3b1c3c8855f091e297c532835f085e13c40618d909d5f10e46be45bd83261cd42d083f50b7a37f67cf8614985f204470b8eae844f16b42ac8c2f0e3205646fe4225844a089c1b350238ef2401c1ce8397072229244bb87750f0629c2810c5ad12e1407e2df84d49e6f3cdc3dc41b18b5206c2757c5a91d523abc0d8466d8b5617dc80c870f1ad219b26fec7351bf940763338728a03716ac2fb90179c02405c701466d8e5219b42ad50199c0638040aa9017809205e280ac5d10ba60efa7c5c3f51f1635aa6c5c52f1b153856349826495f318040c687350b52115c0398fe315f23852809cd752022081442b85e308ca13a2808c58f034613a4807c4a30045403627684eb0b1e178c102500b8b5a30ba804cc111c9a07bc1708368a00f0e5c5365005808201142ad4ec193863b02801c65f051d3b067608da19386080c10081a31b413f76046808300453f1e0218fc68f6f1edc3bc83971fba29b2800c6eb14c53ffe6be8a589ffb168c30a4fdd872e1edc5348fdd0f6e0e5c1c88a491fdb06340c34fe18d3a20c43e64fdd872e1edc1ce89769f4b07247d28d6c9fa307641004fc598223af26e4cea91b92389276cc189030d3b5e23280f709d138be1b486971dad35f604c8fdc8f1719ec3c54cab8e663f124e1c1d5033e07fa4cac5eb1db125ee297814892f3075471747b792f2270c3bc839d072e0e447e481c912f632ac4ca8e7d0f6e2082655c1c91af925ee4bd8a8d1fa206240b08fec92f332ac4e185ef073a1de47e481c90722185441d883d1822366c73e8e3d12f132ae4e18a7583123eba4e1c7791fc20e741c88fc9084210744e18391073a1de44cb8fc90e3e17cc0b48e670eea3eea4e1c16113861c7c2f98e7d1cce366c39a883d1c4a2a4a4e1c161078e32ac4338185031a270c7138a74995705845468735031a32ac65481b11cae1e8419e8e4d05be0d9a7fdc69d00f61e4c42a4ff9831a3eba7fbc18d10cd3fd60588ff38072036a7f8c4f51fdf125426b4f178b363c5a6bec16107e235f27abcf570f753d7e2d88f5e9c1f383c3d04fed8be6376a7f5c71506613b4e0d18ed29fd3058c2ce81c91af932fe19c8cbe931b166c2d2898c9ecb3d943a54fe78b6214b42474fe583923aca7f1c5a900e63ba27f0c39d072e05f26bec1931afa3b3a7efc2cb1b560b527eec6a70a5e122a7edc7350e662a5a7eccfd9055e0a9c15d8c649fb33f6462d82ab1a113f6615182b518b13f5e0238fd58cde094a4dfcfd307ee0fb44df4fd387e20f941f989ce9fa32a3438f8a469f9316847e44fcf831235f47594fcd8092378a725c7691c961d2a7e5c7691bda184a7e4c59b0b522652669c6870d0a164a665cccb19a5196632c861299970cf46654fc78cd60b241294fc58bd6399a70dce1b0c2133c60c681b099a7334c6784fc38e3e17c47334fc1886215227dfc7330e6a2a427dec7491b92184a7ddc7330e6a25fa7dcc7330e6a2a527dbc5a91022385c3a5857503613ece1de8d8f07713eb6005829a99a70ce46694ccb8686332a7d1c2c71b9d16f62de85bb1af13e6614a86469bfb063472b4d9d8e3e265a4b8c45d0a2a123a054c0a9147d20b67cc84868f070fd474946dd82c206c2357c1931bf9) (ReplayFast.packedGroup 6 0x8cc3e6878d0c12181c59f86570d560c3c363810b0c4e129c299846b0e02162c59e46498c16183420a8649165a2ce4358c37508251926304860d020a04b48308b548c4f1824306810b023e28622bdc0030af605322c5c6510cee3f8411a45898cee1a722bdc6090c1a0b7417182e916f62cc403080ad02110be6111829f0fae1f1c11b8233046a00ac01986490ca2196c32b81d1058e0b745ce8b49175a13042ab8fcc83a326945e4414d800604f416582e305d22c448308b08800704ec09e829f066e18243068b1900060b345c9857b0f9a20c40a68bbf05e62cd4056810900c20bbc5bf414d8c12182c30686ef0d6236e43768bb90de62dfc33a86510d3a2edc1768479166a2bdc03cc12b0209000e17c8b1902760a7c1638337177a195c11a87cb0f261f0c3ec8bb1029a000c2c4860b0c1a268c1c6841280070cdc30586070c1a1054209841106ba0ea41d98baf062a000c0028b5f043e08740858137035601e457b414d866e2ef432b82350f861f643568bb10c12182c306858b082a104c208835d07520ecc5d78317062a189c3838709000a05340e8825b16fe418459a8d7901de0e3450f458b866e2ef432b82350f921fac5d8860b0c1a250c1d4858a92870cdc1e8458b8822162620f8b5e85f317642eb83d305f20ef418d8b190c1618342c483f307e20f644d7839713ad1626305860d0b12267c4e483e1072e27022c4c6090c1618341fb8a8b01de2cd44a18b5e85f3162458c80b1183e2efc17ac2f516fe418417c8b348b1304f41668b9305e21bc45df457b8446161c2c4858b0af608dc119876f176600cc5e084c109222d2a4d2cb05169e2f2c5e3855720a104ee09e89a502762db45b786f505ba2dda09dc13d134a2c3c09d839916da181c3068b53043e04b45b782db165504ee303860d027627e24dfc60b0c1a26fa09dc39716ea18242c386070c1a15ec5a9821b01aa04ec09b8b73091e2bac23c8a13142213d450749f9843a2d4a4d2c13d161e2dbc4d29061165626ac1748b769357182430585ca934b182430689a5165604140968b52934b2da41708b6e8b971aec50b440f8c12182c35d86830dd904f611e840f0586419c09e83a90b96182c3048a1f0c1a26bc0778b09016e418460f8b1105c62c9a2e5c23d081e0b0c162813d13560ea458685870b12182c2c5860d0af6172c1f78b1d083e10422e5c6090c1a269c2e586e10df22c9a2e5c6090c1a269c2ea85cb134926ae1d4860d0c0e26ac3048a1b0c16289c37080ef164e2c241fcc0b7183d04f620782c3161a08f430485870c16181c306857b027a289c50d89ab14060a5437080ef164e2c2437681050d0604c409a8b2315ca123c5908479142504f6207906705860b14586823d07f204f24d2cb21099213d44d243f98bae17644fc83bd13fe0fe458ac60b0c0e1dea4ffc60b0c1a107c20949f98c1618341d9831b163e27de514893b935a0fd44fd413d93ee04f45728609140218344d0893b026a03bc584493b8c1a182449d8113020a2c2209ec6090c1a04f449d9069161202dc5d049f78c1228042ea85cb164213244fc4939839217bc0f2440f881e2c5411e85d90bae0d241e08b1b07622812207c23d0bb2175c303840f127227dc1a483c1175e0ec450149f79272103c586823d13ee0d2430485d90bae0f045d783b120d2280449d813b01aa2edc4fcc4f513fd27de49c8b0d0c12183459a8943825a041249ccb0d047a1824836906f20e227dc4a189f912721ccc4229073127604ec06a812d13fe2cec27a8a00a0e717642eb90729433041459d49f9928616f44fb49438c12182c50f8943027603540969075143127de304860d134e24cc09d80d5025a41d44d249398c1224e44fc813b01aa04b44fb907589ea2cea838c23d0c0e2892837d06d081e08f4837907120ea1ccc422507583a618243058607144e287c27e9075107630441d681eca0eb182c3038a270b4210ca7c8c5971f2141c611e8607144a08f416c9070a0e70c6c1e05071940a18242ec85d70b9615ec1e0831b069e0d447018a1d13f6288427e81930b2e3e446fb81eea0df08f430689aca0db0b6c20750698c1218344d080eb1401285e34786ec881f2c3411e9069142e41b4579906f1662044c2078213128141be303860d025a0e6410f506d8382285a835c2e116f5103e2ec85d70c1618341a4838f0782103c5cc841714192e8602b8100942f08f430486070c1a086c09d80d51742289450e84f5142d41a65c9906785862c62586c23d161a0b0c5ad8b5f05ba2d9c5af82db05ae2ca45aa90658d1e36ea830c6090c1a4182831c6090c1a0b641728ba91682418605b806102110dae0c983f50f7e0daa1b1cbb117260bc45df436186c615d41b0505f80ce0184274402f8cee19447f0802f18b941762d982151c41416e3708766a0b31c3c1985057807204ac5b050558dd2118c27350538bf6126c28786cf0886130a828c4830cc600fc2284a3d89ee28f2827c59f09f2184a826c2e905ee34a23f4c59f0865192e32587e8a09714743814f138b3e115c27c86e108663c4c41d504980c20d7a823c1a507fe083410145639106221440d8dff09a6158c30950458b5e022c0b981c4a0870a6414e80b105a9401e161804301c1301e007801b01b12fe6603827704e209ec5fc4c07a00e09e41368c06a00f401c5fe50418cde)) (q (ReplayFast.packedGroup 6 0x188c2be858109d2285e2f181fc942717c47e04a11831a1cd42d488111c2e387c4e881b306d21a5c0358255051e08f41d04a0f8bde37f2503c5a119551b760c686dc940716a47454a018b523bd24ffc5a917c5138e2e784e293f3168471c49d7880a3dea4e8c5a91d3927062d48ee888b7109c22d49bf833240b24d7c0b1200d26362d4898c9073069479948018c1620e2018c0311001268e0cc89a28e0f16ac38349ab86b23f5a4d3c75507ae3bca4d2c4ed09d6119480749a38412389a312c53b0c49134e27c845709a526862f384e38172138a4cfc1d903f9250e31d86330fb21aa249fc5ab0bee38023eec4290c8218cc2d7855b1c0205d439447d98a5e1f623e4cbf90f921f746838275181924ee214842b0b6a1232499c57503d5244611882bd20790ed61da85e69213410c16647c78e7e1f1a3f5c7eb09ea13fc48447eb922213e448347d9885210ac04b85b509111f5e28e842d08563e3a3e4cbf9183634541358d2a8f8f06742c947c38e66374a3b7c0f3094613a2384c5151b291c1e2fb855a8d8f00240bc43e787ce3a4a356ce251bda3a82347c7c1110e3bba33ac5bb0b8e388a1e8c3d10009114e022866908a5192652186e1147518a607480ed13bd189e117822d078118660588fa286d71cdc1b545d98d82191a09dc05b0139001609d80048baf18dc14d458b883230cc3b4457b808640c2299c0b1052d103e3328043049d0f46344825e85f31c1418c42e58d120dd412f42dd8cca0a2c16dc03d049d0b6618d8412827704ec581827516e904ee13b82d8800b2dbc57b82791771000e00182670c1618341e8813b000a097c12e82db0d12016c11182f8800b00141a4813b07a2000c305860d044617642eb83bd05ba2e0c13882e305ae2f0c5e2840f17310b76305860d05be3f4c4df8b81075629e216dc2e70922418a111c41d08250016002813b87162c52002c00307a2001409d860b0c1a088c1348b8d05b6104c16e42db87a2000c002822304d204ec5c682db05bb0b9c5c1422380060f44002813b05c90016133800504be0974344805b04462dd416cc27b15d5088e133827704ea0b62002c26707160dd416e800516e209dc13a8bc304462bf21e8c3d116290bd656486e1157d0016305860d000a074417a44918d1e097a1e8c42116bd0d8e1a483bc862f018412e42f995fa09ec5e142f5800a182c30689cb05d70fdc54e42dd8bb2175c6fd42db88362d7c5a9826704d209dc13a8b5505b3097c12e868900b62c0a11ac05b04b9088e02d868904c104ee11182cd081e26ac09d42238c12182c3778db9027704ec1118b6904ee2e22111c27104d22dd209dcb6f177209b45bf400380062c5409d82db05b20bac11a8223083e02fc37c814484472c5409d823504460b745b382e916bd0b7658a841f027508d600180bf02762c5420f82db05b20bac304860d16be0b74084823500c205245aa86f905c62d9a16ecb5f016e0b445ad86f105ba2d9a175c6090c1a0414499893f01de088a16cc6090c1a042c16c810504450b965b482e316ed0b6e1cb8b148447107c594413b962a0e5c2eb85d902760ef418d82db0006078c5a6834f077e02fc11182d50de22f1216dc60d1276182c30689af07e227f209dc13b05d61824305860d05ea2ce417289a7135e1b845e28bb113560b6a172c0ef05c90bd605b8c1f04462f12175c60b05d60fdc1f58a0685d7182c30689af07da268216cc6090c1a03b407489a68277000c05f82d105d60b6409d8b9885b3182430582d905be0b9c5bd8db917510bae304860b17622e4c17583631b722dfa172c6090c16181c3068a1b134e28046ec8a1e8447088c17382f48447088c5d842db85c22e0a12dc59f1bf908de07781ec84470ba41718b3920c22e0a0e8c3eb07da275a0a6c68f04c104ee16e86090c162f1416b8db917050016305860d07c20f7c1ea89ce8007000c0a680050c12183409d810b0226189c08286f9168104ee14f8003000a0cdc09d802b04661f143ea830f082a2c5209ec4790d3901e63998f12800b0534001813d0c12183400282cd05960744056807902122bcc03082d715dd0746304860b03a236e41118b3105ae2cb2111c2db20d507465d482db168101e6304860d00f100160a68003000a0b1c5938ae50c12182c3068db916220b8458480b7044500160a68003027604f414f833705aa02c40e887c30f921f343e286ad0fb21fac3c688310faa0014583823516820b841728b8d178a08dc1728bc50c12183418780e901da274420f8b66846f182c30684150d61001605886090c1a26ac0028aef05c22b9c082812d15d1001660f83a90d76182430586ed0cea26ac2078337046a00145968b8b05ca195c5c183b3170208dc30c8317168a18a438286c7171e129c2488b850df212ac5c342378c1618341ae8413082a0f42002c3a9066e0b8416f8b3f16722cf432b83b30d3a2cdc235823704b6001418a42378c1618341ae8413082a0e5c1cc830f0216029211ac6090c1a088e02b8108829b000c09d829f066e053417c857b058e14cc2c541d1844608dc11982350ede00cc328865703a1162e058833705c60ba417386490b162b9c59f80390cae1aac187823502161f343c68dc50d8d162e304860d020a41840958aee8a670b1c19b82f9053e182430682e305d20b9c3248533020a042c18745338056) (ReplayFast.packedGroup 6 0x1e8472248618b663d9a0aec7331e2d020e1e5815d14921cd41ed81930ee629b42d088610832020c5348d6d201220ea041c3cb02ba29243b98a6d07b616840c988610832050452e81e70bf62c9c041894882bb0f2c0a08a5d0ee6057467940838a520c0c17f89f3010628b20aeca6d0e7e10542028e231eaa1bac0ae83df14c6338c27e84f906060bfc4a48a5913e628b404c8f0f81aa0522041c6d301aa13240a48145093e126c0418108943f17e42868a1f0e5d3bd62968c149ddf16cc3114ee986ee179a773c443127d3b2e39585e10ba23d6c22186670985360e2d08fbc90bf159c790414187960504679481d8ab6217c701454787be07b20a0c4150282183c2d085ed0c2a20ec6088546828305041e58a6d182a16ac2fb81c91b0638d4538874d0a3225241f18a59103a298a6c1c3cb0ee629b20a0c14119f70f2c679c3c5149d209637a84ea8a9307241ef81ea828305042f685a10c2a20ec608860f082a151e1e58d6f14921dec307815d080a1cfc27a90011ea9057620a84051c460f7c67941419d0e05040ae859b079629644bb81891b3105760a083cb14da0f2c52c843111aa23640e485f10b3614dc1d486050a8e1c6c38e877314e21ccc1f18cfb1492064c5a487bf1af2209440287530a92057403f4cfb87961dcc67d839513e533ee5388a590d360c0c591454794b210c42d9872b094e33ec2a38773089a2084538803f009230441f181c5030a07aa0a0ce871b0617c420a83cb14da25dc0b181c9031206c43d087a3074e30443d781e91cba07940728949017e14b404c81409b07360c743c3cb14d138e658381489b07166c29b85b5094e181471c8de70e3e07246c18a490e6a0f6c0c98d6f1ca61eec4088e1f100a1d2c1b484550d2e095413889f301360a3c5ce848c9b070e544f9877314e20f8c6c18b150fde39da6c1c5b50a56188c2e780e51b0603bc5314e398b3638e41e58a491ade1cd47ab4e39872a0f2c53689f31c721dcc5384e3987c60c0c71c4e3b89ea38ea740c6eb1c3539a630281d30eaa1d9443f8747092a2afa733c3e31c71151e2cd85f10a8d397e2ba8d949c731ccc43d85671b29379e6f38a6c81bb0b0c06e4e2981d20fdc58a4e238ef61be470dc73f080a3d526fdc669089537c622e851710d5379e38f8adc9ba7166c7b54dc58e6637ac58a8c0d0ed12076075881d1a2936d61f18dad860e03a420c8b150fdd36566da87489aab13dc6c84d2b9b4a179a68ac501092a3b9a42ec5ab10b9144e2d8845d0a261222683c189164d32ae11e83a48eff10ac3bf4c7b90d601142444c3f8b5640145c1482d8a2611742d8882d165130ce3f98418971b16a439983e31719303607286d91b0d2fe628d8ed697c71a9c3814bcb8a3630525e4c4950e8d1f8e5498a250e6a0c0c12b87e285b30f0416c83be964f0c1c59349a7982237ac4d34bc78a2e2ed25e2c7db08692f0e23280688b93125440b85c90ad236b25e0c6350c861ca25dfc07703692ef63168f6097731bfc0a44bb78c6619043944bb38d26098a5d8c63b0c821d0c5844baf8b36399a277c4ef0df213a25d6c0ad17512a561f88a949753015c07f497b812e25ea5d0cdeb0ed12e760258f3e97330d4c5c9c04704a12e3e3df83f506c92e363a48869182237ac7878eb2971718bc318875e9713373449f4b878e261d0a5c2c25d04be01943494b838b56217474187069703069c2c94625817a0a72230c4610c492dfe114822d05952dee11e82d4890312047144b7782aa0d2c1984b7582aa0ef25b9c66b04a12dc6386875e96df18bc31e872896db015c04e49fd8e6a1ccc4fe43838c5e18f4393438187060e042c94563892a13d437085630ed12da637080ed1fdd2d9e230848e96bf16b44b84b5b89ea252a5aac66b04a52d4e07b814681bb02c406e4b4f81e63d2233ac73307ee19d25a6c293077d2d2e33782508d031bfc0a243198cce1c9a03fc36506d20c64340807e96931eec6f34b1d8e662c7242ac60908ba189222dc45b10a92d16541807312992d062b484d4967f0fb432c4b3d848e0b5259dc18d1c352ce62d08615107e204470b8f22966f11744354b358cde1ca2598cdeb1cbd2cb638f854a8ceb19d43b24b1d831239a253cca790aea2c72595c009001603fa594c5b10a26377a593c0e907be36cc0f74b2387c621ec2b38db6964310647408364963706243998b1b163330446f58b18942308f40c687351022387c5088ea906ca056438c831106b52c7e67586211aa92c762f88df0963716a443487a10e920d140d8487b8e660f8c20c8e530fde171c43d4b1987c6269e77985c71d650f5e1eb8eb1134d2c566088deb03da171c7794b118b521d2a587cd17054e34fa540c7350e662a02586ca550e3e2b0a584c42b0a7a164a583c0cb01a2008a582c5af02da3b2a581c32115e52bf663d8545187d2bde31786370d512bce0cb815695df066c0344aeb8afa3a1a4a1c46100d124ee04b8943127521ae24784890cc6378a404c057007202823a6c52b0c451d1e29b85f1100d01fe3c3862a80fb166c38f8fc30e92056443581c51b36163c404400180fa000403f45658e8e15943a64ae98ed239247f748ab915622bc0114ae78336021c0e24ae58e7e1ce41984a8b8b62144c3114a798b5205947e14a278ba6188a50fc57d0c45286e3018deb105617047794a198a36)))) (q (q (ReplayFast.packedGroup 6 0x396a79dc8171822171c2e18f3a9faf11142ad4e518c12126c28790551b021b3c3658e3090a70fdc55547fd8d3a10943fe88528f7b127414d41d383a63942285c49b0a163d4a2dcc7bd1822206c41d85b909a93f4e30490551c6134ae8298d2a9f9b143c24d90550c1211747848e310d9e10ec6c04e318c8e36947184f8f892a03ac79d4f858936143c7c74e5181d23e12400c49b100134ce2318836985b1c7c73e8e510ac909ae6168d2304d634ca6c9c5ef1b2624e27e2c4630b253f0e3098fc51075126624c8d6c9f831a6c3a545638bda158a7dec3c9146939c639a8e709ec3065c0b581c4815f02bc07045619c0615842d68dcc9ebb19a46f14ac189ea2b020aac1551e93011c0c042bf857e33a279fc6190e053cc62ad8e831c053a963998ea50e9616ec7ae4ea58e663a92787c04704950c560b583149d1f04fc0a48517021101362da8173009939a6117822b071137de6b78df7106538e638c885c9c1b07240b08fce9ba720ec41947b9839207b2302c0e51b111526117822d077107c62918f0e83d306242a4407d810601f453f819303d22b0c706898b1ba62b1c298877315920fd40e4860515663a3c5068095028e03940f887b91b3639f41cd8a548c0b020c03e8a7f1c1a262c6e98ac70b661dcc56483f50a62188c0f48ac320ba2adc2f887351202240c0f380970c0a2c3471c81711be239a454d834b1e7d38e604b81c5032e38e2747c7351ccf3d840c74dd3810601f453f81e91f4a2b0a03ec08303d238344c58e670b660e545068ac320ba2adc2f885310ee62b24399807d156610c434d8dd3071e2c3203ec5f1012e0e3c03e8a549ccf020c706898b03d22b0c5638d6d107a366c73e838f14a907a671a8083158e17bc2d08615107630440e48e8f010638344c585ef0b42185441f8811107a1ebc41d8c11039216bc0ce8395141a3d24559869b0e9615d439981e903d62b241e98e671e613d2604b81c502b23d2449c4f619ec221a27d1c6d305a93ace304849b20a641546d285e71dae0dda3cac3f703d9181604b852d0b3614dc2d9860503261cd43ca87490d2e3aca7b0ce4d1ce13d2605f897a9d67374c434842f105611542444e95960a008a738c19307e239c271cc52f012e2b9c71c8e889c4319a43338e008fcb064c1f887e51c7938360418e0d158e1dcc0418ac90e66020c7068ac71e9238842d58ac30a6e147c55985a9031218140e485f302c60fdc4d38eb30f4220843dd8e95035d3d56020817a9e93020c7068ac7156e06242988c151586058c72285f503921e843d18c110f5e07a40f280e5017e05127a1c5a90e6a3d92706c0830392389441d8c111d1e020c7498e0d1e630fac54d4e8f9c7a29fa706c1c90312389441d8c1103d237ac74983d301063834733c7590e7e1dc437580ef157d383633a8ac89b8b21440a24d8789ea03bc7f74d15887e122a58cc73f080a2c62677c4951e612c666fc8f54960709e46644a11888a13123c3c7231e291d3602b8022846f14bc244418f8b4a3d0a041c415046e1d841f187870106079c2098ce28107020c3a6839b031d218e37d82cc8e9b3e8c3c3818f046e0f8c3998083082a1fdc0e483cd03d61eec3de87c11036221c3b48863182a16ac2fb8e351ede1d345088519160624c44c78d1513252c0e70b8c19185e2d12431c7f7039207ac3dd8e1f1e92218c706897c90c716a47b047f78312064c4be4787831e0e34041462b819210c442744cf878a253a1ebc95d12ae10c44ac418f831e08dc1f1873307ae27ec0c987bf06d221ec6b587c1110e0b8c3b443d79f46063c11b83e30e660c0c20c887b16461fbc0c9869b1bd62a0c3b48dc50dc22a2218ac1db1605063e431823707c61ccc041841907ae21ec7338b230fde1fdc2b38189031e19346f58b151bfe3bcc3b485bb0ea61d4430a838f0cee1b64072835d066e26644b78981113a228434d831b0c56263c3c3852b1b0e0c5467784cf1325218e041838f1f4608dc43181890b522e3472c8b190e321e8474781591c8a21745104fa3846e1d847bdc4150ef53d1e7a384c494232a144c88a111471218e181896e846f08dc04181c910c61dcc54b8fdb07b6064c6b78f67079a1eec52188111c3e0da47bd8fa3073628a27d1c271061a3a744b0859b1c6a2b7a7bdca9707b610544cd8a11060628a27b5c4bf1e9d3d9e1ed81931ca53d860e48eb31f9e058c3dd8a11151d3d264ba8a311fd228fa431c083071e072411b83df0ee6266c0c485a91d663f3c3dd81631c2e2b7c60c85ab0bee38d43a6896100e62b3a417c52718291f8e4178862846f08dc7a48a9303260f6c0418d6f079a1eec5208f6107361f8a7b0ca9303260f6c20a899914221f8a7a4c2371e913d6e1e28aa89e93020c1c7899903920f7c0c48e5306060e345124237846e20cc41d8c1103920f7c0f680e51ade3d246f7830301de03a44fd8a89129a147404a81469e9320cc41d8c111ade3d244be4237846e0e3c0414237846e3d244cd42378e7e20cc41d8c1103923d241e28981080a3d5437583df046e264a7abc529098d3d2e1838126825314140944f4987be3a4a79fc4131ca93cce39187169e43018407f4861a00a036a026c44110fa40144de804c828313cc7a54083810610543bd8141079629742fc8f2110c225da790c3cb028229740418f6f14d229c4789c1891632) (q (ReplayFast.packedGroup 6 0x427e5b28b3110752e865d08e24994b208440b8140840338cc20387590b2232941004e7f9cfe06b251ec0c90f661e5c51e509d8072027c81cc01301b53eae2f9816303c93c0681c8f00909b1fb43d785ef109a3c6c72e8653086a072c0e68faaa13717d40648d54a1330664103899e99ef11ac218850118a63d3c67b509781d21e52848d0910c2d40f63d987ac9ec70f7c7b1412980e604a2619c0e5024121ee0c4887a9727385c619466f8cde2e4a682c1d90eb2101c1df427984f23414139826a84f308c413c826a9f7b1ccc3b44e4b87c21b843998e4a9f1f00b40134f778bf610e4261484d81923ddc4264f679fb20b2c51a47fb8ff61852782c15910b93be60e48f669ce339c44dd4ee3845e08b41e14ee18be22eba747c19903f93a367a2828e817302e40814e718e3e27823e3c60b0f8d0aa66648cdb05523132723c59d039205a47e74df181f2411a043c08701262d3601183771699378e3728f529b27081c75f41b9838606e42c94d298332082c4cf47638dc203b478287629a3b1e3c4594ccb8c5a3be2660c69b09f2238a65acee30c8d32c62868b2c994b26843b84b8f871a2e3a130c06704c131663678646970717dc43e8b829817033c06b8022978b13d44a58e7310752e3e83e873f20ca0e225b9c3c51f792d4e3448dba8bb314f429f85db0bba176232bc66308a11096255847508490d1e32b8033068e08ea582c3ab0762337a266c6d3098d098e266826300ca164a1a3c7cb0a8a2f1211dc34704752bbe009800b014109a65778ca9194a09a46534aef95de078c6234aef83c631341348c4895cf2b9c1a0834306723302573cae706760d1468e4ae799620cf465a4a878222313250cc3c51465270e81e82c1055a316249dc70b0e260d6a11cc65b068e00cc11c48d19d46415c24448cf834a41f42f282049193084c0238e889167169c72348a58b6a1dfc01180870911218e0ea81fc8f67205c60881c91f1d146e28d8a188a2f066c10380f503f9013604b85b50bf610e48058523009a12240b6877f019a3baa11bc737171d07c600a80190205032e0058516808f032c3db8213046e24ec023819b032e2c1c4bd40478426025c2da81c503e2034402382d5012e16d410981c503e2002402380d100160b2c35a8213012e3a3c4d1829c8a2f02dc5b941f184260e6404b81f10b6a07140658181003200546f88e8d083a270c08442378196084c04b81f10b6a18d4007801f1bc60e6411b8181038908de04b85b50b1e08da065c51704263a3404b80cb073a07c41cc83930f66218c45288c91166232e0e488b78e6a1f92431c643045218d4117872919951ece07c89a307260e643d988cb1192233c468877507ca1cd42b188de8f67268c1e388f68a2f084c04b80cb1dea08ac114839d116e1f24116886281971f641098097213202fc5828b0715ce056457780d101961dfc5a9893904263bd404b81f115a6072404b82130a2e0e4c5738159017e3bd42fa81e50f5a1ecc60888151c7a025c2da8a871b2210bc11b48e38b42238a5a9caef012e084c5829099160e2b9c1ce839302b202fc77a84f1028e03945a985a11b252d4e5498a2503260fc47388ee10fcd2bbe04b8213160a426458385170b6a2b9c0ba80d101961dfc1ce909707263bd429d81f115de2d4c4f289df09ea27725a9c0970a5e3a3403089c7135a095c60545178a2e2d4a49cc5ef12721ebc41e861695df183407a8b8515dd0f461e88b849817302c68282751a514266109897aa12f1e141288665091942562d08eda9b63083c6d85093a0ea42468178124a11f00f4846c66504a10bee1d882fa97270d645c9508b816e0a72844ce6310b9421e02b809f18bf002c0814c5b98be316a824c0750a02013a1afc35f2092068c102455d8b5e157283dc8171bd641ea71cc1591c71421627384eb08ca03fa841c3551695317e15782bd057631da62dcc5f056e0b0462d4c5f9a2e0ad462f4f6d8d263db2840c73706d141fe35e8298a0eb17b428186169ce718042f68f5089af125427b80ed09ae39cc73d415382a605e2768c20b03323b4483a5027a04e0e82403c521087a130c26286fb0072122a268c56909a2201a83ec73f0ee141ee26c84d70ae23c4283cc32706de008c11f828e943303e450c820f0b9e174c27490778b1e07f2724c7691c92136a2c5c6e107c20c1c2c5476b907637ac42387f91c9a1ccc0c683dd06d21da4171841883df07bc0f685730aea17142e384db1c921daa83ac1990416080a839c3b3183d41c635a8850a0df058c7e7506d8bde21227cac5ef0c290c361868f9487470e8c1d04a19841e2862271c5e309c53d0639d8f4094271664509480982562022573c5b515cd189635f86249f3f14ec7cf48e1803e2382791c5a91e4540460cf90109b3316746cc447b89e611ea835ce29107535e60c98d789e4302dc79047e98a0a1fa2834c7010df6131a499cc111bd61d9c3b485c712652dce1688b730595419e41d8616899710b421484caa0c730ec08c8c9c9af31cdc6bc45eb8b4217aa830c68b0e8540b6351902c81bb010c06e503187be39b2816c69f0c8d3e5e29e8f96a01f1bac7cd50098da613225d0cba110752cb624d84ea8bd717ac596500788320c1c4a4430b86160c344f550018a421c0a7f0c6a7090d3e6e24d8f9a9a5714ec304849b0a1e41546954e5b8c12) (ReplayFast.packedGroup 6 0xc2c4ba83370f4a00a44f5447d861625d40c68a3f0a6e06c40c38a4088b3231c4618ec107f6251c87841b18166146c2968a3b08ae18040d840b3861625d422c8a410b4617fc4a2818d118a230439a8a5f146e11f451f82270b5a28e42f686110a062cec41d883d11c602cc6c181590fda01bc03687190abe10bc064909b02b612cc2df84970f1620aa23ec30b12ea11647f68a4088db2e7414741b1861625d42d48735031a15dc415878f10d239140d88ea91c7228fa22cc9450ef228d4185897508da22042d48735031a116449c864908fa15dc68e8a3688fb11b44098881061625d42d48735031a16c4295847d0f4224e4415447d861625d42d4818d140639140da89eb147e01ac4b886a7044e43dc245446d861625d40c68e171166391451b8a3f0b6217dc6174459928a0c2c4ba85a9031a115422c88811c2e22cc50181b5146e27ac0358f5e88b3115419b89450ef228d4185897508b228dc236806b00e23d7c4f5446d866e25143bc8a3508b228dc29585b108aa0c2c4ba85a9031a23144608c1913fe28043d186970c9a19ec6cd8487085e11f222cc30b12ea16a40c688c5118222cc03984590f4627fc5008d9b0d3211b423ec47d1bd216ec3a887531dba1f8e3f18720927317046f4847c8c93180c23ec77314850c2e23e89b321d219244a2830706163a445208d6d108e1fe48778ea7146111f650c8fa5061719244a28e9114820c2c4d989391472140c83a883b08fa1ecc51d447d927228e47488a410c92251418589b320ea20ec23e8a431e1a28668778a3088fb19244a2830b13663a445208939147241d441d8c11147e16bc23e8a3708ba14ec3e390e4927328fc23e8a37201605d45168939078e28ca49cc30b136628fc23e8a371d222904805816d02e605642fd8439118e230c50c8eeb1271286632489451d22290446388c309e213f44528a3b03ba3942185cf13146a0c2c50c4eeb817e148477588a4861728d47488a410c92251451f85ef033211f451b90ed073605d4185900b1bde28e41e9850301923c0c072909088fb19244a28e9114821fa47488a410c92251423e89eb21ea28c41ce90a3146943de51d842f213628e287ac47d072a27aa23ece91148219244a2883f10162044282859f00ea1a6c23e85711f8143ce0ba855ea1e328cc7508a42a1df0e4c1c790ed946a43ae1e58a2c8c93192451a90eb072628c2875ce91148243ac51b859f0c9228d47ca883f1022063c1ce89eaa1d7192451a83931462230c8758a3f009a2322875d0eb13663e967488fa5148143ae32490e9946a3c4e4d18a3307320f1c5164e919e2643a451687791d22082c1cd89b3128a28d41858ef9071e28c2874c77921cf0f2c51a4e918ef228d41e58e90a0d716cc1058f689e2719247894e918ef228d43248a2d0ef228d42d98f691472251406480df189a0e6c1854d1f8b4241ac7ca43fd92ea26cc52090e321ce290c68f8a2d1d220ff410e4e91948201f41fece9307fa0fc451843fd87fa3a42873cedf12e943963578a30a1c726cc4ba90e3146a06245938944a1c725144d98779148225d42d4818901d23b6a789c7791469347e53a89748c9328643248d931366105468f90bd1481192620a8a431a3e1ccc520821520ba14b485e8a391366146c84c8eb7147603941e98457092a19247244ee18ee62902499c2e91265347e68f8207136637dc51883cb071e28b268fc833107637ac20a807d1366066450c8d931862267c52183d301f219247de4c49882a2dca51ec1930f7e4202296c7790a5919fe27b8a3c8a5b28dc33f852d010628d2296c51f0a5a037c51a85b30c0e14ac31185cd079628644a289b3147228b475c80c907362e145188d1f189114b628f852d1d11258e0cc840d03fd19fe51b87790a3e28d42958773182a19fc4b18a4313663c4c51f49638106258a33fc975148616a439983c51182231451f8a3302c6379451883dd031a3cd43d08e170f1e39346f58a1b0fe621cc1b487650ed219fc20c8b1104e21d4c4068ee11471203638e871b101940f60e4903d1cb943861ef906e9fab032461a4f6d937a3f526e3cdc71ed90eee1dd83c2a1bf02b484250dd831a212a793c03b1e4d436e0568d669f8717bc7e150d98a46132286bc43108f512461ba8490a0df07242ce906ea1ab168c36e50d38b463a2e0c68e8a9a5717ec69548c98a5e23226d0c25f062e097431d80091b41077e00e802103be3e5a7a9c5151ea5434631c86a896af140c762416582ca17aa420c3f7219d049e2d18071060a13f407681270f2e1e6c40b884116ad433e0e48fce9fd325d451889b31fd228fa652c6e11949433618386e109ad04168428104890312fc24050cb89d21bb2864c5af1c01431e15690c68efb00d43be50c7856e336a861c09f05f3004c06c414b82960be2152d0bf218e430a150c2a518960a8462342a585620a9466350c7856a43161518c4aa18742fc66d82ab1899430631e86d6a17f0a7c06f50bd842a01f285dc3df1f9d42e61078de4a16f05d442e50b5831a30ba859c3e3126532c665886d90ed142c60308102994b329450950af9072179441450ad8442087c0cc8f029fd30f6c7f450ab80e613ec09150a99da6164a853c45709f61362186d02f061942963708457092a3922788d04f0dc220ec40b8deb1e22134a851c3d9060e37ba850c21d00f9))) (q (q (ReplayFast.packedGroup 6 0x17a62d0891b0fd624b4489883b0dc241ea1a5ce270b0237941fd842905df0084432885a8267246c32282ef07f608347e88e270b0204cc34b85a1085210ac297848902561dd4834892d0e661d2c4388dff16b62452099c4290856121c099848c85df228c1a587190c8a168448d842905de1aac2d685591c0217a43628613107e204470b87448d8b13f427a888e8d5719144518e25107e385c17786ab12490d2e322891b0d8a16b442d885f0bde0d2c44582ef09fa225c39a8d82869716b42f7885b07f608346f2834b112e0d5c39a900b1b0613d444d485f8b5a0fec214802110be3794432c34b06ae156c3ff8e54869710a42af8e010696395242fc5ad0b4210a410682ef10ca0d5c42f855a90cb16b42d084291c02217e2f48615107e204475488ee90b710a4008802102f22edc2af46c58c8a228c362820d0e420bbc42d46c58b423794362885b9b92239a390c5a10d8b058c4ca44d9915e1364322c1af11f517f637083e10ed1136626c8eb48b9342b47e844d98eb221342f485a10c2a20ec40b860f0c1a17240d28e6110521cfc32280e50db22c242fe85ad09b117262e486c50eb221342f485a10c2a20fc70b88111076205c21489250e421d164778ea910ea33c2390c759109a17ec20381d90afe16042d68e09040a1b6407284d88d8b1d6442685e90b42185441f8e170c1e150c2fe86450b921aae79a88ee8c8b10a4322801d002e39846df84cd0205172645185b9880e076400e80170332364c46e456d9216239479a889889b3246c3f58fef09b2115c483456b866239522b4d0c719d114e683d9066884703bc3ca436786220d9a177c01d002e074e0818e60835f28b449481d31386246c2dc88a31c4a0bbc48a84f5035d0bbe21484cd0792231a0d7c5ef107a1ebc1e3883f10221fb441d81cf0b4218042118495111206bc6c884b5079219541778bc50b9215ac29c86ab0c961b143a2885b10ca3eac39041af9076073c0d78e7305df1dd442f41af8b4202fc24a883f1c2e20ec40b856d0ad215ac26a80e503c606bc035813f02860834297877505dd16e644989c30b7219663ba892c8b7317bc48d84fd12e90bbe0e785a105de22c4487845709f20fac07785b903d90bbe2f78dd91e22229a0e9c9c30726270c3ba81d30e6a1ccc47841d39236074c3ec89c305de17bc3ba890d09f225c449643e98eaa0fa432c42ef945a24a20e9ca2d1252246c44982ef09fa16842f78613107630440e988ae85df224c4e187751182270c10483a9123618fc00e863b002e0ffc0768265053a040c3768c8919160bbc64848c19182270a4dfc401137d28b63bc89c2936734ec1578d0a9227252c7c88912922310a4008842b002e16c4488852b1365286611e828e940316d43e349ff831a3d0a471c429002210b400e88e293870f1448144cd8a52035426647dd8bf61f724d9c09d091126ae29086d31eed25d639989718eaa168459f49478a62083c60a49458e0e26ac49f49398c1e0872467c409119d238e2fc85250986238c2624911885210ac2d8852b1fc1238e36980d891bb040c10248c5960a33b2446c4f91119230e48889c29183007400b82090332040c10148b381d63f5242fc7551259213e10e8082909b18340ec8f96905f1ccc84f48158b5e43ca409c73316611e3e1fb8e468f170a2c847477d81a61dae047814885e30bc469d461b8da2186a324c64d08ee1df22dfc1fb175115de14390828ac705d4805452d8012317a24bc815096511f60e785a70862032422cc163109d11062f787551de637b45b243fd807a028a0a7d04f08ae053a1f3c73707e6158a1aec1fd0bc6381a185c883103605020d8c18d0361085e18381b180e6169c5c981b48167123c245843d0efd02a60598a3501521102059c1b1148602cc518830b12ea085c4d98b1b1cb228b41c689ea842f02a452080b3146231245198de5041e25140ec8e61080606c452187330b1628ec07d8fb3063643aa0d8cee101530c2c4ba80a913663a4c0d883eb146506c618580a90c1e0ff2054c30b0c1e02cc51881b1146637942018e6103b202a411080f1042e0c6c7d94217a1da02a60598a31036228cc6f2830b12ea389441f8811107a17bc2d188c511821054783820d015228b44a285431f5e05840c5885f0ff61c64039806f146e156451c8503109906c618589751c4a20ec6f581b11efe290a0d8c775078a28d2059c30b12ea06c452080b307ce26ca0d8c217016626cc0d8877900f9085e05989b3061625d40c6835d0362116410b8a351fd235bc2d585f7185e1eea22cc0b313660c2c4ba8a4107cf0ff41f38a32836302cc18590e2816702cc51690e7036211063bc8a4083630c2c4ba80b31ff228b2059c30b12ea02cc0d8820f041a290451a83c5146607642208a430eb2101c23e873508b111f605981b1041a0f6451a44599c4a20ec726818d1c260d92220c30b12ea1dac71241b181660c2c4ba818d118e230c0d88ec107a611045208e251076211c7268deb0ff2116451a83c5083228cc2038a430e6e2e841719080888302cc71a847c836311f40598177088229040d885f7105e3bd461f8ed5168511061858975088228d40c685a31c4a20ec41f88471c9a204470b87f9036a01ac1ec8419060627ac39a89d1048638ba220c47d0ef229040bb830b12ea17bc24b8a370b5a110446e855e892f) (ReplayFast.packedGroup 6 0xe43a68f29045611ac0188b7880a304ac1654037807e3d72018c65104da2302015c02f00562d1a017c00100762262015c02f00020a340158b9f090a22d4052402b805e00ac000853b20a22e6c45982310a7e2e441658031165e045c4ae85450e4e2eaa018c001007200bc14688b516d900be0178231059622ca017c8af000100ae000865f005622bc4598231059d00ae3308bab0cbe2e94000853b20a22e6c32e8037051a22cc14f802b090a029457781bf168e08ec2a287cb0fb600c421b8b13094e3fca015c65f0c6a0004459823100562cbc3a682ce8057000429d90511736197c33085cd0bb6130c5d28b9f095625645d5828d11660a7c0888b1316b2070444b80a5168e11ac1a3400197222bc4015827504661f34418802f173e00045d382e316f20b9c5cb82e51746194409e400195e200bc5cf811f005609d411987cd10621f2c40f879315c614d40288ba30ca211e426d869d00f600042d1867b0cf2062c415883b1c490146578802f173e047c015827504661f2c3c9853b0d06014429e822b001e2de4029807b08d611d432b8b9a80a32bc40178b9f023e00ac13a82330f8a1f543e587930fb6112c459829f046214ec2c18579174a0b3c19f8b9b061e198c0228481082a114443581ab01aa08845ac402f95e200bc25e8ba30dee2bc401784bd17460a145d3402f95e209d4459823100a20b3c01786fd174501465788275005608cc3e5879300a22cbc0978ba30dee2e8c5d382e30a0d04be13a802b04661f2c3c98051165e1f3441886510b122e9c09788c116f100be459829f04622c4c16786f3005e2e9a25ec8b3046222c425e82ce88972bc45c888c708950a161718b79050a1a241748dbb165d112e015827504661f3441887cb103e1e4c3078ae30bb614d429d85cd173e136c5d1850908d611d45cd86630cae112c02286fb0991142608f802b04ea08cc3e5879300a201ec59780530a0f2de41428b5289b7047c13a802b0ca211e4028869d0a0e01ec00085090cee19ec33c85a9092a062c402881909b512f629d846b08ee2e6c25e8dfa827b19dc09e423391660a7c62e82330cb6194419b8bab0e5a2e8a463c62116b122c629d88b08e5b14fc29d872c918319f434e48b583822d62459cb91055e02a229ec53f0a7a197c7be48b188d611dc23c8b9b1ed62e7a028c051022601ea240c53b008a195c240846b173e047c00048af826e2d62453c1e3168d226e2ed853b0b9a3d1c226489991322d623a6c0390a7a1504056874c913314ec2a081bb02f5225e29d85411ea922562fd84c8911f223c16082ad18c9223e63b82ab1a7d22366e6866f1c01222e304858309c2179a444c0b701fd21d62808c2890e32acc2188ac290cb005400c80fe8f0329a42188a588e5b198439643b5876e0ed22b7c73b0f010aa657e8c7085430a8415444dd83b23de2097c0ad025e137485844d18ade1342065c0ad0195217e2d08ea4909b16a467845bf816e16fa3bec1e71271148e291877c906b17b45ab459d8b3a3b72212c5ab17050cfe32a842482970cfc0a547eb80d63e3a3ebc12b17591d162508de285cb0a1417244e38bb6138a2bbc03d0aed15ee164857a8d8b1f5c03c46ab860e0c0451a45739b7618dc428407f8ae601fa32cc733143519162d28fc0846f064c11b463b81aa3e8a309c0991b1517a62fb8c3e8b730704147456d8a06424a186c30d1069151e0cc90451d810ae63ad8f4085670acc15c8c46886717ec7eb434b8b6a024c0e242ef98c231e417b8c3882cf38cc2c88e0882670fec07c8fd081d713d424a8b41178903162f980c502ce079203cc91b00f2072409980eb106620ec6088903020303bc2a340eb80f204cc0e480eb0202240c45182ef21c22492177c8a30b5210a43838159217504060f3884f11fd03ae494891b00f204cc0f3801d002e42f408090bd112642f447180eb0022007406d82ef122a13dc064862118750bbe008801d01b6224c459891482671dd43bc8079123624a4099892c8423108c6bb85fc826716840e48f951076304421140798c8a01e4457801d002e04cc6f2834b1cc104ce09981af8ef2240a099c91b115e04cc177858104221dcc48d8429002218fc32080210c7618cc37681af0a623054393817b125a1b8467c8cff195e151449241af923610a448881af0e0e24fc1ab885a835f10cc1e9898d035d13663838357127d084610781f9042210cc3ac861d109910ce4518011002e224c477892d07ba244404f8af912190bbe457801d002e0bbc2038e331e060d2e10781028423084448142ef915e18345d8861f115e18345d885ab0b621654099891b1ae60f4c0d7c601114624944778fdb121a24b429b818d0dc2115c40288811f7904ce457860d0332191409980790b663ae45d8407980f224a2099c8af0b72191203cc8af09b206bc03c89a311f501e60d7807902661ccc1774133835e01e448d813311ea17bc78882ef8eea23f20e9c735031a20aa03cc1330b42246c00e8017069608340e982ef086620fc70b81031cc215b403c865885df13f444641d38696083400e801703a60d2c10683fb0852007400b81031e06160417743599c020d642ad434b87f6007400b8fd1020637941a583a30266005c00883fb072e028c319863b0d523f44072834b1bca0994713818508521dd42f484cd049e1f2445a81871129)) (q (ReplayFast.packedGroup 6 0x71231ac5f91cb502e603185830bce222c05c4281878a2402101ccf314a9062e28e80f91166080c31a828111c61bcc47a86ef0e523f7437880f90a3a050c4598f9b201a13ac4d284a101a21b5c318818b0cce0dd41988ae68e532f0439446ef8a3a03e4459828111c623d431a820d0406146c47e88d3117e04dc52d86970dde403447283d310be237a45fc22d1fb20b2c45f48fd840618d410683a111c603e428e88b31fba0a0447a88fd06ea1bc480648fd8df60a3a47ac2291f8e3f740a146f382f21bcc020814291cf1ba469948e38406238c31a42818c6a080c14088e3841a0e9a321cc5b051b0b5405442818c860a3431a820d050208a41168895059a439c45f428181f214740a186430d4a22cc471828111ce3e0a472c0f911e9238e07c851d028618d4106820311ca238c47ac6eb119e0e82472c29f112a3e2460484ea91c7190c07c88b30a3a050c34b8635041a146c47180d10dea2692471ca35079628ac51783e110bd1ca6117822915cd190e31a851d0e061bac10688e48c6b03e428e88f5040603e4459851d11c605e431a86430e5208a41178ae711ad080e07c851b040e066441b8203083a23ee375877a91eb051c01c814491e322cc7ee814691cf03e40a180d1160e40445e148e58a361dea3fdc5a30ff520de07c851d09d620dc2f1907691c703e40119011142e3b5a46ec5d30781231e12b8360915f26cc15388ae918b1c2c3a1467d8c6243420efc0791166182407c81de8af715ec1cb8fc680a7014c33e8ffa91830a9c60748b58afa15fc34a47cb8782178c3e58376916710b43e548b198e20aac69c48af93660a8c68948a7914e0a9c1578cda914f33241518cc6913310ac21684e700f1225644a889905460adc68748999a2e0ab46844895855e0af4587488f86460e8a197c321065d20c6273881f9dee3e24274481d9f5a093a40cc6a10c8d1f6e2d48e0c8fab34041518d028f9b0abc1538d248f9710ac3a680788f8b18045e447938f2609c41378bd88f272f3c13d8c628f1b2f4c630827318e91dde44782a3056e0ad4635432b8c861cec011832b0e2d1d3628e84e8803f003c00f8180857f14bc74442b3a18e3382158c2bf056633441588c54857f332415f8c4c8e5b02ec0fe47279eda380237eccd30d511bde00c800d01b11bce0dd803b02f11b5601e824a8d93047c08990628d3b0d54126468d803240fa344c0fb1afd19ee1dc8feb077d19e631882508cc7231458283ad19b9198619187168a9705a42a5465b8da6133406a85290c760b446e586251129023e2d6808f0a5e408a32bc49b1d59194e18383d91641194614d8f89053207742f345899cc6402a2bbc93f1b46217226ec40709b914f605b81028a6b14d408b811f17b514d65f7811519190c9619287168a1317ec72d45078bc217447c6862289b71c9470144bf8b56405a25ec0091e4912460b48161131112360058efc890b2cd45c444539b8e0e22225c693071110de0de8ae6868f17942298347137e12321a3c491068e10dc24287590eee112a248c491068e1dd44ea44ab8cc61984700449188a610dc24683930eb20f1c53b83f10eb207241e38a770b423b3c608883b1f2912361a38437090b1d64240c3c71535114e242848108a610dc3ac816110ce06241e389cc890b120421b845302c21d642468777155212144f2448d890210dc2298161068e1d6454d89d5090b16a41f590ce8903114c21b834709021dd43b98ac689031d642f283c71536389441f8e1721aa29dc210883888a70d1c3ba898a88970f1c5544437868e1dd452a441b801a02821a3c3cb0eb233ca19fce4f03890cce3468468861f16ac40e42e58b5e2072142c199041607fa11dc0611c2908ce16582319fb202a20c5c66b200505fe12082cb059a1b5406d413d8a1a126c78e8ec2825f047457f403183820292017c23d015100ae0fd8131043100060008b6b00560d4c5c8813d174a0adc5a3800116d600ac2ef85dd06920d545ca83c11756062c1e2802f025e2d1c29d8ac302c622d44c5402f968e04bc09e8ba517220adc015800116d60d245ca85dd0bbe0f041aa8bab015208f40c5817f172e0924018822915e200bc5d183c5141a09bc5bc8689092217620c5c65300022dac29d814b154e1f842a2878d0d922e6c2538b9c82ff105c1d58a9a805f2bc45c8800116d61a5c13d88b1005e285209ec12f168e00c4015800116d6177c2ee853b059215ec2298b9b06920d54143828907822eac5788ba3005e151423b8b73153d04be5a3802b00022dac2ef85dd0a760d241cc8b9507822d6420d8b9707562a9c028c163130100ce0988b6c80632c4c453800116d60d4c015c5410a7e17742ef802b07820cc41b683be805714fc2a08333172a00045b5853b00560cf4018402b8a7e15041998b9500662c4c015800116d6010c028807b85124232028caf100022dac5d188b114b200be29d85830af2123424784bf173900ae017800116d614ec143857700561e145d58b4717361514534402f80022dac143802e806700045b588a70a7615047a44031a0822eaa017c00116d60cec19e8b470cde2eaa015c03d0a7615041a981bf02fd0006000802f168d00065ac8001038200ac59788b304622e441658039026e0b845bc8283027500ae019802b17460004459823100a22d640e08b9104ee08cc3e688310596) (ReplayFast.packedGroup 6 0xa46727802302e2199a0cac8630315064644189ac81cf0f1455540c5885e1c22060c883128102ae12b83dd0e6e0cdc1d488830fde1fc47268deb0f5e212c1b08de90322065418885c70b861d3c3a880c51c6e1f7c3c483c101ce030414880aa923f25344ad87370bf9238e4718a96923b03e484c47978e6e3e2a3c0c5c71cb9061e0c281868e5f41ec3cb4693898e132421d8f18896717cc2a180c90f0212ca09ec5f902791436286872e84c3164c349826092370f74487cb931e6924361d982d291cb103476047c5a0b61f1443f41078e6e180c6b58193020d238e56a899b159e06346cc48bf8dd639ba315c5990c55226e1e680a891070f6473648238812208a43dc50d1d85208e0d2889b1cc1206e2f98e45104616723f1c40703b20f0a3c8c1a3128509ce66a8ce704e62fba396c03915de036a382cc1f07f21cb2236cd9f08d91b6e1e289cc8ca70f2c4a444af8bbe07f2223c3c5130110d61e589ba84b30f2c53641b1879625da0afcf7101fa008a029c99700a6001c0af821d100622fc4f0415f9006014c3b9815f151e2b7c1e589e114d239641c68a2082bf0f6439a8adf13c221ec7c582e31479014e0298996828302647af8d9f051d014e38281411006014c003815f03620404419883b102e2a3c6f28e611c36039436c8ff111c62b5a0d8c70503b20504203880300a61834003891d151a06946f28e611c46386c4eb8221025a1bc40be8a671bce1cac0b08cc3198a311415c84af088e2b420afc3d9031a1cd456e8833086a20ea0a0c8030e0a014c003877a80a71dcc029895d02820c1c2d484190fde1fcc6f5881115be247c49183cb1b6e3ef47798f810297193436d86df0ea21f8a0a0c3e115bd030e18385a907b2063439a81b10832194c6ca87ef0fe639344088e1706d22c446788e8b04b219343c8814a80a7042c28d90b91f7e030c5688a8f0b520f640c68adf15ae1b8472585fd1102220c4088e171c3e206c3a48cf11382420442581410c9a057c02940c3a1723efc28d820f0a3e3da42c08d73133e0f4c0728a8f0b52063456f8ad71596180c37085fd08ae392406188808f6f149480447058f6e200a32cc6010b523f8c27d84570f42205c80f81d286cb389441f8e17102220ec6f58e4d0e6616a41f9818d1b9243544e8884d1de60d9432c87050c9a056c3a9807e91c703e41104803800e2b0a3c8c7910fc116de2db8a988c43188438147b7878a2a9a034c0f500d11b0620385c88cab137418888e2886b393447241cd89421b02003c1cd000e10d44d189e08adb09ec74e41cd92362b4400381cd0caa25741c99075107630443ba856c8cab001c48d8ad1039a0e4c4648acb0b3e13fc7e18a8e8adb2b7c6b58a8e896b29941664435954e1edc0e6c77915b9001e3bc80068397117c376406f801240e2036c0c90ad9001e4cb8add124a001c4b885a31c4a20ec41f8e4d151e385c408890f1219001e4cb891b124a25c41c58ad11bca08344ae80c91cc203942fa8add0a0641d42d1883d108e1fb43ce812300de01cc036891f124629a40b0846f1e3617140e581cd096a001c32a8803086925c64cb877512e22b724cac5e10bc60ef24b8c9e11dbe2b7a49cce8b1f3a4372492caa70f6e2b7241bc6eb106d246e3bc84a702022b7248ac52901aa081c0a481bf0da614a426682071b8224540a4814520a20fe438149159b960b3a488c039013d040608085b70f6f1dd47328ade8b6f0f1456142ff840e3792080caa70b6e2b443db810105fd23f63658c5891bf035c59e42ff85fe2b0c1c78e8685ff237c5618eb5151e0f648518def12ba0bfc1818d93136223f44d448df9586244475a8d9312ba428c46f41018f6e16dc568891515860e3c48d8e1b0dd620cc41d8c11039204041e58a60923720cc41d8c1103920f7c7b1810107961ee44ae8a6114d6039429490b30db22cb248ac9151bee2a3a48ace4314f9242e26687850c750d161a28f808f6f16dc1c987b6920f031c84847b793461edc4858e43120d1ede4d187b713c1244e2908be291eb372c31d47b78bde2a3c2d08dfc8b6f2a9c47a89970f6e183c56889130c1a06940ec8de51cc2100c11080f9026a04b42db877b11370c6c3ac8b8e8b6f01e4307872b05722b0c48a84478eb21cfc70d8ee30de237e47ab843b088e16dc6e8889b0b25244e307821d1226389441d8c1103d2278248ac915079629aa48ace25107637ac1f083cb1de22982489c5a313a6062476d807d01d22572488c3cb136d23d655387b711ea23fe2108de491eb265c47a877515bd23d676f89e08f6f23d44cb87b715a223fc54740cd819a3a621b1c363051d23fe5618e25108e1fe41ec83cd083202a4181830711fe28823dbcaa70f6e2a3a483c77515211ede4cb890712261eda291c5231d811ede3db83fb0a92389441f8e17102227444e0891521a6095c13d8910922b1dd4511490d95be1374188873513a239ac48649139c4a20ec726890e922325741068da119a9243e86e890d8f6e2882483c9971c4a20ec608890692171dd44f149079d7a278247fc95d11fb08f431d4133841a04ca47ac997151e389441f8e1721aa29a2472c36506221372471c3d906c9237e1e58a4491a7386486948bf80fa341c4ae46ef8de61bba446c3ff1d811ca61c283871b8d1bce6e683588ddf26f44468b4b0ac1199e2d9820b0332))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc2d582d5059a07960588860834302a406f82b08297012460a87730a3216ac7b483cb13862492024c1e50092082c31a81a1126e052c1c0838f12990f761e28a04842f0f1453b41098e8204220d0c217009207942fb855d0e32068210bc04903ca05d438385f70aba1c640a5820b060e0f8445688a9085e1ccc6ca84190b4a1fbc3f887f313b237ac3f6881108723bcc3b4856513ba16ec2e1875101920f3432584b683cb012431a865302960794024863507c6085c71487ee83cb01241058434829701240a585f70aba1c643b9820b13d218d44b081a187be2c9c18385671cbd052e3b98924819b1c3c1724049819a052c0248447044e1b6a024c0cd029601241078447078a079453b894f0b521ccc3b981a1060e365438c885d02b207841c68a0483cb03341078447078a030c4a7414b819a1dcc07340cd809207942198227019a0f744e38227115a22a439983370a860f8422587ef0fe637ac4088a2f0ed21d940a58d70889739b421fc38d135903362198049041e0334201831b03b20f841de874f1de6221c3fc84191cda0c1c1c68940819b083c219873303ca16a420a83dd11d62534477830707c2162c6ca841915121c643f787f1019a21746f587af150a05643c0876487bb10cc0f285f70b5642d43f9888100ab37a42e0873307ba1da420c818d0c0616a473685fd0dbe0b8c84087e71c9a1ea43cf8869138201545888d7108e2193422d44338ee6079421989e9087e2a5c0c481c900920f7c7298303071a28a221fc5f70b5642d43dd8d6e88671dcc2198a97041e25840f283a9018510ce3b9820f12c224b40f280490bee16ac730834d0e4a136c516893f02ee2b54751842f087e0324567847b1e5201cc280851917ad07963b9899b0e6607944b481c90422264c1f18049070225f41c6896f06060eee73b8b230fde1a6c8598b15181a263a1c0c3e30f2d07963b9899b07c2083c498830703b21ccc451889f113a22842c5841913261fbc3f887f31a5637ac3d787ed102226443b287690bea03242e385c30ea207941e681590e0e21742178719096e192c2b2434d83b217dc2d586070a760c6c0d284030a920eec193c75b0f0d012667d8773009206c44928435044f16a40e48b8d07c61c647828fce809301242fb85ab0ee6083c113871910ba123443081b1075224941e5894914ba0324061830707c229242018c6e844f083c3b981b10b5224947c088730ff20f8410bc3cb200d01260248cfa83430f841ea8aaa8213163439d8f0a8093105410b8219009210e4266889a8093105410b82190b56216c2fb88e1019a089c1a68049021217dc2d586070a76406425f82b91dce076c0d083ba821312342fb85ab11c2216c5de8b6f0aae133414d8326809312f424682190b56216c2fb88e1019a181c29d872902120e0449f84bf05723b9c02481db0342112c4d982530c6e334c14d83a7051e04dc11943818a4a17dc2d586070a762ef45b785571d9611a4266838105360f043e585e314710d362fb85ab11c2216c303853b0e0e2174187843308862ef45b7873b146e0d340d388791b5e018c7da80d51135089e20a8217043217dc3b9866d044e226c4ca87b6844f10542094217882a16ac42d85f711c20334107821720161b1c10b83cb0362089c5244217841e10542d5885b0bee238406682170806114c730421783b2083c20a85ab10b617dc47080cd0a4a19b410b8a3b0b4e12fa51dcecb0779085e1e983cb0362252452c8a49031a085a363c4030d8e3982066cd2b0bca076406682189473401426247b781aa1eda229c4530d8f12342d386c70205114e2fb86070e0e21742298443177a2dbc51b444b8a4a0354485863b050e050a1ddc3bb0e82112a193c32707720ca447e4a3783ba127c71843278a4a17dc2d58f57098640144ca832702f1114e2fb85ab0c0e14ec42e830f08661cec38781a708a528ce1ec8d94946307a44e64a2f90223edc71c8564934307643ac8e611342386a516c7251dcd0c2e370830b0bf908060ec820086430c844bc4797947a3be417187968c6b085471a452782ee10ca1a6c53b201610cc2348b80819b149c2fb853b093618d45fc81db019a28441bb433f8b5e05d42ae833f069a25e20e6c6e5052a0732515c6090e823f12511c4fd0dc214e2510c6e1132d229624f900b087214840b688a4867f06641038843067d172615c85510b250b5e1108759080e07642e481671c6628841af86eb0346335c29e82d719bd2066203875903b23b8c3628d0509ba0a4c14a832106463f742a6cee306c61a9440c44499c361bd437886eb1cc207643ac873f0c1614ec15c8b1904820a3c3398443087e11244d0854d128528862038ce2877736941dd8646943708545e54a17860627ca4f1c1730865275e55190cd1549270e52e90cd14c5169e0f88d7488f72b545678adb0bea032403985a708f526fe0368990936f0f1c53849b39b4a32d24cbc4f5132e3fc24d8c30700d926a61e58a488edf1da43708ad883171dbc0c549979e7a185a4b8c4e900f121be705886e928701e4306822b1da6371a492c3cb14e1248e0e787550f8923d6266851f11e9218e2fc87b683c301c473f8e76838f071c0f08c3304090a4618a909903b203d43138290909703d4148c2150332210c28d8079052111b604a86131afa1a9c23647dfa1720e823c4c6011ea1) (q (ReplayFast.packedGroup 6 0x3632024c3cb01ce015420a8125217a0f8c024805320de25dc05581410606057a0a0c055082a039c09290bd07c60124029906f0e6607241088993079625dc055814102bf0e344b7414187c60eea092c0e700aa0f8c0a0906f01560f2c0928931071e25220a0c04912ba04960738db500a902ae073805507c6012420a8125217a02aa092c0e700aa0f8c0928dad12990496073838100a902ae029906f070225f202ac055015608542d983cb0a62188c09289bb071e015405582150b6614c43118125079626ec1cd89ad0606173407383e10ec2181c20a8413138e2e1412b8d26824b174c2e880e707c2085482e83cb0092066428d828503fa049475c838f14d2293c531892314b90496072851b01ce1d841e58049082a103414883e120ba1ccc5348a6314ba166c3708e4b092a0c2c34b8e4914b2115404b8fe6815701541e580ab0b763ae4062c3cb078a0e3c52740ab81ce0f8402a87330796012405589e1126e22a445689bb138e166c18383c5083236543f7871b0e3a39346f58ef31f7a1d4c36f85530fc238dc12b839b135902ae2d9820b1ed2039c3b08415078a02ac20684cf13ae0a1428c8a268157076444d80e70ec2105476885b304163da4062860703322ec439983cb00920494055851901fa188c2e785d120aa189c13281411292253418a815f02e20e6c1a5866712820f5c772825719b105060ec820b0b66146431185d10c4e173c82a8eb70b363da40cc80e707c21ccc1e58307083236543f787f10e3237ac3f68ef31f7a170c36c8f5309ce16340a0831508e2057c30d8171048e199c1ad90571219050652e84b30a022962055ca8912b6298c48c891701560e6c50e41258b1617f44a4894d110e1fe4060c39b0181031607280e70ec216cc30381991762082c1f083cb00922574568892114d20c1c1e280c9219a10645538ad70fea0c543cd815f024205c42b34055824a0124029859b01ce1ccc1e583e100aa05040e389bb071a26b41818e6d1b6e1fbc3f886970d3637ac6cd89d90bfa116c2d880c513bd071e1e280e707c21ccc85c851b03c22a942fe8887071a1fe47368a048283111c85c896880ab049402480530b36039c1e5889b038e01544e380e70092014c02a889b0b361ccc28d820f11ea07841008a89150a392c185869702822a0a100c4150749078620a87df19f5071e399841512ee25a428d820f132623d472589910d2e0c2c4c783a5028308f40a04125824a012402980e70796071c49b89691376058c0f0843e838f0f1407383cb0402252426781d90806071c1c6830312810806073804900a60f2c1008981149e058c0f0838d07b9080618380e707c2012402983cb03b2100c0e3897702fa058c65b41c787c20c6c1de874f1d623bca092c89b079a0f14024805301ce080409289690186271a092c0e70092014c10083cb024a071c22380c3042d071e0ec81c6840324c44a680559e6a1e8470b8deb0fe601520e3c0e707c20124029859b060e15940e388e911da25f40b181e1083236dc3f787f31bd6385c7798fbd035a1d4c36f80731019071e02480530e360c1c07383e10be6166c399891b0832162c6db88a1113a264c3f787f10d2e02ac28c8deb0fda3bcc7de85c30ea61b6436f864b0e0620343698991019210c425b4125838e2522073c77301ce08042ae8415217a0494100855d03920f2c4a4838f129a1cd43f284328abb0f2c100855d1d7216ee1c789ba8abb080409283cb082a1dcc4b089e9125629c42dd8ed0840308042ae877321c2266a2bac949104624da100c1250b7e226c10087730aba01244f4899b152e083c2ba8303031a206c47a8a29085e35f44714201824a08022dfc2010ee642e44f445bb862a212a092c307024a07241ef8db31ec5167624f8f4689af298c26b8a5c8aeb0f6448745658be615944be81630ae915962cd87351465071e52480c312ed04963b9855d0b36039c4f481c70b663ae475b8d2904163f6c1e980e5060e10643f987f510221e6c3a586970b3a032473d812502422b6c278850100d6377c56741c781ce24942ae899b02c615940d284031cc20c6c72a899501ca0c1c1c68a29030601c43d187a70f5e366c3cd845b038e3d2c090842f1cba13c405f84c515a915d66ed8575175d15961e285648b3b3da456a457182b2159e03586668acb266c0618a968abb1dcc0248ade8aaf33bc38345479f320efa212cf27084914161038546861b1414186451589ee40f2271c3f5147912fe44c89a4897b13dc3d9447b8eb21f8a238c75b0cc111a609885be88b717cc2ce44538b5e278a225c5150e890f6e2ea84e284f31b9c37186eb00f2191a03fc57100fd089e52d9078810f152404341d38a8633da0d0c5a903a5064e1158da0829701ac13c40498092305429881930296133a0c9c193009238d20c9c19303420e3c0a5865284031dcc4b041a18092064c6f28200832706841138635029617dc329894d126e157439a8ef907b635bc0c987190f76204470f856506d209c4219c39b1281089e0d082018296012460a85310ee624dc498822712c106860a58049182a16ac0d08ebf186234a47ed83d301ca3da4298852b0a3225644b08957214a256a0d0c14b009230542fb85ab0c0e14ec7b782010a6214644a6893112c242d4440891e8297042c0248c150bee16ac7b4852b0dfe052c37981a10563) (ReplayFast.packedGroup 6 0x1e4c3c645d58f9a1f52187c5f7061d0976585800683470c5c12e81a31e0517165508f11154911061e4898087df26041f784408b7f058c4b445bb8b522efa1c0c6d301aa14a41c0459d81a21672167c24701a20b3a2d3ce25102620ea2cec52f0ed516660248ac88b17083444645759976353c2a28d5888f708bc116847b11e5159e1168fa710ad1596559818f141915760f390a08aab1cd478b45538356150c1d14497904e171424b44498b3211222a8c049157d153e02489d48a9b3cac77d454780ba361202cc059013d14ce43d86f10a19016602c805d1b5d13ce02489d289af3e4c22d44cf97de2c0c67343ef93020fbc4b444b38e6a3a5a067c49f019e218a238c6f1113111262f890d6888f1404716443f99fa33ac08f8bf6886b045c08e8bcc8237046c61c443381ce2afa211c42309d910ae8638bf4884713ac2be85cf0c450dee0c485a31db509361bd824c883319ac16486d6880b101427f84f5155d105e215842d12e110560098fb0880b2ac42798abc87c71c2c59a43dd858614ca17cc00905f10f6614f829a87af02c41618fa8879b028c1e5c05910ed0f1614f80d88777254c03a8ab28713174442c43818ba63d3202fc30700bd0df612e825f0026175a1b4c5ab0ddd0d2e2fc8d80861b1c443a1430b8026002c0514299853e0a62183c60d21510c0e769820485e31a2c37642d78d061994354429187f21aec31290ca827700f409d42598586302211cc2391eea1922126c37d0b25089e3348f2e843f1af48454211925e260c03a896c84031ad431280e3053907a661e8c510a8a315a0f0c0490bea2ada0bcc07d13a9054e0bc815316e9071e01c90c283630934437824a832308346f241658c624302093c5af000d04962d78e0b1eda4322073c3f70d1e108a066c1610b522102061c5af019a380a055c3f51af101de055893d00ee2542055c07300e22822043cda50a8d020e37084f701da2ba2024c3cd0152020c419883b1822049402483c51462021a024c049082a049405580e701860c6c7408e231c36101472a89950db21bc41c68049010e06ac20a821d010620cc42387f9107630442f781e913be06444d684170f4a049c67289d9126e13d44ee80d521b1049605580c301ce1cfc0418833108e1fe441d8817010e06ac02488230812069473483c5024a1b8c378876d1212092413c83551e29049620a8823105242bc467875704420394845813501f204b41c682d1154a281436983031cda2a8c27a82f11fe102ae04188331076304404380ab03d210d2055ccfb01ce030c1a388290dd601e437a8083106620f46cd883f0bde021c0d58049082a379405583a70442014c0b281631c3a116c3fd842f08ee3ffa041c049082a1dec06181b1010e06ac02484151eb6208c10e89e500fa020a055c4050e7e06947308de5074e088407a80f1026202ac113838881870f1407380870b5206ac0248415018620cc41d883f1822385c0f0820111de29dc0f48759138e101c68281d909ba0a541af8323024a071c2a6822100d635cc0c281b48403078406183d9010e20cc41f8e17138201ac2d488111d3a1a5c0c68735107639340d5841506d2095450c83a483c3030c07389a9106620ec7268c11010e1cd40c68d6f19f6195421a40c380922a4c07381b1010e01247ad812503561054061895f038e087403e89e4838f1d6420381d906be2062092c1ab0401021e1088087024a0e3c0f04087838e20cc42387f9010e40c441d8c111ade27ea043c087042307841cd8124832339b44d6408783c204941c781c71066211c3fc80870322271a0f0c211024a0e540e381e107960f7c50b8dee84230f2c0e38833107630440f08d6f149107860438434838f07840e3812483c3049410881e10392012451288b715250786043804913c9020e20a821f0105050603c80f91165021e0a0808683871b4c8004167a08a3a5206fc0df0bf63e7a065cdc102da1dfa062cf7305a9021e0b38087024a0f140628cfb073620cc42387f914ee220c502408782ce049404380e703b2100c3ac8ee31c361cfc17f8de51cc220cc41e8d9b1076205c0cc81e71d021bd437c807904b20e2406581c303820ca458c81e112ba39f42ba42599c3639841ca906481970bfc2018e810b4e07643ac8ee31b7e386c37c86f50db20e3c6f28e61072a070c0e0830701ca0f2c0658a6309ae02cc8538a58810f059c092808701cd030626e85a715c9021e6c98833108e1fe412c808701822532043c259082a364c02486c101ca07643ac84071dc6226c26e8d0506460a4c14a83150bde428c4d888ef150a021c541830d073627ea043c5b50a42021c81680b284b3364c32983cb2146292210bc00b0b39059e092816704230e3c0d841e18a761f1c68a8dd082cf059c0248f5a82cf04940b38d9301cd059e092804915260f640b38419060e257a0b3c0491526059c0e3c39b0363012412c41678fde39341ec8ae109ba0c441b082571449057e7028dcc824b226c09281418ec2039a092c125009210540f3884e824b111c0248415036226644cd896910661d6441181d9080e211c1af897d0ff20f6416b8883103225ba073c0491ef502ae73080f10eb210140ec8ee3034a3a0439f860b0d8a14ec22480ab1342153c2aa8d7d1b8d02ae29d84cd1d5e1544222894281371b04719816703461bac29e40558136))) (q (q (ReplayFast.packedGroup 6 0x366c18481411146227c04789311cc203940ec85ef1446264c695899100da0c141c8896e828326041e382ce826b1264003408f8282026c1d081410136023c1a3860d034a102439f88291cd2067c6f28e61026a03e409683a7032201e407286d9009215443788587156e14ec39f84c71d5e110c6e885c916310646306809b011e0d1c0a0819110521b640cf81d91cc2039407c83a7047a389441e8d9b02c217ac029423d8092261c4198587107620f44c288171b3639f44c4853b0bf6179c24984d31d5e260a0cfc1910282012424041918282012404d8a5482831dd4047c191011e01240cf81410b46389441f8e170dba29fa0cfc09b011e06520c8c08f013605040c88e6101ca03e40ca8049159205842f780490aa217b4370853909f22adc55987c316722c2c0294195809229520c8c08f00921204047809b028209e4712883b1bd601247bf8a4c82831004047c09b041a023c0c881411c4e06147d74141828208f20c8c09b011e409c0a0c20d031606448238df501ca05041e38aa515560f3c2f680a907022a8a0a0c19114e2389441d8deb1efe293a047c2cf0282023c0ca899b041a0fec04d818b0bde313c4be899307ce3c4444f89910a46263a0cac3c71301062e28e81950b1e067c0c5419581f2210c0ca408f82820b3c4cd8df10322264c4c0809b041a0ffc6f985ef0eaa0fb482d887f110a366c6ff904f0612263c2d6808f11c2162a184c5ef0c1e001c7e486270a950b3e04d89768597160c72d42798092295c1e38a9c847b389441f8e170b461b741e38a76844b01242db41a380922832094c049156503ae0248ab6813703ac094860f044a34140d182210135068e112812901d60d8c3ac882303b2101c1af8819074903c6655835a81d70c24712883f1c2e204441d8e4d01d60d8c09480f5031a213439a8dc913a227040ac87190d2e01ac07883a481eb012453f40f1943208f412a836706b503ae09480491536073c1848e251076205c41e85a3034a0d8c094860f00923ad4204873f1cd20ebc0758221215e1c140d18663063e09e2075c9030e7e06942048e690346110455b80f10e4609e441488cf0e9e039407c80eb157d03c6167873f034a102473481a301e203d43b68f1504f103d641488cf025a1902078c441059e1cfc0d284091cd21bc446780f101ea04b473182ca8883133421c865a85971b343788829119e1744845856105950b3e39f81a5081239a485786f1059d0ebe0e78d9b0f5e0d8c094860f0bfe012402981631f56116c05f83af0442254c7558839215e39742f186f90de2132455b43af885e1cfc20484cd156e12c443884a9095a14bc3a3874f075e1dc43788d60880301244c542cf8812069442190af1d82307c16740c59b9a03121b1c2250252012418485a31c4a20ec41f8e4d1022385c20081d9080e208c3ac84dd06220d7c53f873513a2270434b8e6b00d60d8c5064401825201240da8a3486130124094898a844b04a475a41b58092061e1e48a9a82530e5c0c38129036a0e2c3258655061106d60c3864b036a0f4c1ff840114522a5c12b82250c922582112c18d0bde083425987e71bfe1ea47668f35138221342dd84f1000e01ac0ac8acf2016051c56a80f909ea2b6a0dac22503690c263ba8e25145225844698a96836b17bc3ba8a2912c201c418287a50c221fec5678ad502b2058c0da4225841a0e2c3ba8193152e28a47dd8aaa834718bc12486d11211061e0c385ef044a0fec1c581a306122d9441d8e4d0d1e1a4c2f78b65107e385c2d189390f4a060c03883050dbd0c264b789311cea25f2112c18700a308942d185ef1c4a20fc4088e170e66169c502894f060a1e940c180710c221d24550805104ba2a8a112c5ef105e26020c3c1290bde08341c58141030e0fec2a481330caa3b044c98c4f0b3a3c444c74187871617bc0c386ad105e29da0c3c5ef130221244be41298152061c1c5866107f61dd40d185ef133628a454b85a305fa095c1128961018e04a40388e8b1d8a20d456787a709fa2b543cd8adb0c0a0482112c20d19a9061e054838b0bde11041fd81a30db61ccc5b2883b107e393470b81870d1e0c240c6822521a622f41b243098bde27ec3d2830900e2060c36fca830c2205640b18a85036b402c00341878bde2d9441f8e171022168c10681b51c4e061c00346db92fa25bc17e86c784ae0fcc693444188821ab41e48a768d5b17bc5b2883b1c9a1ccc0c68849044a23e41b24693917a22e41b289fa8d1f250486e894c8cdb1dd455546618eea0f24555464b8eea266a308c611205e192a094c7e9205e04a2329c9c100d6274434b8653084209ca0dac73307f60e2c0d1854903b208340a08e271fa23b042c0818501e205dc3a58f81036a3ecc34b871900d60d243e48e030abe27ac80a80451b9e316a32ac5a31af60fec2a4820d02823b0471380d1048e06140da82d500d62ee22b6c0c90a061684036856d0245194e2b689c08c97140c815464989663e748694641843e0b42299c5f90a6518d624f87bc8c4f150c6ce45f1885a17c220bc41720250da62fb8368839b1d740e644f38ef242f2213c00709e504ee13f813a844f1304113407f884e01fa1b2c6ad06c917f600d8a368997132c349446d872a11b22f8c453114917b62f68a2083a7129c0e945878bda265a195c641065502e62c380b88baf) (ReplayFast.packedGroup 6 0x14747e586e113bd0306003838b003e03020aec01f139905063ba8dd9136d03e64dd8555138d03d63ba83eb1bb23a4c4cd40cb9c7a29da060c5bf12d2023e7fb89c680a30f1c4dd401f80a2066400f808f0c1e01240c580f902ea0764060891d01ea032c23d8347080e38cc36086eb1d0206440728e0906be1cc439e87390b4220cc41f884710221e744818a7f156e15b43a58a0d0d2e16e4036850302b901b630d81cd00d903d648e8952818301440cc818b0a7618342d785ef01ea050427e86171076205c04781750c1e042c06586c101ca063c26a84550b2603e420380c0831f05040ba818b019603e41a381d90a76023c3068049092612542f385fb156d0506047855081eb01e40ba805103160504047804901ea364c4a940f5920a03d20c5c08f009203e45618833107a366c04780491cfa295207cc17500a2032c047860f1b261b04072818b01f21bac704858d1f0a01241cd838f141a20cc423879d107e20440248a7f0ada2ada07cc08f02ea183c02880cb1b261b04682853d0736023c0ba860f00a2032c6c986c100ae341405b838f062a062c0728049157e283441988470f3a20fc40588110b42007c024808f019611ec0288e7914fe2acc2b68e9d0b6a03e20c5c08f02ea01440658d93013505d600f808f02d7012454d41678322119474f415d8bde012451a86ab120d05063b080ca82030d1423740f98d2e2adc29080b281eb03d44aa40698ac601a207ac1d90332081c42182ff208a145c0b38023012a0c541cf40cb811e3ad200fc01f028101a62da85210bf610e42ac85f1098a3b2c4d580de803f040407c805102ea402c1cd85a1011e012400f8833107a20fc42387ed10221e74065806901d603d40d18ebb0ada1c640728815117e10bc84d8abe820305042d080f9039e0ea404780510092007c419883b107a20fc42387d31c9a1ebc3f688110f3a032c11280f500d204040758e5d0736283475d856d0a8a039484d88bf157d04060408801157e0f9412b830501da0bec46340f98282023c028838f106620fc408839b03bd007e00f808f013701244a9408187362832034c04914fe41b4564401f811e0144024801f010237040ba8069078e2332034cdc102da025c3ec8199040e41142d7884300d102060a080510332081c00f90450b5e14ec42183a9011e1834024839b071e05d40e280811766026c79885d3031e07f4362812b01f225e47278229045a3d9a07cc049069209a4506409b809217ec3ee8901067d007e0288207011e066407c87d90a5e16d46e0818b02b205ac00f809b08da0e7c08084091d82167474441018bde01240ae810115760824562415d8bde01240ae82210e3e27e45038ac08443294c52b820989ea25d20aec04914a2057455c416b80a203e4047804912021f640b540f981f20506047820881f3023c1408051040e0e6c07c88370136032c2d0808f0bde183c0248141080a252c41f881103bf01242b280f482832ab453d8a0b04422ad207cc09b019601440cc820710860ea4047818f0ba617940ea81df1c9e03e40b888e481f3014404783a90196063c2f180491502168410385ef07362bac07c823d0092183c20285a11296050407a423d955a29ec55a8ab909f20fa207cc0f90e99088639a8cc081970e3c028409b80a20ea4047891516e501a628280cb00d2184c1ba809a82d7025c6e085b50332081c421839b02e205ac1c7809b00d108261d483c70405067e25a82d480d3008c3bf8068831f081c4b1418b81f20d72047c775033e01441ce818f0316023c4d182090332253c419883d1b36088473e80070b5e026c53b8e9b140908864d18a4e831f0e64028418b811e01444d182090732062c0cf8aab106620fc40885a114ee293c0c78f810aaa0974464419f80a20e641ce808f106620ec7268e65152e0f945148a710626231a0c7c5ef0e6617120a0c83b107e37ac4088ea11452063c567409b8c1a0c5c2578b84811f0e4c028c09b02820584028823d033e183c047822100923fdc1e38faf14e60614719423d8136183c047804900a208846f28480833f014475a4141809201444c5409b81360654028c77500a1048e02180da80db090432340518282389441f8e170b46026c0cf805114e2058436e8183152e0e445144051833e01441fd81411c4a20fc70b88110b46023c04d85ef00da058436e81230aa61ccc7d7874b035a001c0c2869700d62d14781902101ca288c5444123828238940b0883f1c2e20442f78e6101ca288c1c881830b4628743e18733000e1d2c0d6869700d601cc8108a1480db07640a08e25107e385c04d85ef11aa23641b28a491cc203945118a6300da001c0b18183005227ca036c8d711b63894423879d1a562974064850300da048c182806b00e627cc5af8a58833f01440ec81411c4a20fc70b88110b46023c04d85ef12c225240b086dd129a398407287c30e663c8c003874b035a1c6434b806b033e25642f6895b2042255c3d283911281067e44988910ab234ac4ab8f1112b5014604d8051136e2aaa028c09b011e0504712883f1c2e168c0cf83c70dba29dc1c88050833f17bc4178a4e832314ec28441418eea266c0c882cf028207640478c4f126225f42aa80070b4220cc41f88111d7620ec6f58e4d1146227c1f987690dc20cf44c983611a560b8c17b89be8323266c1678833107a)) (q (ReplayFast.packedGroup 6 0x8d618b823506fa051c37f813e8497316c35a86ff1b8908c631e863100061b5a0d7cd3d056a31a20cbc22d04522dfc118413f859a225405440d9802208b47d340799dfe092c02182d2804341c409f401d838a065c20e856a802f036c169401185d6004400b80030c7e18cc36b9033125206bc21489450535004600181af00f210a4008801d0bf60af417080d8802f16840088021003a005c11088ef003e38fc45542bd835e01e4214842d05790b8628884710cad0af62fd82bc835f01240d782e105d7012448142e1818224a216ac473184d0af628784c4853718fc00e829b05790b4e3bb82d185a202a2167c2c71c210af616988c301510ace15983df05d50ace4e783e1139507be6bb81ee816b02e405a806301fd019e033824c84d708b47cc414b829609ac3e88c00850318dc51584a484f715a415182b284e71b541258eff1c56010c1394279884209de13b82af057a33a213bccc9056e3342139c777027e15cc13982b50bad08863ba838b000602a41c983cf044109be62682af188d097605b8f891b1e179a069c53b0bf6034c774425798b62c0444a40f586a203d211ece0b0e4d088600f822112ed08960e48f371fc908865388edf1375082654b89e907e2266c74989e8840f26644be899b0b7a25a2047ca75011d077e2f98e7d02d2365a0c7ca71031729243c189ba8307372c26182c91e8d02260448b66810f36941bb8023077a0cb4043416190fa2db20aec0c1144903366098ff280a301440ae40038ef203340018161144a0e5c0ae417580a2289209ac3051835006e00d800f045208b45bf80db0da60b32066c77900060334028838b02b9033620e800302c205741cc8775019a1084133819302690586001805082bb2aa41e38a6c826b2aa47dd8a928267133c1108bed04f6333a080cca917ca09bc65340d582c6060a001c7790005011e1fb8a948007000c47f80d5008e000c4d18775041228944cc8a931fb643741f9818d0fce387c3d488811406257c099876e81ab011c3ba8ae0808f007c001c7750412011c0018a25019b03341c5823c8007011c3ba8209031e1dd40608047026a108420e820901aa0404001838b02ba20cc41d8e4d138e43744b4415d8a7617bc4b589c90b4220cc3d2883f13b6204470b815c82031dd420e8421026a011c06a85ef041225a44dd8e250f4a058441f89d90ff63edc297806b0d2e09ec2458785099d03562f780c102ea0e2c3fb85a11fb620cc84a818b107e03940808867102201ac0ac87490e9604fc38c869704f603542674175839209746e98c1107ee1e544998ce2808f04d420e877504120e64023890b02ea28941c983990842107406085af03be27dc060853b19c62d8c6668b8504f2335a0bac39302ea27945498acd1f72399a0bac393073203042f7853b0b5e077c13b820713d2271c4ec89dd0e6e095c1f985a109fe05d46964207840e089454183f70d36217a112c25709c5081e4658a96826b082409a8a25026a08243ba8207031f20cc41d8deb135a28a433a896e826b08243ba8207026a0e2c0c7822513ce259c4e289350b5224e2112cfb90449063e3ba8209040e04d41c58421083a063a09ac135019b27945708a6d019a266209ac833107e385c140893712d226ec0b08134850320cc41d8deb04ba19d4714893084bb29c453a899a840f108420e83990726081c29d85af03be09744fb8ce316c633345c28cd7144a09e64fe85a1106620ec41f8c1110221d2417083430f72267213bc23507a109760c7823d9f722794112c1c90fca2a4a0c7c18f13d224dc4e383f3060a338a0c7c5ef0b42063c4b08dfd1299081e003859b0182379c7dc87491e2e21a453789b91e1a291a0efc5af040e077a110c4cf04ee09d45f942098ef208241ce802907221dd4570899915263f6c0b083f3031a21347078e5684130e740148391011e1dd4104408f803e25a40b0808e84130e74014839114ea16840c542078f0a19bc5a5855b001a416472a41df8b5e1e14864855f1caa05cc33c8d6881ab035416190150ac1057e37c85cb20be05320aec6530b5a2e120a0c549169904062d181890f563ff207ac34f02be157a065c4c30c321312028c1df0196050402840cb873203d4028c01f139a05740658a4f0b42007c4e681c900a22a8c3ba8aab106629d441f89811022081c080894e840f23241048aa08197007c4e680cb02bb29dc2de866c81970e3c00f89cd13023a4c3ba885280a31dd4028815d0196347c55541df803e081c4e640cb818216840ef805102ba07247ca883b107e3044408894f11ee013455080cb04131dd41ca8aab140a1ccc322415d82ba01460ef80511bb20e643ba89b680a3077c00f839900a1077e00f81df106620ec10489cd1bd61dd433a8aaa841326040efc1df1c4a20ec6088973040f007c2f78775105e27a20efc01f12d20fbc419899b107630447c380e501de403c4c941cd802a106a0c7c615107630443578e29152d04d60c1896881f3115424340c1826a001c07c8d6d107630440e480c1031e073471e8775149507362cb8a0f1491063e00380f901820e4c76c89768317266c507897c81f30304003801f1ce203e46ee8721003e0e4c4b240c18eea0e6406080071ada20fc70b883b182207241c5818b031e058c4268a96831f38f44bf418b8b2e283c76f897c81830e64060417589e2) (ReplayFast.packedGroup 6 0x358c1718d2e82f72acc55b887112a628341dd887482231a5c0b986a907360e543958717062204440bd823714fd05ee2138c2d136904465628c2d14ad037620d834a80ff012428c80dd00fe0d7416e839308ca2224080407f80fe03740248519045a04440bd803d0dea07365da81cd097d05ee06e80490a320402088c28b0203254c062c10d009e0f54088407f8512146405b80ff00c63c248458f21165621945d4866501ba0124303822d211a103c06283690cfa01fc05481050d0a332c2ed805f0b66187c029817b03d2078c0808a0c881f16c4138886b081e3052216c6f50a1504460888be0885308fc14642e184e61c941704239855e2f7208dc11b022a044c58f8cb91a26354411c8d4a8237046c6438c9b1946324c11c8c9e8237047c1578c94821b043408d42bb89361b3c11a426f85760ad413742bb84de0aec664434b98b6095c85f80450695106e35a865f0525103e10c84098e4642da203c0ad00c2008a016c02d031d101610483c087ab0f54364804e87ab1b2421a416582ca1bfc262407f8d0601fa159c2b30a9a027a159c0570a8d044608b811117a5043608a810c8237418c08f811a83a30acc1ea81d0821f3394629810f191d04363649063021a31ca069c0d31a920a8c6a140d3856e034a1ffc043007a050a1fdc3bf03690fd6335824f05510fc6024801f158d0fbe1a9834912f1063e32784730cee1ff2047c18f12ed00462fd90530a3a126c76b90550c1206fc047801114210a7e3a08dae82bb0a7c0ae43ed853e1a720b2c29f02c901e614f807884d70a7c814425d853e0972054c26b015108f614f823c84af0a7c12b4087810e02a20c1c1830151006e00d80a887d73f7c054406d80da02a2181c30301510fa646f80a8833f067c0544141828202a2001c003015103c607880a8818b031405443e7853e3cb21f2cb7b0151071e14f81c687c30a7c74240cf819e02a21efc29f180d0be614f82f885b70a7c16d43d1853e18d21e4c29f1e1d049614f812481bf0a7c06f43c7943202a20e1c1c301510ac615880a887870a7c6e743af853e20721d4c863015102be14f80ae873b0a7c4364399853e207a1c9c29f10610e4614f894487170a7c7d44381853e19421bec29f0ded05fe0bf80a8857b0af40544377935602a21b3c29f20e10d9626680a886c70a7c7054361853e3e0a1afc29f20fd0d7614f8f8886b318ec0544351853e2d52109c21301510b7614f82dc869b0a7c2074345853e40921a1c29f1ded0cfe14f8dbc867b0a7c7ac4337853e3bfa18fc29f10a10c4e14f8c0886130a7c6e14307853e363a164c2c9015108fe11f80a8848f091c0544253853e094a161c2c301510b1e16380a881af035c05442c5858a02a214ac2950151093e14f824e852f0a7c14b42fd8d9a02a2154c6d301510a4e14f86d681c30a7c0704241848202a2124c6d10151083612480a881a303440544193852602a2010c4a70041001e00180a90abe001a0aec3590479056e62682b718a904e609c82b505462f4209ccbd30556303a069c2ad1a6d022e069808b1aad034e15182b71a89001e00380ab81560ad415b8c81190a151462140ab8aea0b04154408b855a34f2023c047137101fe35d81728043022c0ae81390ef2000c054807f041a00841cb8a2507160bf454981930d8d01fe0ae8779027200744cc89e5066e249c03f838b152501fe58e81c9031216a4399860307ea02ac7868b490f7e433c2e087530ea221a40ad88050e921d2c326807e80230044069426b802209aa043c011010d01b6008806c82cf00440b343038022302a17fc01116b90506008814085f700442b3405f8022017a179c011060d0bae00883028213004408442e5802217f2170c01106990b3e00888fc859b00442c442bf802215ba15ec0110c350a6e0088b4e84f30044769427380224222138c011205909b60088e5084c700447e6425b802238c211ac0111fa508c60088d2a8427004458341a78022069a104c01106ed081e0088e62837f00446d241b1802236a20c5c01110ad05d60088da682e7004432340238022008a0aec779000602a41e78a6c8117007c3bc801d01160884103408f802214a42fd853b1d65022e0458221011e04e40c58833107e20442f780c10b421ccc3a487190ab205744ec87a5072e26b20aec0c1106620fc40885a10e661d2438c85591c2e1e0c0c48a830b760e5c4fd408f803a088404741398ef22b8400f801d04420822045cad50ef204e4569801f011504e600e899081172b4c4ee82210f062a12010c00301520fec1e48aa8803b0e743ba801d0ef204e451288bb145203042f7801f009a26b41108a1504b627ea00ec01d0ef204e40ae401d8426000c15f85af0ef204e41cc8393036200747b9841d02ca40740ba855f219206fc5bb85d10ba60f0c1678020803b06c41cc83930ef204e4109808b02e605d42d78231003a0b920d8c5af00060e640d880a9112a316c05880e117d201142af8b6f0469092e1518bfa846b000c7d0413987260e6413382130006092c11a824b0272000c054813f1fb2175413386fb0de234343e4827104da025c404829a849704e4133800300f104e61338213000602a41398213000602a4125826700060df409c4005800a098a09cc003015204e415e86fb04f10af66048f3e82731c0409c87c88537342464982f31a31)))) (q (q (q (ReplayFast.packedGroup 6 0x2654197817b864603e20b6c0c305520ea424e80cf053a0b42082c0c300be41ac0d281fb01f608341d485db0552149426381f70c0e372c2d580f50dfa265416883f90c4103ee154828c81f314942d882710165030e02f81fb03e61de408585f90a4a03ec0b6833d018603e40828fd902f6064611686370c7a1ad4265417b867a0c7c7ec410582160cf47a382170bc212740da83d9077d01de085804900ed03e618483f5098d030e024861f00be07cc0fd80fb018603943b9877920d614940298537020a15444c5838d0c0216a45408a7f031a3cd432c881b0f4204a4217882b0d4e03e20b6c05f03e6030c085852c824b0b4c1c5813e820b01240bd40fb8186042c296853b0ef217e430380fb0bce12741fd853b0c0e0e0207dc10b067a14942d5853b0ef217e430385e1098a10e412e8fd9047a03d41dc81b48187017c3bc906b02161494061819101f60cf40cb8231036903ee2d5800d0a4e3b2c80d40c380be03ec3bc810b0bf2030c0078105008a09b40da4105893617e42928ec3098a0f0c21e8dcb1fb1030e24d85f90a4a0cf47a3845d0a65017e3bc81e50422126c08585f90a4a04142d98f690026049415480cf0752035c00d8d81027e08148428dcb00be3614232830302da21740618ecb080a06f667d84810405017e29d85b30c0e139402f83e3037a2172092c5250026084424d90550bf207bc76184c51fb2372c0928409032e0b3a0f7c49b0a4a084400981ef0a4a126c82a85f90dca1bc46c084c9027e0f7c3388dcb03fe0492102c2110a4a126c82a85f90552033c6c0813f210a19c46e586e503ff10240b941058a4a17e43bc8105040a3b0a082c779020a36142be82191ed1041605687790a4a084424d85f9020a2cac378801304320cf40ff813e842314942d88d8908ba10b424787d70a6508163788219143d07fe60a818283df437c7cd41e9893617e415941e5809207943b987791591079631481e90e6607920f4c0490ef227520f2c1e50ef215420f2c3f70dc207bc3b441df86ca372c1ac41a58ef201240bb817b879e29520bbc003074d04760f8840680ef01dc10840cb816214942fc835d019601141e24093956e14045594081802614643bc80810afa16042d9861f1e123dc414e8de507410206024877912a601fc586872b0026146408e820b02fa024c03f872b00921de45868953023a004c105817d0102146430383d714aa12445738b51198632f41d08371023e164c6f08beb08ca244208ec0490ef2254c03f8b0d0e5614647b4811101623fcc21f408180921de44a9807f161a1cac00985190c0e16442c2858d1e1202042e785d30bf2187427784e71ee207fc84586f520e6100c11d81111fe60f5c6b3828f0f922b9c4f7411198ae33f408e8cea810301243bc895300fe2c3439580130a3208b4311820b02fa02041eb809394aa12446618c45023a32f2040c5190ee6020408483a0810318b4318874314aa0dcc573407f80261464303822d0a7617dc2d58c15041601fc0408f09012604440d2859302121cec710830f091a0f6415883e30ce224fa088c0130ef214640498c1504160e8205ac4e709da07ec4ca40938a32020478485ab0bee004c03f81e5182a08b404980b5016e03f481a908b03f6081c139823505c2265419087fe816b14643b984ed0dd20a4473080b4812714642d585f7045a136c392816f02ee24fc17f8671012613b205ac519182a082c3bc8773045a02d41cc8093021f00bc1d240b5982a16ac29d860709da1a240fb8593118a03f4139409387321bc414640818b5617dc0098519182a082c3bc822d0b1e163423284630102178435f84e1094618947818e6107660e841038f3309b605ca040c46308ca163c2d585f70026146460a853b0c0e08b4040809303b20ed42f38205037e139471084ab0c41024e14e8c1f0d7a40dc275408188ba11942c7801300fe146460a820b0bee16ac29d8607045a002c00c80b71e620bec25f848d076a1bc41a286f3033d01fe28c8c150bee08b424d80cb20a64154222807f02ce1af40df8299019e0a7203fc519093641541168d851e120e4c05b80fd211607ec04340138ef2004c2fc80490ee6153c564895303921ccc1fb90970f82221c77987690e9e1b6465880b50a19004e024877900262b0c3bc854f0ef201244a9877903c21dcc0248093156e01fc56480c903921ccc714909707ee1eb440787c11cba221c0ac8ef30ed21c1c2e186d9085e12dc36186208027024c009877900fe01243b9854f15922adc4a981c90192077c84b8a550f76202c0878ab308fe0202087c1c11651024e3bc804912a6146460a877900922b0c28c80130b66188c2e7877900fe01243b9854f15922adc0e480c90e6603a40ef81d3108a29545598a9b062a2ca40498eed00ae0362009c01300921de410c8519182a01fc4a98111021e086460a80b716562ea4594844d02f5044608780b71e422ea41e3872b161a10fa087c0dd1fea04060878101186a04746464101822e2a1a06ec53519ca323c0898bf0802714643bc821900920d7485f80dd0726004c00580b708ba027c080826e81bb0d7419f908480ff1de403f80dd02222cac37d819e8223146408886f509d9044637a846308ba163403f80dd0df6067c005828d1fe6011415880490a321dcc11684eb0846178435f821902221a940bd41e39a96) (ReplayFast.packedGroup 6 0x1de48358015021614940f4804181da154201ac05f20d6005408580a5005a090402c4033805a0aa409f810b00be033c00780150ef241ac292803302fe00bc020803500b203e40274059805a00bc30f810b00be006c00780cf04f20aa400a877320d6149404f828b00ba3c9c310810500b20f8c42e40418216017c016801b0552003c00a80090ee61de48358525093636142758417027a059c36c83d303ea08c43a78ecb01f233ec42e840102b22b243b388811c2e06b201ac02d055204fc019802f002a002402f877920d60e847308cfb01722aca019c02d0a4a017c3bc906b002a0aa4085813f034a029403b820d009e0d4c1aa885d027a01c2016c05f0ef214948358009002a06d40ec810b0bf200cc365802d021a065c15d803507861544094841509f6375a01ac0330a4a017c3bc906b001206d40168e61074a02247ec827f0de2019c15a82ab192e350417b8d24805b00cc36586cf0a4a017c3bc877320d6002400a81b51cc20e9413381d9001e042c2fc84a70c0e0f7c30c81c7078a089c15d82e50d4200b4457828f074213646dc903b1996046c02d8117006900b6292805f0ef241ac0048015036a39841d280330d9617e430386cf0216003c1e282e50d42089c0e3861904ce129c1c8903b0de200b40278041006b2f9c60b8c1d183600d40c7402d84ce129c031802d04fa01ea016cca1193e32740168c9a80f704548268d5280c7044c08f82a319310106151811717bd00ce292805f0ef21dcc8358009002a06d473083a503b2003c08585f90c0e00cc12b84c9098608a46e583d705f219c41b1853b0b56037c07a8231037e1d741dc86a103f218841998102801f017c835810b0bf214940058063001e00cc09280cb0991003e292810b00be1de4835801500c601ec00481b51cc20e9413381d9001e002c2fc86070d9e1b2c1e180890082010c02284bb0e0e22bc12d86a11996046c02d8117013b23045fe4089821a04e203dc00b038e3c7c01e83c31fb1018e15483e901ae05da02dc23917c1005600a800900be1de483585f90a4a018c378805b036a398403d835d098a10bc21c8053009229fc4c5818d103501ee086810b1fb204e409d80c700cf019c15182ee80cf31b463282e9186d016e03186cb0d9e016c00a85b10ef2042c2fc85250c0e1304245848707c2117c17281b480c7016c00a80091b12017c3b9810b0bf2149430380330c421324261880706260f1412b81d70612000435b86ed08be0a1c7af400180020a8c1568bba80b7005408585f90a4a1bec35380330992201c1a682568067127c1ae8124802b017c3bc906b0066002400a8e610749005630385250bf2017c3b9877920d600242d882a9019e00cc0d2810b00360fa400a81c30d3e016c3518279081a018c1bb82cd08c2127415f40638c0e17e483585b107d2016c20681f506f20db4031829d0d7a1afc1c181910bce0b0c44b835a80c704fc2ec83ef014e008a02dc27905d6062c2ef85e30986120c3c8806704bd0056085805f0036033c3b9877920d600cc0d282a907d209e400485250dea00547818c1f027e0d240b6816b00b634dc1d58d3480b70eb41d88d46802b09e46c485b120d6042c2fc860703ea0054011877f0166016c03d86ed0d76018c35b407b8c0e1a2c2c983a51cc2307c031c00102da2ccc1768b7c802b00542a0809d0d6e072c2474033819e0aa40048d890b62017c3b9810b0bf2149430386a70112006c06b8913004609e42a081d50d6e1bb41788ec88013017c3b9810b0bf214940fb81f301860aa406780330036035c00485b10d4e022448980230a8207c43748d811bc2396c21d81090619002606182a90066035c02f81fb03e607dc835810b1e5200241c6861f00c61bd476383c68013017c0fb81f303f6030c019906b02160aa406b8f290036033c03d828d027e020408e828f0d421a9430f800880f7017c3bc877320d607dc0f981fb018600cc1d082a901ae1494120807b0c42187c6e88105053e03ea082c5f90c0e04f40c185db093a040e178859281f71dcc085801b0bf21494303853b0b56018c35b8dd10dda04246d740d781ae10a207cc40100e604a2031c52505521c0c35286a10216006c067800905a604fc06b802f00f5002602f810b0bf2149430380f90206002403180fb0986114429d8daf0362179c35e82be81f7176c24e862505e605cc389899481f301fc09e40d58aa213ec09440718ef201c405cc4fb0aa101c63bc8128806714942fc805f0ef207ec06182a90ee641ac01980fb0216006c03880770172187c06b80bf034a033c0f981f701ca181c0b6812101aa28b437e86210d6e374483282f3180a01fc17840d58f32385c02f877920d6068c024805301aa262a05cc0d70a822bd457d840705be2bb2038c61f0216017c06185250ef241ac154803301f607cc2fc860701f202e424484b90bce05b40388af481f3042c02f81f303f6030c3bc906b034a14941548033003603e407d80d7020a101c10f8c0500e301245068071131505b618281a2820b042c082844b03e1041606182a90a4a042c02f81f303f61dcc83581a50066006c07c85dd0c3e07dc3af87111bc207c207cc0cf0bf2098c082875b0eba07c407c4105819e0efc1de832f052a05ea019cf1f006503ee06183a9093a1494154838900be41ac0d280cf03f603ec114810502da)) (q (ReplayFast.packedGroup 6 0xdc0298447017900861198049032e1bc400c824905fa023405285190012187c30e8021007e21f4384801301da082c018828300a6024c05e843103c502f60018ab680431464010805708d240d46d580d9046a178419780808043146473784ed09d61194312809f1a52004a00cc5190de2065c01080191fb10086335802080fb01f42a7408d811a1bc4001803d0a32181c05e84f300fa04c430f8bc709da16342c18287079902f6001851b0a9d023600181970de2146c28c823300920064124808d026205e2046c003046601240cb851b0ee6146407a8bc711ce13b4275861f042a18740768455017a18942d2811b011a21f407180530d3614dc08986030e6604547b2411b8006146427684650b0616343b98607079a021c1e98413071a001c2a7811780061f6c4c541158a9e06244c540198d6a0f641b3800b003212fa089c0030b31026e001809a821b08ac5c281a704c1034e20881d101a5041619c8c20808f011c24580ec8207069c209406989f2053a026c04d00d104060e787c481f707640db40f9800601f207ac6810c8503b602480031565039e0b1807a81c7000c0d140df80060fc206bc7150e1a0142023c8af1a1a11e402340d580061dea067c01502e9032e0018049156e21c456180c902d23102002c53f0c7200143e440938006024a063c00305e9030e0e480e681830f3c00340b9817232cc19d8d1a81730d0465f40b388ce164c0328694814b1de404d40718652223a001c4210005019e11684e7097e119406c405d8d162e1a027c54f0b320124561878f1315012e15c8172803f00641ae801f060e076c2f3402d8a5e12240a1804b01b100a6014802d184900d6014804f005b356c23b8d5e805300a461184791ab900a623a82d480430a1c16d401d80e200a2001c775006a000c00e802d01620e2c01089ae806b007401680a5000500b6001827b003a15ec453401d8006007401682b50556336a016d0c518990076001802d015609bc335805d006a1de437f80670bf6007405b81010182257a033c4c50096019a016c003015600b402e40ab815633a415a8c5481570b040ad40a7869e0552052c61904ed02763aa8a9a811f1194104408984ea2bfa031c4f700c501ee06485f50c56284c218849680c717d40648515097a0564407855680bf018c02f407980860f9a03bc049120101ce0398b25056e2c5a039c2b505822eea038c2ab035d018e15a88b080bf22c41518c66805300a4634405d88420174001805f0d6a0a4c335807080bf1bfc00180630cd60174152805f02920e5c16d406380c6000a033c00304a60e5c12740638542017630c80030af610844534047813a0abc023405186b62b9c003404784962ff2016c775004100a61518c74803f0d741af80e3052d001e0ca8779000d007635a802c800f065400380510052019c1198073202a0ee4031801f00ba000c00e810b04360df485f90590982011a039c195083e018a033c02900c60144003805d032a000c1b183511f8e003420f80030772405433d83310bc60592014c007032a000c09f802900f1018e00381950006017e13d805f056a0abc1518cc71f8e312a02fccdb05560a9c6268fc71991011e0238a6c805300a40ca4047a192018a003c067032a00a402f8003008e0d8c1f6826b0792001a023c073032a000c033805f003e01743218d1101621dd402381950006007408590bf078a114c0604073883a0652033c1950052007c02e80730eea019a039c1950052000c19b84210df600740ca8003021601cc09980b107c101ce0ca807184de000a033c9f1133a27b42de89f4800f000c0558127000d0146028819480c703040ca405f803e0074085821b032a000c02f861901620f64317836104ed017e0ca8003003a0c0402f83c300160d44137405f800631341608ce8803f007c536405d832a1de40ca822114d900760248a5512921de43ba8a6d003a007c110808e80b7002485f40598bb60a02020d043027d00d61e88002806704b486d402d87b2000a00ac22f0e1e05ca008cdfb173a3d3c321400f8ba22372004c00f009200243bc8952801f0054024800f035617e42928779005a004402981630be60fdc11280bf03921ccc07389a7157e208424d84d680231de4024800f002a00b40e489010e662c7454d8011086500b63bc800f035600b402989470a9d00b600a800f0b5217e43bc8603009214dc2a189d502c636c428d81df0252154422b802d14fe06340d089ff0f4220840d9847708b500b685c8186802b1dcc3bc8598801f1de4024898b001241744a9400980be1de48358049131614940048c150ee6017c3bc906b0092014c28f8ab300e6042c2cc873302c6003c154801501aa2fc47808cac802b17cc0b18f690afa17e450f85331b021b6405f842f0f6a116a007c04900be1de448085250ee600247b4858120d6147c55980730afa15e408585f90c0e031c0da81d9133e0394007825d00b610ac78482ba801f07a48434009802a002402f87730ef241ac08585f90a4a003c01682a9019e006c13c8033006a01640ec8f03076e017405f80410596361202ec0c5051901063b9805f0ef20054835804080b3307c3128f9b099202fc020c04100b900d602c802d055200d414680bf0a4a042c00a877300be1de483581e900bb012402dc5510b3204a44c590ab09f61b84397405980be) (ReplayFast.packedGroup 6 0x2400c8b29000a006c378800f0b9e17842f184a3003a19ac14982c50052009c13e80030a32118c2768317004206f41e0837f077d008628c8197048e003401040278006118c31c8519165203b40048dcd0ee622d434a86230e8200ac5cc839f074a0d2433383c1004d00ae00180091b9a00bc00381bd090a0e8c1e080a7042a032c05240298006007400480191652001400d866b05260b1400784a30bc617842ed81970de2181c15e8029005e08fc0de8175019e0ae4389832d0aee0e8c0c080230b66021423281b88053146459480ed001237343b98369001a00ac12380288057000c1289083097e0bfc78a82d9004f102c0e88034801b000c5cc800d04a2420c1a4831d15e603c2010c02300c212fa00ec00f094617842ed85cf0012146400c8b29000a006c3b9860704660f6410082490076008404081490286085430f8027203a2ef46ea801d1329009e0048577006d008600c803b001e173c30385db000a08cc2f082010946002428c8b2900360f6402486f101da008423184ed0d2200fc18b839b005616ac6fd8053004e10c405e402b8a32118c27687730c4600ac1978030807f146423184ed0bc2176c3b980fb0636004c4ca81490c3e00aa01dc7c9051e038a018c51908c613b430386950b2602cc5c281f7073606a2015c00308c607ec209874114560e1434a4021801e173c30385db000a08cc2f082010946002428c80191652006c1ec81970de21dcc15e8323132a00ac311801d028601fc6fd8021004d0076001801c805714642be861f09da00ec147838d1e89008600185cf0ee614643038623004200760fd801d0e76104a010c0030466012459480ed0a3200240a184ed014a004c232820b1cc2014c04982650862052c1478a0a803b000c2ed84e1006207ec2c980e308260e14147400f800600140cb86f100322ca407687730a32002482a84e709d6163c00e8249057a003c2f2870d0e2a06fc2bb8dfb037a0fac001824706a6055c17f81d1082200d2007c51920aa00140cb86f109d6007415e84e708ca16342be801916521dcc0048021058a003c1b4802906920d5438b4029800606f439582b9073d003e001802f047e06f4007820906520cb41df82ff082500961918404801f1c5c202800f137a1caa010c0030de21464275801d0492139c23285830b1e15f482a8005032e006459480ed0ee600243038233009236ac05b803101c60a3c11d836f06ea0e3404383bd000e2b2401281d90042009c6d180b907ee153a013c049165203b428c8029004d0086010802b020a300a018c2671b761f22015c69b08e6038c35c8c01051e0ce411d838d000d009e0138c2b17aa305c6148bff0d361a64097402980922ca407685190fd60084014869b0d3211e46a58c7d1a42046457f40298006146459480ed00921fac010877318fe35346b2811905c60294698851b0d620b9c014402188ea11dc6a88c831a46046432e8088803b002428c80191652001400d82930cd619a41b38046803703b435a82fd046600746e6813908ee017a002c6f100322ca428c8009044e001430c804700861064359839d09d5001637885190036139c2e780190592008400280ad058e002401582bd0062188c09680330d1a2184037831900a203fc2f185e103ee07ec02c83bf066900c600c80bf006100e60e880288063000c30f8b290062029428d807c8063187c2d985ab01da14640048030806f001c0be8ae706de0e8a015c6f10a32006c27385e30bc2176c2e780190592008400282c7049200ac2bf85ab0b66187c01d80370c720e3401c403b8266038a01cc0031d1a0e9201bc0030e5606f403887168057000c00486070c4604b4019802b0b2607dc0dc82188057000c31c893b0e2605d40de401b80320b24010800504920bf459482270de214642be846508c60af400d85d30c4604b481a401b88c611942c1858d0b1e15f401080ad16521464015828f006e034414d812d04ca3054283801b065500de2c7857d015a02fc0768519001202946b3870701ae222c30e81c50063012402981d3017900ae30380e304c21f22002c2c90a32006459486f10ee613b4275842308ca118c2e785e10bc6128c00280218456296c3e488ba800b000c15e858d0b1e0b1c12482fd044e03b4004800501a2084c10a80210aee136406781bc8043006c192832b0745006e3958357002a055a002c2bd0afa0b241638249001202944308d67000a00840ba80090035008600480710037000c024805301d6100423e8a9a800b000c3338005000e1cac0de843705720c441cf828f04aa0124564854f06d629fa002c57d0b1a0e3c1cd800501c5006628c8009003200e437880210056415c346801b097d00ae28c805b004304ac09b84228033006401082c5007a1bc4124808d0a320024018802b105a027c794846509d900ae00485f70b5600ac37984248057000c28c8c15043216ac2fb8e6f1ea6058401581f30bc200bc1df81bc8063146401881c1182900c601086f1003209240468009006e20b40248519032e00f401f802f014a00c40dd803a807f028402b81cc8077002406580068063000c01e842300ae02840178b0d0e560442010c1970de20064124808d014a14640048607046601240108c15084620b402b8dab1112379404080310b66066477783150b9a0bfc11d803b012209a4071403181da))) (q (q (ReplayFast.packedGroup 6 0x1c1e9811700d9003628c8009001602c42f48d671436146c024822d000200143b987030076003476b8207000e021403683f7022d00360588c1f0012146460a85e91ace286c28d803311ce16ac2fb900501c21dcc2f084df001a24fc00787230e4a02a2007c5ab0bee40143e7815302a2088c1c38dae801b137c2f080b1183e00242f48d671436146c2d585f7200a08b43b9844f1d0618c4006806102a500362d5853b0c0e09cc0328daf049a4182005c001000a04fa000c00b001a000428c861d0292000430e800b001e03b400685190b9e415400280a505a60204055802f041a038c354869b0035002e00680010ba6173c0028519001613a42c7861d03fa0b4c0a28012801700f400685190002173c82a85f7045200143b98057003a0a2c381800b05a61b94120802f016e0fe40b980810e56021c28d82b90445007601e800f0146028402484f30a3600c2007c009000217dc5ce85cf0a3211742d88f530dea121a006c009000217dc5ce85cf001a3bb482b8512801b003400780178a3604dc00b400f80120034143872c801b003428d800f025a005a007c00d0a32000430e8146801b002402180db015a146400080a50c3a0372000c00900020074013800d000a146400787028043082c777400f803a0004002802101fa0b4c004800107b61ba4372801d001e181c1fc802501010086002802c803b003c000800d045200143b980090c0e146c07b904b0dca1ba41ed801f026204b410a8b2905a60fe4012801d048208fc01040258452083412380218412096a00fc51b002f03e4036400f8002002400780f30042000400680050a32002a007c001001a001428c800900f2002e381834305a50006007800100b60004052800f001a001428c8703001608a430382d3018a01cc1cc835d076a00f42c784650316004a000c017001e003400285190e061ba4372800b0452002428d800105a6050c0a283d906ba025404c861f03ba08d46e6815d048a007a000c25900020ffc1148607018202bc12281be802f003c00680050a321c0c0048017004a096401580ed01c61a6c04540258dca001428c82d3028605141cc83d9042a11741854017801e003400285190e061b94052801705a603141cc83d908ba2bba00bc05b001f002c0078d291cc20094005800f03b2146c00680050a321c0c37486e5045200243038241005e08fc12d80810946005a001c0030139013e001804e80ef000c03b408580062b2203fc00311f501f6001855080eb000c2ae406d8006153a033c00310e1018600186b080bf000c0bc40598006078202ac00303790146001877c808f000c10e403f800629fa01cc003158d00de001898a806b000c52a403180062752012c003074900560018a9a801f003400285190e061b940058229004a090411f800f09d2023c11a400f800600c4005800d000a146438186e904520094036853f048206fc11f802f0dca1dcc00486070bc6128c26f800f0092096400a872b161a0ae420983bd010e0cb438980350b26187c4788111014900d6001819b0741005600182290aee0f8c00a8daf02062652018c003004a003459480991516015410c40258006003400285190e061ba4372800b04521dcc004802508ba16c47768487173a19c43c28173064e0c8c2098994804b003400285190e06002c0188025042a3bba012c0030ee6009437486e504521464303801d07fa08345fc81bf02e6176c2f18323001e265412c8413028a042430f83ca804b000c28c83ff0dd21b9411487730286051c12c8215003a08340df817305b200942f18bf8806303b40068031006a1a6c0714035814a03b400d80e280630014004803d15de036c016c01305a5006e03a81348017003428c80050ee6002430387030dca1ba400d82d305220a7431283450afa160c232845d001602ec31185e716e22e2c2bb802d0a32146c10580a5013e0312016c00505a614640098143042a028c017801e8037000c002877300120f7400d90bf0a36034a00dc003001a1dcc004801b005603b46e680e30d3600b4396851b026e10440e88cf4805b000c28c8773005a146c2088038805b000c0718009014a4124075402b80862ca45458c13026e036a00dc003005e06f2006c5190012006c0068029094600ac052802d0516048c062402d8cca1aa416b868709d900ae001800d005212842f185e10bb6002400d86650a3208a43b986070a36239c354828b07fe050c4d780af02e600bc00781bc80531464412400d8dea000c28c800d005202dc01586231dde15f478483d92116004c0408de5021d00ae014800d003614643038013010207cc07e81fb005617841ae8625048e0cbc0a0402b8cca415427386a90b0609740174029805200141694029801a0024013c04316c10036001851b001a04b403e402180860382006c0050a32146c00d87730c0e0b4c006878b02920854144801c803f000c0038773009d0076001800700120da4027400d81ee199400e86a915ee0ebc82a82470bc6003406c401d87ca090c039835d003e019a00dc6650a32001400486a708ba16c454586f509ce13b42f184a300360b4c1ae801d026203dc006802c803b1bd428c845d09ce0014004844b045209c454584ed0946006c16986250026020419180b48037010c09680da800b1bec00240198a02039a007c00307820efc1948412800b) (ReplayFast.packedGroup 5 0x14024877301be01b40e480390bde003c076859f0c2a20ec6088e3d007e00341a3907d0db201fc03e80ef00d1003e00783d30092003401a877301be01b40e480391066126441d8803182238f40f581ed007e0614077873f10aa01f2007c049001a0d1c01a877301be01b40e480390c1601dc53a8833093200dc41d88031822205c29d8e3d007e1cfc83e819d14021b6442a845500fa3ce402680bc801b01243b980df00da00e40068047006e0dec074805f01350036024800d071e00fa006c7730092037c03681c91c8200e2002c7730092037c03681c907a607b407480050135002e28f8c1518f5001600687731d0201f401c80df0bde00c40e4800b000900363b980df00aa00c401c805f071e0142005c5f500721684005400583ce3a0470d80bd00fa1b64077800500d203b2005cb5b107620f440b84f501de361c71d8f3b09a10016018860f00ea182c03b804d100612641c7800680030014000800b001a029400b8642801b0034076810b0016000400285190012190c2d8845d11a20332006c46b0216002c00080050012003400780110e5a190a008c091033d003e000800500b6190a006c46b02164274321400b802603b4006804900020014004800b0b2a16cc0298643017e0074052851b00da02f401b806703921162005c00f0016139423285830b1a163c372800d000200143b9860700821bd401d8e1504c239841c68007072a013a005c0050002190c007851900160e6400d80d10a3600443b986e90522064c372800d045a181c37a803b003e008c39586730095008e1c6831b02be176c4ca83870219007e1118ec704ca13a403285db132a01742c9401b800a0004321800f0dd2002c004808100de1bd401d8265071a0532008c013001a00240084013801a00040028519001211742d8851310d60114321400f801a002c1168519001e004c00d8021003e03b4225845d0b62377c7378a8b04e2422c03880b4803f002c00d800d0a32012400780130042014c05280090031006e005800f00260204052800d009208b428c80090b9e139c2758f530afa119405b80ed0c3a006c00ec053003302f400c80368037199c7b081710045003e007861d003d003e28d804900be001428c800b0002003c1ae864301a2412c34b851b001a01243b980090c3e08540968b3700a626342768455022614dc30187331eca01b40c48036801f139c275857d0c4604b4321400d8002001428c8009182a16ac00685131bbe1bd47378643025a3a8a006c001000a190c28c85f70b5630540058049045a002405890050bd203840198d6711ce146c50d800d0dea12ac01484ed097e1894232816f010e)) (q (ReplayFast.packedGroup 4 0x1ccc0068039000201f4003800b006e002405e820f128e200c0b18ca501da36c400183d307e637cc01f4003800a044c024800d0072002405e8007128e200c000807d0e66002c01b8163194a03b4063876910fe22046cd8e1f08b610bc6be80e321ba00fc85c801500060402005c531001202f424a80010b660854777805f0ba60a1474780c707a60394724845508ae03b404b800b12f5001e04d8049001a00e40028009017a000403e84f7019201640898007085e004c6aa4007800a044c024800d0072000403e8009017a026c003800f09ee1c1c0ac8e5d00221eb2007c049001a00e40028009017a000403e8495013613dc08987330039001e04d80170092003401c8005001202f4000807d09ee125402c81130e66200c29b800f01da14ac00c803714f2058c003801b003b171c3b1401b809239743d687b10f12385c3a78003109a03ec01f40198042174c14283d30105005e024800d0072001400480bd0192000403e811300da072425e867f00c61eb4407882100d6200c7d5909b1cfa14dc2cd8037085e019c00385b30a560e3c244803f08aa041a009c80f0023205c5b4400f8092003401c8009017a000403e84f70192112400c857100f50036002860f01a9001602487730072037c2f7806d0392003c076859f0c2a20ec6088e3d007e) (ReplayFast.packedGroup 0 0x24800502261ccc0068039000201f400180c300d9000e02480050226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27043 : (runProg 6 (evenMask 217) (s27043,get4 s27043 0) p27043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h62 h64 h78 h87 h88 h92 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s27043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z5366,Z774,Z774⟩,⟨Z1608,Z6787,Z1608,Z1608⟩,(R u45 (R u43 Z2393 43) 45)⟩,⟨⟨Z172,Z3883,Z172,Z172⟩,⟨Z1019,Z5671,Z1019,Z1019⟩,⟨Z1875,Z7018,Z1875,Z1875⟩,(R u49 Z2591 49)⟩,⟨⟨Z348,(R (R Z4582 u62 62) u126 126),Z348,Z348⟩,⟨(R u23 Z1204 23),Z6008,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2062,Z7398,Z2062,Z2062⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R Z510 u78 78),(R (R Z5010 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1398,Z6360,Z1398,Z1398⟩,(R u107 Z2230 107),Z3320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z829 u78 78),(R (R Z5406 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u128 (R u92 Z1670 92) 128),Z6834,(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,(R u128 Z2481 128)⟩,⟨⟨Z190,(R (R Z4115 u62 62) u126 126),Z190,Z190⟩,⟨Z1096,(R (R Z5723 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u109 Z1930 109),(R Z7115 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2661 120)⟩,⟨⟨(R Z374 u16 16),(R (R Z4686 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1286,Z6080,Z1286,Z1286⟩,⟨(R u120 Z2087 120),Z7468,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R Z2971 u62 62)⟩,⟨⟨(R u107 Z554 107),Z5197,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u92 Z1462 92) u124 124),Z6428,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u60 (R u43 Z2248 43) 60),Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,(R (R Z5501 u62 62) u126 126),Z922,Z922⟩,⟨Z1772,Z6910,Z1772,Z1772⟩,(R u113 Z2518 113)⟩,⟨⟨(R u14 Z249 14),(R (R Z4361 u62 62) u126 126),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u30 Z1115 30),Z5773,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1988,Z7246,Z1988,Z1988⟩,Z2731⟩,⟨⟨Z401,(R (R Z4797 u62 62) u126 126),Z401,Z401⟩,⟨(R u30 Z1324 30),Z6160,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7575 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u92 Z608 92),Z5248,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1517 u94 94),(R Z6488 u88 88),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 Z2307 45),Z3467⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z985 u87 87),Z5632,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1819 107),(R Z6947 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2550 113)⟩,⟨⟨(R Z298 u78 78),Z4467,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1154 23),(R (R Z5868 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2035,(R Z7328 u16 16),Z2035,Z2035⟩,(R u23 Z2807 23)⟩,⟨⟨(R u14 Z471 14),(R (R Z4903 u62 62) u126 126),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1381 u28 28),(R Z6261 u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,Z7804,Z2206,Z2206⟩,Z3211⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R (R Z5301 u62 62) u126 126),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨(R u23 Z1581 23),(R Z6736 u88 88),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u109 Z2325 109),Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,Z5373,Z809,Z809⟩,⟨Z1617,Z6798,Z1617,Z1617⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨Z177,(R (R Z3966 u62 62) u126 126),Z177,Z177⟩,⟨(R u92 Z1030 92),(R (R Z5691 u62 62) u126 126),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1885,(R Z7054 u16 16),Z1885,Z1885⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z352 u87 87),Z4596,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1213,Z6032,Z1213,Z1213⟩,⟨(R Z2075 u56 56),(R Z7411 u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u49 Z2911 49)⟩,⟨⟨(R u43 Z519 43),Z5015,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1412,Z6384,Z1412,Z1412⟩,(R u107 Z2236 107),Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5417 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6863,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2499 49)⟩,⟨⟨(R u1 Z201 1),(R (R Z4245 u62 62) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1101,(R (R Z5745 u62 62) u126 126),Z1101,Z1101⟩,⟨Z1950,(R (R Z7176 u16 16) u88 88),Z1950,Z1950⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z379 u16 16),(R (R Z4704 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1293,(R Z6108 u16 16),Z1293,Z1293⟩,⟨(R u120 Z2091 120),(R Z7506 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z559,Z5202,Z559,Z559⟩,⟨Z1466,Z6440,Z1466,Z1466⟩,(R u60 (R u43 Z2252 43) 60),Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,(R (R Z5596 u62 62) u126 126),Z927,Z927⟩,⟨Z1777,(R Z6918 u16 16),Z1777,Z1777⟩,Z2522⟩,⟨⟨(R u14 Z262 14),Z4422,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1140,(R (R Z5788 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1993,(R (R Z7295 u16 16) u88 88),Z1993,Z1993⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨(R Z405 u88 88),(R (R Z4836 u62 62) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u92 Z1335 92),Z6184,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2177,(R Z7663 u88 88),Z2177,Z2177⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5257,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u30 (R u14 Z1527 14) 30),Z6676,(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,(R u45 Z2312 45),Z3493⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨Z990,(R (R Z5641 u62 62) u126 126),Z990,Z990⟩,⟨Z1833,Z6966,Z1833,Z1833⟩,(R u113 Z2554 113)⟩,⟨⟨(R u23 Z308 23),(R (R Z4505 u62 62) u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1158 23),(R Z5968 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2044,(R (R Z7339 u16 16) u88 88),Z2044,Z2044⟩,(R u120 Z2819 120)⟩,⟨⟨(R u14 Z478 14),(R (R Z4935 u62 62) u126 126),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1385 u28 28),Z6296,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u43 Z2216 43),(R Z3236 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5312 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1585,Z6758,Z1585,Z1585⟩,Z2329,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,Z5383,Z813,Z813⟩,⟨(R Z1622 u87 87),Z6810,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R Z2456 u64 64)⟩,⟨⟨Z181,(R (R Z4042 u62 62) u126 126),Z181,Z181⟩,⟨Z1042,Z5697,Z1042,Z1042⟩,⟨Z1889,(R Z7065 u16 16),Z1889,Z1889⟩,(R u113 Z2616 113)⟩,⟨⟨Z357,Z4624,Z357,Z357⟩,⟨Z1254,Z6048,Z1254,Z1254⟩,⟨Z2079,(R Z7426 u88 88),Z2079,Z2079⟩,(R u113 Z2930 113)⟩,⟨⟨(R u43 Z528 43),(R (R Z5034 u62 62) u126 126),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1444 92),(R Z6402 u88 88),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u107 Z2240 107),Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,(R (R Z5452 u62 62) u126 126),Z883,Z883⟩,⟨Z1742,Z6871,Z1742,Z1742⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z226 65),Z4252,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,Z5756,Z1107,Z1107⟩,⟨Z1962,Z7191,Z1962,Z1962⟩,(R u113 Z2708 113)⟩,⟨⟨Z384,(R (R Z4749 u62 62) u126 126),Z384,Z384⟩,⟨Z1304,Z6120,Z1304,Z1304⟩,⟨(R u120 Z2095 120),Z7547,(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z2999⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5216,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1471 30),(R Z6464 u88 88),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u107 Z2273 107),Z3454⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,Z5609,Z933,Z933⟩,⟨Z1781,(R Z6925 u16 16),Z1781,Z1781⟩,(R u49 Z2526 49)⟩,⟨⟨Z285,Z4442,Z285,Z285⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5826 u62 62) u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2008,(R Z7303 u16 16),Z2008,Z2008⟩,(R u120 Z2773 120)⟩,⟨⟨(R u65 Z434 65),Z4859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,Z6226,Z1342,Z1342⟩,⟨Z2195,(R Z7673 u88 88),Z2195,Z2195⟩,(R u45 Z3117 45)⟩,⟨⟨(R u45 Z631 45),Z5270,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R u30 Z1541 30) u62 62),Z6718,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,(R u109 Z2316 109),Z3500⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨Z996,(R (R Z5652 u62 62) u126 126),Z996,Z996⟩,⟨Z1847,(R Z6975 u88 88),Z1847,Z1847⟩,(R u113 Z2558 113)⟩,⟨⟨Z328,Z4512,Z328,Z328⟩,⟨(R u23 Z1163 23),Z5978,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2049,(R Z7351 u16 16),Z2049,Z2049⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z499,Z4960,Z499,Z499⟩,⟨(R u92 Z1389 92),Z6320,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u43 Z2222 43),Z3263⟩,⟨⟨Z750,Z5347,Z750,Z750⟩,⟨(R u23 Z1589 23),(R Z6773 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u45 Z2334 45),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z824 u78 78),Z5396,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6823 u88 88),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z186,Z4088,Z186,Z186⟩,⟨(R Z1090 u87 87),Z5711,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1913,Z7101,Z1913,Z1913⟩,(R u60 Z2642 60)⟩,⟨⟨Z365,(R (R Z4667 u62 62) u126 126),Z365,Z365⟩,⟨Z1279,(R Z6056 u88 88),Z1279,Z1279⟩,⟨(R u120 Z2083 120),(R Z7431 u88 88),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2946⟩,⟨⟨(R u107 Z545 107),(R (R Z5049 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1451 92),Z6420,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u43 Z2244 43),Z3394⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R (R Z5486 u62 62) u126 126),Z907,Z907⟩,⟨Z1768,(R Z6889 u88 88),Z1768,Z1768⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4305 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,Z5767,Z1111,Z1111⟩,⟨Z1976,(R Z7232 u88 88),Z1976,Z1976⟩,(R u113 Z2719 113)⟩,⟨⟨Z392,Z4787,Z392,Z392⟩,⟨(R u30 Z1312 30),Z6140,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7571 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u92 Z597 92),Z5242,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1513 u94 94),(R Z6476 u88 88),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 Z2299 45),Z3462⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z954 23),(R (R Z5623 u62 62) u126 126),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u43 Z1792 43),Z6933,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2530 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4463 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1150 23),(R (R Z5845 u62 62) u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2021,(R Z7313 u16 16),Z2021,Z2021⟩,Z2787⟩,⟨⟨Z459,(R (R Z4881 u62 62) u126 126),Z459,Z459⟩,⟨Z1353,(R Z6242 u16 16),Z1353,Z1353⟩,⟨Z2202,(R Z7683 u88 88),Z2202,Z2202⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z660 109),(R (R Z5283 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1577 23),Z6726,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u109 Z2321 109),Z3553⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,⟨Z1005,Z5662,Z1005,Z1005⟩,⟨Z1856,(R Z6979 u88 88),Z1856,Z1856⟩,(R u49 Z2577 49)⟩,⟨⟨Z335,(R (R Z4547 u62 62) u126 126),Z335,Z335⟩,⟨(R u23 Z1168 23),Z5997,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2054,(R Z7380 u16 16),Z2054,Z2054⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R Z506 u78 78),Z4996,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1393 92),Z6350,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u107 Z2226 107),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z756,Z5356,Z756,Z756⟩,⟨Z1599,Z6779,Z1599,Z1599⟩,(R u109 Z2357 109),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z5368,Z775,Z775⟩,⟨Z1610,Z6788,Z1610,Z1610⟩,(R u45 (R u43 Z2394 43) 45)⟩,⟨⟨Z173,Z3884,Z173,Z173⟩,⟨(R u92 Z1023 92),(R (R Z5678 u62 62) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1879,Z7022,Z1879,Z1879⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z349 u87 87),(R (R Z4584 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1206 23),Z6012,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2064,(R Z7399 u88 88),Z2064,Z2064⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R Z511 u78 78),Z5012,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1399,Z6372,Z1399,Z1399⟩,(R u107 Z2232 107),Z3321⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5407,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1678,Z6856,Z1678,Z1678⟩,Z2483⟩,⟨⟨Z191,(R (R Z4116 u62 62) u126 126),Z191,Z191⟩,⟨(R u30 Z1097 30),(R (R Z5730 u62 62) u126 126),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u109 Z1931 109),(R Z7116 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2666 120)⟩,⟨⟨(R Z375 u16 16),(R (R Z4687 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1287,Z6084,Z1287,Z1287⟩,⟨Z2088,Z7474,Z2088,Z2088⟩,Z2982⟩,⟨⟨(R u107 Z556 107),Z5198,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u92 Z1463 92) u124 124),Z6430,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,(R u43 Z2249 43),Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,(R (R Z5508 u62 62) u126 126),Z923,Z923⟩,⟨Z1774,Z6913,Z1774,Z1774⟩,(R u113 Z2519 113)⟩,⟨⟨(R u14 Z256 14),(R (R Z4362 u62 62) u126 126),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1127,(R (R Z5777 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1990,Z7281,Z1990,Z1990⟩,Z2734⟩,⟨⟨(R Z402 u88 88),Z4798,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u30 Z1325 30),(R Z6169 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2155,Z7608,Z2155,Z2155⟩,(R Z3047 u124 124)⟩,⟨⟨(R u92 Z610 92),Z5252,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1518,Z6612,Z1518,Z1518⟩,(R u45 Z2309 45),Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,(R (R Z5636 u62 62) u126 126),Z986,Z986⟩,⟨(R u107 Z1827 107),Z6954,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2551 113)⟩,⟨⟨(R Z299 u78 78),Z4468,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1155 23),Z5903,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2038,(R (R Z7335 u16 16) u88 88),Z2038,Z2038⟩,(R u120 Z2815 120)⟩,⟨⟨(R u14 Z472 14),Z4922,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1382 u28 28),(R Z6264 u16 16),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2212 43),Z7820,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z5302,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1582,Z6742,Z1582,Z1582⟩,(R u109 Z2326 109),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,Z5374,Z810,Z810⟩,⟨(R Z1619 u87 87),Z6800,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u109 (R u107 Z2420 107) 109)⟩,⟨⟨Z178,Z3976,Z178,Z178⟩,⟨Z1031,Z5692,Z1031,Z1031⟩,⟨Z1886,(R Z7055 u16 16),Z1886,Z1886⟩,(R u113 Z2612 113)⟩,⟨⟨Z353,Z4600,Z353,Z353⟩,⟨Z1215,(R Z6037 u16 16),Z1215,Z1215⟩,⟨Z2076,Z7417,Z2076,Z2076⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z521 43),(R (R Z5019 u62 62) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1440 92),Z6388,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u107 Z2237 107),Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5438,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6864,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2505 49)⟩,⟨⟨Z218,(R (R Z4246 u62 62) u126 126),Z218,Z218⟩,⟨(R u30 Z1103 30),(R (R Z5752 u62 62) u126 126),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1955,(R Z7180 u16 16),Z1955,Z1955⟩,(R u49 Z2682 49)⟩,⟨⟨Z380,(R (R Z4730 u62 62) u126 126),Z380,Z380⟩,⟨Z1296,Z6112,Z1296,Z1296⟩,⟨(R u120 Z2092 120),(R Z7507 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z565,Z5203,Z565,Z565⟩,⟨(R u30 Z1467 30),Z6442,(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u107 Z2269 107),Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,Z5597,Z930,Z930⟩,⟨Z1778,(R Z6919 u16 16),Z1778,Z1778⟩,(R u49 Z2523 49)⟩,⟨⟨Z276,Z4426,Z276,Z276⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5805 u62 62) u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1994,(R Z7296 u16 16),Z1994,Z1994⟩,(R u120 Z2763 120)⟩,⟨⟨(R u1 Z414 1),Z4837,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1336 92),(R Z6188 u88 88),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2178,(R Z7667 u88 88),Z2178,Z2178⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5258,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u30 (R u14 Z1531 14) 30),Z6696,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,(R u109 Z2313 109),Z3495⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z992,Z5642,Z992,Z992⟩,⟨Z1837,Z6967,Z1837,Z1837⟩,(R u113 Z2555 113)⟩,⟨⟨Z309,(R (R Z4506 u62 62) u126 126),Z309,Z309⟩,⟨(R u23 Z1159 23),Z5972,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2046,(R (R Z7341 u16 16) u88 88),Z2046,Z2046⟩,(R u120 Z2821 120)⟩,⟨⟨Z488,Z4936,Z488,Z488⟩,⟨Z1386,Z6298,Z1386,Z1386⟩,(R u43 Z2217 43),Z3237⟩,⟨⟨(R Z747 u16 16),(R (R Z5325 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1586 23),Z6762,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u45 Z2330 45),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z820,Z5385,Z820,Z820⟩,⟨(R Z1623 u87 87),Z6812,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R Z2457 u16 16)⟩,⟨⟨Z182,(R (R Z4044 u62 62) u126 126),Z182,Z182⟩,⟨Z1076,(R (R Z5700 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1890,(R Z7070 u88 88),Z1890,Z1890⟩,(R u113 Z2617 113)⟩,⟨⟨Z359,Z4628,Z359,Z359⟩,⟨Z1255,Z6050,Z1255,Z1255⟩,⟨Z2080,(R Z7428 u88 88),Z2080,Z2080⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z531 43),(R (R Z5040 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1445 92),(R Z6404 u88 88),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u107 Z2241 107),Z3357⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z904,(R (R Z5462 u62 62) u126 126),Z904,Z904⟩,⟨Z1754,Z6872,Z1754,Z1754⟩,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z227 65),Z4262,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R (R Z5759 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1965,Z7194,Z1965,Z1965⟩,(R u113 Z2713 113)⟩,⟨⟨Z386,Z4768,Z386,Z386⟩,⟨Z1305,(R Z6122 u88 88),Z1305,Z1305⟩,⟨Z2097,Z7552,Z2097,Z2097⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R Z589 u28 28),(R (R Z5220 u62 62) u126 126),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1503,(R Z6466 u88 88),Z1503,Z1503⟩,(R u107 Z2275 107),Z3455⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,Z5610,Z934,Z934⟩,⟨Z1782,(R Z6926 u16 16),Z1782,Z1782⟩,(R u49 Z2527 49)⟩,⟨⟨Z286,Z4450,Z286,Z286⟩,⟨(R Z1146 u94 94),(R (R Z5830 u62 62) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2017,(R Z7305 u16 16),Z2017,Z2017⟩,(R u120 Z2776 120)⟩,⟨⟨(R u65 Z437 65),(R (R Z4866 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1347 92),(R Z6236 u16 16),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2197,(R Z7675 u88 88),Z2197,Z2197⟩,(R u45 Z3119 45)⟩,⟨⟨(R u45 Z634 45),Z5271,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,(R Z6719 u88 88),Z1572,Z1572⟩,(R u109 Z2317 109),Z3536⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨Z999,Z5653,Z999,Z999⟩,⟨Z1849,(R Z6976 u88 88),Z1849,Z1849⟩,Z2574⟩,⟨⟨Z330,Z4514,Z330,Z330⟩,⟨(R u23 Z1164 23),Z5980,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2050,(R Z7371 u16 16),Z2050,Z2050⟩,(R u120 Z2869 120)⟩,⟨⟨Z500,Z4961,Z500,Z500⟩,⟨(R u92 Z1390 92),Z6328,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u43 Z2223 43),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z752,(R (R Z5350 u62 62) u126 126),Z752,Z752⟩,⟨(R u23 Z1590 23),(R Z6774 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u45 (R u14 Z2336 14) 45),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z825 u78 78),Z5398,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u92 Z1657 92),(R Z6824 u88 88),(R u92 Z1657 92),(R u92 Z1657 92)⟩,Z2474⟩,⟨⟨Z187,Z4092,Z187,Z187⟩,⟨(R Z1091 u87 87),(R (R Z5715 u62 62) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1918 109),(R Z7111 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 Z2648 60)⟩,⟨⟨Z366,(R (R Z4668 u62 62) u126 126),Z366,Z366⟩,⟨Z1281,Z6060,Z1281,Z1281⟩,⟨Z2084,Z7436,Z2084,Z2084⟩,(R u60 Z2949 60)⟩,⟨⟨(R u107 Z547 107),(R (R Z5056 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1453 92),Z6422,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u60 (R u43 Z2245 43) 60),Z3395⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R Z5492 u62 62) u126 126),Z908,Z908⟩,⟨Z1769,Z6895,Z1769,Z1769⟩,(R u113 Z2513 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4306 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1112 30),Z5768,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1979,(R Z7234 u88 88),Z1979,Z1979⟩,(R u113 Z2720 113)⟩,⟨⟨Z394,Z4788,Z394,Z394⟩,⟨(R u30 Z1313 30),Z6148,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7572 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z602,(R (R Z5245 u62 62) u126 126),Z602,Z602⟩,⟨(R Z1514 u94 94),(R Z6478 u88 88),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 Z2300 45),Z3463⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z960,Z5624,Z960,Z960⟩,⟨Z1807,(R Z6934 u88 88),Z1807,Z1807⟩,(R u49 Z2531 49)⟩,⟨⟨(R Z295 u78 78),(R (R Z4464 u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1151 23),(R (R Z5852 u62 62) u126 126),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2022,(R (R Z7320 u16 16) u88 88),Z2022,Z2022⟩,(R u23 Z2802 23)⟩,⟨⟨(R u14 Z460 14),(R (R Z4887 u62 62) u126 126),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1358 u94 94),(R Z6244 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2203,Z7797,Z2203,Z2203⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z663 109),Z5284,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R Z6732 u16 16),Z1578,Z1578⟩,(R u109 Z2322 109),Z3555⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨Z1008,Z5664,Z1008,Z1008⟩,⟨Z1859,(R Z6980 u88 88),Z1859,Z1859⟩,(R u49 Z2578 49)⟩,⟨⟨Z341,(R (R Z4548 u62 62) u126 126),Z341,Z341⟩,⟨(R u23 Z1169 23),Z5998,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2056,(R Z7381 u16 16),Z2056,Z2056⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z507 u78 78),Z4997,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1394 92),Z6352,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u107 Z2227 107),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨Z758,(R (R Z5361 u62 62) u126 126),Z758,Z758⟩,⟨Z1601,Z6780,Z1601,Z1601⟩,(R u109 Z2360 109),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z776,(R (R Z5371 u62 62) u126 126),Z776,Z776⟩,⟨Z1611,Z6793,Z1611,Z1611⟩,(R u45 (R u43 Z2395 43) 45)⟩,⟨⟨Z175,Z3885,Z175,Z175⟩,⟨(R u92 Z1024 92),(R (R Z5685 u62 62) u126 126),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1882,Z7032,Z1882,Z1882⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z350 u87 87),Z4586,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1207 23),Z6016,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2067,Z7405,Z2067,Z2067⟩,(R u49 Z2902 49)⟩,⟨⟨Z512,Z5013,Z512,Z512⟩,⟨Z1403,Z6376,Z1403,Z1403⟩,(R u107 Z2233 107),Z3322⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5410 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6857,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2492 49)⟩,⟨⟨Z192,Z4202,Z192,Z192⟩,⟨Z1098,(R (R Z5736 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1939,(R Z7173 u16 16),Z1939,Z1939⟩,(R u120 Z2667 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z4688 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1290,Z6086,Z1290,Z1290⟩,⟨(R u120 Z2089 120),(R Z7489 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z2992⟩,⟨⟨(R u107 Z557 107),Z5200,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 Z1464 92) u124 124),Z6434,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,(R u60 (R u43 Z2250 43) 60),Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,Z5592,Z924,Z924⟩,⟨Z1775,Z6915,Z1775,Z1775⟩,(R u113 Z2520 113)⟩,⟨⟨(R u14 Z258 14),(R (R Z4363 u62 62) u126 126),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1128,Z5778,Z1128,Z1128⟩,⟨Z1991,Z7288,Z1991,Z1991⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R Z403 u88 88),(R (R Z4811 u62 62) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u30 Z1326 30),Z6180,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2175,Z7623,Z2175,Z2175⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z613,Z5253,Z613,Z613⟩,⟨(R u30 (R u14 Z1522 14) 30),Z6620,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,(R u45 Z2310 45),Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u87 87),Z5637,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),(R Z6959 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2552 113)⟩,⟨⟨Z300,Z4480,Z300,Z300⟩,⟨(R u23 Z1156 23),Z5956,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2041,(R (R Z7337 u16 16) u88 88),Z2041,Z2041⟩,(R u120 Z2816 120)⟩,⟨⟨Z475,Z4924,Z475,Z475⟩,⟨(R Z1383 u28 28),(R Z6281 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2213 43),Z7824,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5305 u62 62) u126 126),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u23 Z1583 23),(R Z6748 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u109 Z2327 109),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z5380 u62 62) u126 126),Z811,Z811⟩,⟨(R Z1620 u87 87),Z6801,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨Z179,Z4016,Z179,Z179⟩,⟨(R u92 Z1035 92),Z5693,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1887,(R (R Z7056 u16 16) u88 88),Z1887,Z1887⟩,(R u113 Z2613 113)⟩,⟨⟨Z354,(R (R Z4616 u62 62) u126 126),Z354,Z354⟩,⟨Z1218,(R Z6040 u16 16),Z1218,Z1218⟩,⟨Z2077,Z7418,Z2077,Z2077⟩,(R u113 Z2924 113)⟩,⟨⟨(R u43 Z522 43),Z5023,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1441 92),Z6392,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u107 Z2238 107),Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5441 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6869,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4247 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1104 30),Z5753,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1956,(R Z7182 u16 16),Z1956,Z1956⟩,(R u49 Z2688 49)⟩,⟨⟨Z381,(R (R Z4732 u62 62) u126 126),Z381,Z381⟩,⟨Z1299,Z6116,Z1299,Z1299⟩,⟨Z2093,Z7540,Z2093,Z2093⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5206 u62 62) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1468 30),Z6444,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u107 Z2270 107),Z3451⟩⟩,⟨⟨⟨Z87,Z3771,Z87,Z87⟩,⟨Z931,Z5598,Z931,Z931⟩,⟨Z1779,(R (R Z6920 u16 16) u88 88),Z1779,Z1779⟩,(R u49 Z2524 49)⟩,⟨⟨Z277,Z4430,Z277,Z277⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5809 u62 62) u126 126),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1995,(R Z7299 u16 16),Z1995,Z1995⟩,(R u120 Z2764 120)⟩,⟨⟨(R u1 Z420 1),(R (R Z4847 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 Z1337 92),Z6204,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2192,(R Z7668 u88 88),Z2192,Z2192⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5266 u62 62) u126 126),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u30 (R u14 Z1533 14) 30),Z6713,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,(R u109 Z2314 109),Z3496⟩⟩,⟨⟨⟨Z146,Z3860,Z146,Z146⟩,⟨Z993,(R (R Z5645 u62 62) u126 126),Z993,Z993⟩,⟨Z1840,Z6968,Z1840,Z1840⟩,(R u113 Z2556 113)⟩,⟨⟨(R u23 Z310 23),(R (R Z4507 u62 62) u126 126),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1160 23),Z5974,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2047,(R Z7345 u16 16),Z2047,Z2047⟩,(R Z2839 u87 87)⟩,⟨⟨Z489,Z4942,Z489,Z489⟩,⟨(R u92 Z1387 92),Z6300,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u43 Z2218 43),(R u128 Z3239 128)⟩,⟨⟨(R Z748 u16 16),Z5340,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1587 23),(R Z6764 u16 16),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u45 Z2331 45),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,(R (R Z5388 u62 62) u126 126),Z821,Z821⟩,⟨Z1625,(R Z6821 u88 88),Z1625,Z1625⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z184,Z4060,Z184,Z184⟩,⟨Z1077,Z5701,Z1077,Z1077⟩,⟨(R u45 Z1892 45),Z7076,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2626⟩,⟨⟨Z360,(R (R Z4644 u62 62) u126 126),Z360,Z360⟩,⟨Z1275,Z6052,Z1275,Z1275⟩,⟨(R u120 Z2081 120),(R Z7429 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z532 43),Z5042,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1447 92),Z6406,(R u92 Z1447 92),(R u92 Z1447 92)⟩,Z2242,Z3363⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z905,(R (R Z5471 u62 62) u126 126),Z905,Z905⟩,⟨Z1755,(R Z6885 u16 16),Z1755,Z1755⟩,(R u113 Z2510 113)⟩,⟨⟨(R u65 Z231 65),Z4292,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1109 30),Z5761,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1967,Z7200,Z1967,Z1967⟩,(R u113 Z2714 113)⟩,⟨⟨Z388,Z4779,Z388,Z388⟩,⟨Z1306,(R Z6124 u88 88),Z1306,Z1306⟩,⟨Z2102,(R Z7567 u88 88),Z2102,Z2102⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5237,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1506,(R Z6468 u88 88),Z1506,Z1506⟩,(R u107 Z2277 107),Z3458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R (R Z5615 u62 62) u126 126),Z936,Z936⟩,⟨Z1784,(R Z6928 u16 16),Z1784,Z1784⟩,(R u49 Z2528 49)⟩,⟨⟨Z289,(R (R Z4461 u62 62) u126 126),Z289,Z289⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5837 u62 62) u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2018,(R (R Z7308 u16 16) u88 88),Z2018,Z2018⟩,Z2779⟩,⟨⟨(R u65 Z440 65),Z4867,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1348 92),(R Z6240 u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2198,(R Z7676 u88 88),Z2198,Z2198⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z5275 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1574 23),Z6724,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u109 Z2319 109),Z3546⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z1001,Z5657,Z1001,Z1001⟩,⟨Z1850,(R Z6977 u88 88),Z1850,Z1850⟩,Z2575⟩,⟨⟨Z331,Z4520,Z331,Z331⟩,⟨(R u23 Z1166 23),(R Z5982 u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2051,(R Z7372 u16 16),Z2051,Z2051⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z501,(R (R Z4964 u62 62) u126 126),Z501,Z501⟩,⟨(R u92 Z1391 92),Z6332,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u43 Z2224 43),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z753,Z5351,Z753,Z753⟩,⟨Z1591,(R Z6775 u16 16),Z1591,Z1591⟩,(R u45 (R u14 Z2338 14) 45),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z826 u78 78),(R (R Z5401 u62 62) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R Z6826 u88 88),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,(R u128 Z2477 128)⟩,⟨⟨Z188,(R (R Z4113 u62 62) u126 126),Z188,Z188⟩,⟨(R Z1094 u87 87),Z5716,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1924 109),(R Z7112 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2651 u56 56)⟩,⟨⟨Z369,Z4676,Z369,Z369⟩,⟨Z1283,Z6070,Z1283,Z1283⟩,⟨(R u120 Z2085 120),Z7442,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u107 Z548 107),Z5195,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1456 92),Z6424,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u43 Z2246 43),Z3399⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z5494,Z920,Z920⟩,⟨Z1770,(R Z6901 u16 16),Z1770,Z1770⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z239 65),(R (R Z4307 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1113 30),Z5769,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1981,(R Z7236 u88 88),Z1981,Z1981⟩,(R u113 Z2725 113)⟩,⟨⟨Z397,Z4789,Z397,Z397⟩,⟨(R u30 Z1314 30),Z6152,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7573 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u92 Z603 92),Z5246,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1515 u94 94),(R Z6480 u88 88),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 Z2301 45),Z3464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u87 87),(R (R Z5630 u62 62) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1815 107),Z6939,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2532 49)⟩,⟨⟨Z296,Z4465,Z296,Z296⟩,⟨(R u23 Z1152 23),(R (R Z5855 u62 62) u126 126),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2032,(R Z7321 u16 16),Z2032,Z2032⟩,Z2804⟩,⟨⟨(R u14 Z466 14),(R (R Z4892 u62 62) u126 126),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1360,(R (R Z6245 u16 16) u88 88),Z1360,Z1360⟩,⟨Z2204,Z7798,Z2204,Z2204⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z5290 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z6733,Z1579,Z1579⟩,(R u109 Z2323 109),Z3559⟩⟩,⟨⟨⟨Z166,Z3881,Z166,Z166⟩,⟨(R u92 Z1017 92),Z5666,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1862,Z7016,Z1862,Z1862⟩,(R u49 Z2579 49)⟩,⟨⟨Z344,Z4552,Z344,Z344⟩,⟨(R u23 Z1202 23),Z6000,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2058,(R Z7386 u16 16),Z2058,Z2058⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z508 u78 78),(R (R Z5000 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1395 92),(R Z6354 u88 88),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u107 Z2228 107),Z3317⟩,⟨⟨Z772,Z5362,Z772,Z772⟩,⟨Z1602,(R Z6781 u88 88),Z1602,Z1602⟩,(R (R Z2381 u78 78) u126 126),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,Z5372,Z808,Z808⟩,⟨Z1614,(R Z6794 u88 88),Z1614,Z1614⟩,(R u109 (R u107 Z2409 107) 109)⟩,⟨⟨Z176,Z3886,Z176,Z176⟩,⟨(R u92 Z1029 92),Z5688,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1884,(R Z7041 u88 88),Z1884,Z1884⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z351 u87 87),Z4592,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1209 23),Z6020,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R Z2074 u56 56),Z7406,(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R u49 Z2908 49)⟩,⟨⟨(R u43 Z516 43),Z5014,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1404,Z6380,Z1404,Z1404⟩,(R u107 Z2235 107),Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5411,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6858,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2496 49)⟩,⟨⟨Z193,Z4220,Z193,Z193⟩,⟨(R u30 Z1100 30),(R (R Z5741 u62 62) u126 126),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1943,(R Z7174 u16 16),Z1943,Z1943⟩,(R u120 Z2673 120)⟩,⟨⟨(R Z378 u16 16),(R (R Z4701 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1292,Z6092,Z1292,Z1292⟩,⟨Z2090,(R Z7504 u88 88),Z2090,Z2090⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u107 Z558 107),Z5201,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u92 Z1465 92) u124 124),Z6438,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,(R u43 Z2251 43),Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z5593,Z926,Z926⟩,⟨Z1776,(R Z6917 u16 16),Z1776,Z1776⟩,(R u113 Z2521 113)⟩,⟨⟨(R u14 Z261 14),(R (R Z4364 u62 62) u126 126),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1131,(R (R Z5781 u62 62) u126 126),Z1131,Z1131⟩,⟨Z1992,(R Z7294 u16 16),Z1992,Z1992⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z404 u88 88),Z4826,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1327,Z6182,Z1327,Z1327⟩,⟨Z2176,(R Z7635 u88 88),Z2176,Z2176⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z618,(R (R Z5256 u62 62) u126 126),Z618,Z618⟩,⟨(R u30 (R u14 Z1525 14) 30),Z6640,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,(R u45 Z2311 45),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z5638,Z989,Z989⟩,⟨(R u107 Z1830 107),Z6964,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u23 Z303 23),Z4492,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1157 23),Z5960,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2043,(R (R Z7338 u16 16) u88 88),Z2043,Z2043⟩,(R u120 Z2818 120)⟩,⟨⟨(R u14 Z477 14),Z4932,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1384 u28 28),(R Z6284 u16 16),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u43 Z2214 43),(R Z3235 u64 64)⟩,⟨⟨Z724,Z5306,Z724,Z724⟩,⟨Z1584,(R Z6752 u88 88),Z1584,Z1584⟩,(R u109 Z2328 109),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,Z5382,Z812,Z812⟩,⟨Z1621,(R Z6806 u88 88),Z1621,Z1621⟩,Z2435⟩,⟨⟨Z180,Z4020,Z180,Z180⟩,⟨(R Z1038 u88 88),(R (R Z5696 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1888,(R Z7062 u16 16),Z1888,Z1888⟩,(R u113 Z2614 113)⟩,⟨⟨Z356,Z4620,Z356,Z356⟩,⟨(R Z1227 u56 56),Z6044,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2078 120),Z7419,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z525 43),(R (R Z5027 u62 62) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u92 Z1442 92),Z6396,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u107 Z2239 107),Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5442,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z6870,Z1731,Z1731⟩,(R u113 Z2507 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4248 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1106 30),Z5754,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1959,(R Z7185 u16 16),Z1959,Z1959⟩,(R u49 Z2693 49)⟩,⟨⟨Z383,Z4741,Z383,Z383⟩,⟨Z1301,Z6118,Z1301,Z1301⟩,⟨(R u120 Z2094 120),Z7546,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z587 u16 16),Z5207,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1470 30),(R Z6452 u88 88),(R u30 Z1470 30),(R u30 Z1470 30)⟩,(R u107 Z2272 107),Z3452⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z932,(R (R Z5606 u62 62) u126 126),Z932,Z932⟩,⟨Z1780,(R Z6924 u16 16),Z1780,Z1780⟩,(R u49 Z2525 49)⟩,⟨⟨Z283,Z4438,Z283,Z283⟩,⟨(R Z1144 u88 88),(R (R Z5816 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2006,(R Z7302 u16 16),Z2006,Z2006⟩,(R u120 Z2772 120)⟩,⟨⟨Z429,(R (R Z4857 u62 62) u126 126),Z429,Z429⟩,⟨Z1341,Z6220,Z1341,Z1341⟩,⟨Z2193,(R Z7669 u88 88),Z2193,Z2193⟩,Z3105⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5267,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z6717,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,(R u109 Z2315 109),Z3498⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨Z995,Z5646,Z995,Z995⟩,⟨Z1841,(R Z6974 u88 88),Z1841,Z1841⟩,(R u113 Z2557 113)⟩,⟨⟨(R u23 Z320 23),(R (R Z4508 u62 62) u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),Z5976,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2048,(R Z7347 u16 16),Z2048,Z2048⟩,(R u120 Z2867 120)⟩,⟨⟨Z495,(R (R Z4950 u62 62) u126 126),Z495,Z495⟩,⟨(R u92 Z1388 92),(R Z6304 u88 88),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u43 Z2219 43),(R u128 Z3246 128)⟩,⟨⟨(R Z749 u16 16),Z5342,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,(R (R Z6767 u16 16) u88 88),Z1588,Z1588⟩,(R u45 (R u14 Z2333 14) 45),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z823,(R (R Z5395 u62 62) u126 126),Z823,Z823⟩,⟨(R u30 Z1627 30),(R Z6822 u88 88),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z185,Z4076,Z185,Z185⟩,⟨(R Z1089 u87 87),(R (R Z5707 u62 62) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1899 45),(R Z7095 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2628⟩,⟨⟨Z363,(R (R Z4665 u62 62) u126 126),Z363,Z363⟩,⟨Z1276,(R Z6054 u88 88),Z1276,Z1276⟩,⟨Z2082,(R Z7430 u88 88),Z2082,Z2082⟩,Z2942⟩,⟨⟨(R u107 Z542 107),(R (R Z5045 u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1450 92),Z6418,(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R u43 Z2243 43),Z3392⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R (R Z5479 u62 62) u126 126),Z906,Z906⟩,⟨Z1756,Z6888,Z1756,Z1756⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z232 65),Z4294,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1110 30),(R (R Z5766 u62 62) u126 126),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1968,(R Z7230 u88 88),Z1968,Z1968⟩,(R u113 Z2718 113)⟩,⟨⟨Z390,(R (R Z4782 u62 62) u126 126),Z390,Z390⟩,⟨Z1307,Z6128,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7570 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5241,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1507,(R Z6472 u88 88),Z1507,Z1507⟩,(R Z2294 u124 124),Z3460⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z941 23),Z5616,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1789 43),(R Z6930 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2529 49)⟩,⟨⟨Z292,(R (R Z4462 u62 62) u126 126),Z292,Z292⟩,⟨(R u23 Z1149 23),(R (R Z5841 u62 62) u126 126),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2020,(R Z7312 u16 16),Z2020,Z2020⟩,(R Z2785 u126 126)⟩,⟨⟨Z455,(R (R Z4874 u62 62) u126 126),Z455,Z455⟩,⟨(R u92 Z1349 92),(R Z6241 u16 16),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2201,(R Z7678 u88 88),Z2201,Z2201⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),Z5276,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,Z6725,Z1576,Z1576⟩,(R u109 Z2320 109),Z3547⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z1002,(R (R Z5661 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1853,(R Z6978 u88 88),Z1853,Z1853⟩,(R u49 Z2576 49)⟩,⟨⟨Z333,(R (R Z4546 u62 62) u126 126),Z333,Z333⟩,⟨(R u23 Z1167 23),(R Z5984 u88 88),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2053,(R Z7377 u16 16),Z2053,Z2053⟩,(R u120 Z2872 120)⟩,⟨⟨Z505,(R (R Z4989 u62 62) u126 126),Z505,Z505⟩,⟨(R u92 Z1392 92),Z6340,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u43 Z2225 43),(R u128 Z3300 128)⟩,⟨⟨Z755,Z5355,Z755,Z755⟩,⟨(R u23 Z1592 23),(R Z6777 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u109 Z2356 109),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z827 u78 78),Z5402,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u128 Z1661 128),Z6833,(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u128 Z2480 128)⟩,⟨⟨Z189,(R (R Z4114 u62 62) u126 126),Z189,Z189⟩,⟨Z1095,Z5719,Z1095,Z1095⟩,⟨(R u109 Z1925 109),(R Z7113 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2660 120)⟩,⟨⟨Z372,(R (R Z4685 u62 62) u126 126),Z372,Z372⟩,⟨Z1284,Z6072,Z1284,Z1284⟩,⟨Z2086,Z7464,Z2086,Z2086⟩,(R u60 Z2962 60)⟩,⟨⟨(R u107 Z551 107),Z5196,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u92 Z1461 92) u124 124),Z6426,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,(R u43 Z2247 43),Z3403⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,(R (R Z5497 u62 62) u126 126),Z921,Z921⟩,⟨Z1771,(R Z6905 u88 88),Z1771,Z1771⟩,(R u113 Z2516 113)⟩,⟨⟨Z247,Z4318,Z247,Z247⟩,⟨Z1114,(R (R Z5772 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1982,Z7240,Z1982,Z1982⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z400 u88 88),Z4792,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1317,Z6156,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7574 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u92 Z605 92),Z5247,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1516 u94 94),(R Z6484 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 Z2306 45),Z3465⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u87 87),Z5631,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1818 107),Z6942,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2549 113)⟩,⟨⟨(R Z297 u78 78),Z4466,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1153 23),(R (R Z5862 u62 62) u126 126),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2034,(R Z7324 u16 16),Z2034,Z2034⟩,(R u23 Z2805 23)⟩,⟨⟨(R u14 Z470 14),(R (R Z4896 u62 62) u126 126),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1371,(R (R Z6248 u16 16) u88 88),Z1371,Z1371⟩,⟨Z2205,Z7803,Z2205,Z2205⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z665 u78 78),(R (R Z5296 u62 62) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1580 23),Z6735,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u109 Z2324 109),Z3560⟩⟩,⟨⟨⟨Z167,Z3882,Z167,Z167⟩,⟨Z1018,(R (R Z5670 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1863,Z7017,Z1863,Z1863⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z347 u87 87),Z4572,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1203 23),Z6006,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2060,(R Z7395 u16 16),Z2060,Z2060⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z509,Z5001,Z509,Z509⟩,⟨Z1397,(R Z6356 u88 88),Z1397,Z1397⟩,(R u107 Z2229 107),Z3318⟩,⟨⟨Z773,Z5365,Z773,Z773⟩,⟨Z1604,Z6786,Z1604,Z1604⟩,(R u45 (R u43 Z2383 43) 45),Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27043 ok27043)
