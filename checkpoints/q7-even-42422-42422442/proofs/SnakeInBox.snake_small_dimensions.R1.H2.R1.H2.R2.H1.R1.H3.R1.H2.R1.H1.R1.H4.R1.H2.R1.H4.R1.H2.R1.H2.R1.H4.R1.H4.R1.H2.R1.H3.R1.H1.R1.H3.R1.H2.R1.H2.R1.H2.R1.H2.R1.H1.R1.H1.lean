import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 774702701744422928) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 139652204838996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8302034753247350751392) (lf 8781587009179482718228) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 900803497552822404) (lf 3391835) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 1008919572671741968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 7822347334334842257472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542600) (lf 96768432144426) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44533509398543) (lf 878304192119652376) (lf 44533509398543) (lf 44533509398543)) (node (lf 11363716797751741415444) (lf 8265096191712208519192) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709085573325) (lf 140752454991910) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679253) (lf 17181802604) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573028832560988168) (lf 954870334929666092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956091) (lf 7527082316872943042590) (lf 69823350956091) (lf 69823350956091)) (node (lf 729113) (lf 6272631652368769122316) (lf 729113) (lf 729113)) (lf 9445881521099197104318))) (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 112155286536208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 7084387492795500675124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 11946688562) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 7822131139562495524888) (lf 16040419495) (lf 16040419495)) (node (lf 130306960629957) (lf 1004384089891045384) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 107763951239216) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 109964249595932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 13690830876) (lf 12819308723) (lf 12819308723)) (node (lf 1744981) (lf 15571083368) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1153052362060709992) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822186296669536392) (lf 1008905279020490804) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325179) (lf 7600959365160463040542) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 107761535320076) (lf 1827037) (lf 1827037)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 13422362640) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147913) (lf 9371846808334429126708) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1044942876427747396) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 7822194189957278826520) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644899552838074382) (lf 122606285078542) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 104465550524466) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 918821190502735902) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 900825483422728220) (lf 35737953542169) (lf 35737953542169)) (node (lf 680007) (lf 1152998479547695112) (lf 680007) (lf 680007)) (lf 2056435)) (node (node (lf 1279072873654468628) (lf 1144016570873266234) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691389089) (lf 102266661453876) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321693) (lf 936836692953399310) (lf 6510321693) (lf 6510321693)) (lf 3375377))) (node (node (node (lf 10134610055) (lf 3539277) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 900822184887795728) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 7822320309438543102010) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 107763145932836) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961376916589078724614) (lf 107214463729680) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308920467) (lf 9371783742546483036184) (lf 16308920467) (lf 16308920467)) (node (lf 44535523123217) (lf 116011631378500) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449944145) (lf 129755123646526) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893331) (lf 12483584058) (lf 10268893331) (lf 10268893331)) (node (lf 11585104749883086422042) (lf 98966650126366) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023647) (lf 17180983304) (lf 2023647) (lf 2023647)) (lf 140754267570412)) (node (node (lf 8191210140627843072142) (lf 1008916280780783688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1614019) (lf 112163071557696) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 936836693356052500) (lf 1827023) (lf 1827023)) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 900803493189845008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 7527082324569524437036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 747687708834709540) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 11879669927) (lf 864774695634042904) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114897932) (lf 9371954901322555981888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638233288) (lf 107763548586026) (lf 15638233288) (lf 15638233288))) (node (node (lf 44533509398537) (lf 918841536568459288) (lf 44533509398537) (lf 44533509398537)) (node (lf 99517816152213) (lf 837756396002066460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322191048) (lf 1044957720505810986) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852433461) (lf 8781587032269226901566) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462613) (lf 878304193998700596) (lf 101715094462613) (lf 101715094462613)) (node (lf 1432213955031851066) (lf 7084387480700872769566) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15101272265) (lf 1153012773467504652) (lf 15101272265) (lf 15101272265)) (lf 17249067201))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 1324114368157466630) (lf 10603446288) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535120437257) (lf 7822257255745224917044) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 12751994942) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 98966247473176) (lf 12819161231) (lf 12819161231)) (node (lf 8707854109071898132676) (lf 1062972116733624328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 134152230699056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801122323) (lf 123156241842204) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577454265) (lf 17046683676) (lf 16577454265) (lf 16577454265)) (node (lf 102762089264516544363790356) (lf 2097235) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1693418338862825560)) (node (node (lf 2080612379) (lf 1144013269854871604) (lf 2080612379) (lf 2080612379)) (node (lf 1564831) (lf 8265096195010743402526) (lf 1564831) (lf 1564831)) (node (lf 2056415) (lf 130851279847436) (lf 2056415) (lf 2056415)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 15033171984) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668971721) (lf 9371873829932193398836) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 140753058922600) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 7084360455804573614104) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 1004407180038225934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538450182222) (lf 17181327410) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 810731505810817156) (lf 954870333990141982) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405158271937314840) (lf 1008911876090232860) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 581655) (lf 765699906710355976) (lf 581655) (lf 581655)) (lf 17114816747)) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 141300197744801) (lf 113261777895476) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305045) (lf 1153011674090078222) (lf 15101305045) (lf 15101305045)) (lf 3195157))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 1144016568389681168) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 7822347331036307374138) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 107215269134352) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638579221) (lf 7822284261949826400280) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 134154579869812) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726385) (lf 129755526299716) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671546515) (lf 13087801408) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 112160789856286) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 8781713103371979554824) (lf 2023575) (lf 2023575)) (lf 140753864851676)) (node (node (lf 123708011454623) (lf 1008918479804039244) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1153012774004375572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1143997876691730448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528711) (lf 7527109346167288709164) (lf 4899528711) (lf 4899528711)) (node (lf 106994141370981130044981282) (lf 1071946882005975076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 3539297) (lf 5033287691) (lf 5033287691)) (node (lf 12819243175) (lf 86871619387416) (lf 12819243175) (lf 12819243175)) (node (lf 130305886871749) (lf 8265096218100487585864) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 134151828045866) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750792) (lf 107212987154460) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025317) (lf 954849988058529820) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 14966718512) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 1153035866970128452) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715631349909) (lf 878307492533633076) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691405471) (lf 7822257243650597011486) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 1153014972490792972) (lf 1007709) (lf 1007709)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 15503515783) (lf 900806791724777488) (lf 15503515783) (lf 15503515783)) (node (lf 99135164195684672269221896) (lf 7527136372163099492404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 15839002732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559941) (lf 3252619) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780697633505422) (lf 112160387203096) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854107422429315212) (lf 1004393985764278284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 8560226095687728234544) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801155093) (lf 10940039198) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577355943) (lf 864790088797028380) (lf 16577355943) (lf 16577355943)) (node (lf 9003002018649834406084) (lf 1062972120760156228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693417238545760312)) (node (node (lf 10671579283) (lf 900822190994817082) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 102266124582956) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1153029266142167052) (lf 1728667) (lf 1728667)) (lf 3195149))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 837768490630152208) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 7379562422871689527354) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 6494019616045590200356) (lf 15906676933) (lf 15906676933))) (node (node (lf 112161729912970) (lf 3506559) (lf 112161729912970) (lf 112161729912970)) (node (lf 11289920815357025861650) (lf 7822230218754297856024) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092016033906830) (lf 140752454795278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 129754720993336) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087049461892) (lf 1144003926154002462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703129) (lf 1144026463994478620) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827033) (lf 1062937482117349384) (lf 1827033) (lf 1827033)) (lf 17249034485)) (node (node (lf 10551960982613777367054) (lf 954870336271843392) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197630113) (lf 105565599039546) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810645) (lf 114358739402766) (lf 1810645) (lf 1810645)) (lf 3473689))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 1008911876090232848) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 9371954898024021098554) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 1153051257985663012) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706439) (lf 139648916504592) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 7822320290746845429784) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 14966620196) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657385143260282928) (lf 130855843250256) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (node (lf 855786745484361882) (lf 139648580960286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 7674512144379207122956) (lf 5973385289) (lf 5973385289)) (lf 14093884496544365527102)) (node (node (lf 1008911880453079192) (lf 1008922871206674499) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747322053) (lf 139651399532616) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 97866467393556) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195173)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 98959536390160) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 936842191719497770) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 16040583345) (lf 7084261376612771282968) (lf 16040583345) (lf 16040583345)) (node (lf 114912724033677) (lf 9371954907919625748556) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 97868346441776) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 107214463729692) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 12080021532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1745107) (lf 14966784056) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 8781713142954398154832) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 927840490224205876) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 7527136360068471586846) (lf 12953575583) (lf 12953575583)) (node (lf 1007691) (lf 1153018271025725452) (lf 1007691) (lf 1007691)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380184383522) (lf 11543085072) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912455614661) (lf 9371810779537410097204) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 1044939577892864062) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3449251) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176731336846) (lf 139648178307096) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929465414) (lf 1004410478438940684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 8781695110963702595632) (lf 15906676941) (lf 15906676941))) (node (node (lf 83417800140907063963435012) (lf 837759151492251678) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675349635222) (lf 927843783054671900) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9003002017000365523092) (lf 1099005867393450088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523833403)) (node (node (lf 12550627467) (lf 954865386523361338) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 113261241024556) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956932425629850) (lf 747685508603494414) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211535))) (node (node (node (lf 9597689991) (lf 3375437) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 927840484519739408) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 8265006138411358617658) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 8707655926492527198244) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204107) (lf 89620801110032) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816485367955) (lf 7527109335172172431384) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 122606553661476) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983758) (lf 8707718987882426777656) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080579607) (lf 12080021539) (lf 2080579607) (lf 2080579607)) (node (lf 34638576050203) (lf 1008922871206674460) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728711) (lf 104462731952136) (lf 1728711) (lf 1728711)) (lf 17248985309)) (node (node (lf 105014166282383) (lf 1144021520621748288) (lf 105014166282383) (lf 105014166282383)) (node (lf 1153027620231053472) (lf 116560715481146) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 778319) (lf 1153049057485979662) (lf 778319) (lf 778319)) (lf 3391773))) (node (node (node (lf 9740205143287027277828) (lf 3539285) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304007577741) (lf 1144024264971190288) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 13087473688) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 9371864807339775852568) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 14966636582) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 134155988795496) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 17047249022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126002723126591642) (lf 8264916051025648255006) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794713) (lf 1044923083876270092) (lf 794713) (lf 794713)) (lf 141304358953199)) (node (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 116562057658446) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 114359142055956) (lf 123709622460577) (lf 123709622460577)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 810731499300257808) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 139653010145376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191840) (lf 1153035863748902932) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 109960357789828) (lf 3318163) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907596) (lf 1144027563506122768) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344237589254090412032012) (lf 8265069192104676802624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638249700) (lf 8707655929791062081578) (lf 15638249700) (lf 15638249700))) (node (node (lf 26939175837705) (lf 864780748853870616) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740197) (lf 9371900836136794882072) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573321) (lf 14161362986) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679221) (lf 17181818990) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573028832560971784) (lf 1144021519279570988) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956063) (lf 7822230222052832739358) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272277) (lf 6493992581253686394892) (lf 15101272277) (lf 15101272277)) (lf 9445881518900173848766))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 161630826807302) (lf 113254932381712) (lf 161630826807302) (lf 161630826807302)) (node (lf 1646665) (lf 7379535397975390371892) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 12349341752) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3342703) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 8264852997332330070040) (lf 12819193999) (lf 12819193999)) (node (lf 121509793800333) (lf 14966390792) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 114361021104176) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 112163272884252) (lf 1220629) (lf 1220629)) (node (lf 12416606375) (lf 13825064988) (lf 12416606375) (lf 12416606375)) (node (lf 51132995510293) (lf 15839420524) (lf 51132995510293) (lf 51132995510293)) (lf 2089207)) (node (node (lf 7969822190145161576584) (lf 1008913530995081268) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 7822320294045380313118) (lf 12819325087) (lf 12819325087)) (node (lf 1810635) (lf 114358605185036) (lf 1810635) (lf 1810635)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 13690830864) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 9371864822732938641460) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1062963872007028816) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288702993) (lf 8264916047727113371672) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 1004396184921784334) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735147) (lf 114361155321906) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108257235077) (lf 918841536971112478) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 918839882200645660) (lf 4362543157) (lf 4362543157)) (node (lf 679959) (lf 78074452492296) (lf 679959) (lf 679959)) (lf 2056427)) (node (node (lf 1279072873654468620) (lf 1144016568389754938) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197744825) (lf 105565196386356) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241820749) (lf 1044923084010487822) (lf 6241820749) (lf 6241820749)) (lf 3408145))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 918836583665713168) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214667) (lf 9371846811632964010042) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 114360215797796) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593089371192508422) (lf 102265520603152) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929061900174174208146) (lf 7379562404179991855128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223439) (lf 122608701145156) (lf 6510223439) (lf 6510223439)) (node (lf 7449944113) (lf 134153170223166) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124557991190806554) (lf 102265185058846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826967) (lf 8707908112678497615880) (lf 1826967) (lf 1826967)) (lf 140754267570396)) (node (node (lf 8191210140077751713934) (lf 1144024267454660680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 1071944682177413140) (lf 2089183) (lf 2089183)) (lf 3359007)))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370608674) (lf 918817891967762448) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 7600869300864496861228) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 11007164452) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 12819243179) (lf 918817891967795224) (lf 12819243179) (lf 12819243179)) (node (lf 114912724082885) (lf 7600977402648716738632) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 114360618450986) (lf 1925227) (lf 1925227))) (node (node (lf 10035244958226898321416) (lf 954870333587488792) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322573477) (lf 864777994168942620) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912791199944) (lf 1062972119015325738) (lf 114912791199944) (lf 114912791199944)) (node (lf 16443662549) (lf 1153049060707205182) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715631349911) (lf 864790088797028387) (lf 101715631349911) (lf 101715631349911)) (node (lf 1432213954964701214) (lf 7379535385880762466334) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101272217) (lf 6494019602851450667020) (lf 15101272217) (lf 15101272217)) (lf 141304358772929))) (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 1324114368157466630) (lf 810734797835190288) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259970569) (lf 8264979113515059462196) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 13154648132) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559947) (lf 3482023) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583335) (lf 102264782405656) (lf 16040583335) (lf 16040583335)) (node (lf 8117504253868195217548) (lf 1099000913752653832) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 17181311024) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496389) (lf 123158389325852) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416508055) (lf 810742494416699420) (lf 12416508055) (lf 12416508055)) (node (lf 102762974726248130400632852) (lf 2097363) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693418338862825528)) (node (node (lf 1946378251) (lf 1144021519816441908) (lf 1946378251) (lf 1946378251)) (node (lf 2089151) (lf 9371900839435329765406) (lf 2089151) (lf 2089151)) (node (lf 1826971) (lf 134149814779916) (lf 1826971) (lf 1826971)) (lf 3293449))) (node (node (node (lf 13221666949) (lf 3375433) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 17046683664) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035209) (lf 8265096207105371308084) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 140753327358060) (lf 15638241477) (lf 15638241477))) (node (node (lf 94567463469188) (lf 3408255) (lf 94567463469188) (lf 94567463469188)) (node (lf 12886352044) (lf 7379508360984463310872) (lf 12886352044) (lf 12886352044)) (node (lf 8191291231262545068174) (lf 1004417075643023374) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 104465953177656) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954846693886673028) (lf 1008895937332641822) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526453) (lf 1144019866924613660) (lf 12953526453) (lf 12953526453)) (node (lf 974871) (lf 10738532360) (lf 974871) (lf 974871)) (lf 17114816699)) (node (node (lf 10551960965571011592206) (lf 918839888039215168) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288670369) (lf 116560312827956) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 1153012773601722382) (lf 15101305037) (lf 15101305037)) (lf 3375385))) (node (node (node (lf 1122313) (lf 3490127) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 900825483422728208) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 9371873833230728282170) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 17181212708) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706443) (lf 109964249595920) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 9371810764144247308312) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 17181696160) (lf 5436448841) (lf 5436448841)) (node (lf 7315529777) (lf 17181474884) (lf 7315529777) (lf 7315529777))) (node (node (lf 1237139) (lf 13423370312) (lf 1237139) (lf 1237139)) (node (lf 138001528610987) (lf 113260301500446) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 720654015100207116) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089087)) (node (node (lf 123708011454617) (lf 1144026468625399884) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681079912863791333380) (lf 113263120072776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 93468420816916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490079)))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 86863432089616) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912860231) (lf 7822257251347178405932) (lf 6912860231) (lf 6912860231)) (node (lf 1892581) (lf 11141382182) (lf 1892581) (lf 1892581))) (node (node (lf 2885902347) (lf 3228003) (lf 2885902347) (lf 2885902347)) (node (lf 11879637135) (lf 6346391613663047041048) (lf 11879637135) (lf 11879637135)) (node (lf 112713566560397) (lf 9371900862525073948744) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266859) (lf 17181261866) (lf 8255266859) (lf 8255266859))) (node (node (lf 10035389090457605734408) (lf 1335324) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025301) (lf 1008893184392282140) (lf 134702591025301) (lf 134702591025301)) (node (lf 696403) (lf 1004407182319927344) (lf 696403) (lf 696403)) (node (lf 16443416757) (lf 1153049061109858372) (lf 16443416757) (lf 16443416757))) (node (node (lf 119307817394325) (lf 900827139937992756) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581247) (lf 8264979101420431556638) (lf 1581247) (lf 1581247)) (node (lf 761883) (lf 96766418878476) (lf 761883) (lf 761883)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 15503515783) (lf 918821190502694928) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527523827993837576) (lf 7600923348458071916596) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876069) (lf 15973220462) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176731369638) (lf 113259898847256) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854109071898083468) (lf 1004396184787566604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 8707800048277673082928) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004465157) (lf 10603749406) (lf 29139004465157) (lf 29139004465157)) (node (lf 855785096216887446) (lf 1008905279020367900) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8117540287063797563540) (lf 1062972121565462608) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056315)) (node (node (lf 10671579275) (lf 900827140340645946) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 105564659515436) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056395) (lf 1153035863212032012) (lf 2056395) (lf 2056395)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 864790088797028368) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 7527136375461634375738) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 93469494558756) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550840499) (lf 9371756720948718764056) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 116009215361044) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 134152767569976) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087250813060) (lf 1144021518340046878) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105565532881048) (lf 954876376337989660) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777863) (lf 140748226887688) (lf 1777863) (lf 1777863)) (lf 17249034477)) (node (node (lf 88521357615247) (lf 1008911880586788928) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194036617376) (lf 109963645616186) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810637) (lf 129751902421006) (lf 1810637) (lf 1810637)) (lf 3490073))) (node (node (node (lf 9740205138888510980100) (lf 3391829) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 1144019866924613648) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 93469628776486) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892837519) (lf 139651063988240) (lf 13892837519) (lf 13892837519)) (node (lf 31339638464533) (lf 9371846792941266337816) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 1004407181514620964) (lf 5436448785) (lf 5436448785)) (node (lf 1657385142991847472) (lf 17181573200) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 6641602572536254922782) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 729173) (lf 10738565132) (lf 729173) (lf 729173)) (lf 14093884494345342271550)) (node (node (lf 123158188531870) (lf 1008922877850550356) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840344261) (lf 116561923440716) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 101165002326036) (lf 123709890896033) (lf 123709890896033)) (lf 3227941)))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 102258473926672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503843527) (lf 8265069181109560524844) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 11812470832) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 7379409281792660979736) (lf 16040468623) (lf 16040468623)) (node (lf 130306960662733) (lf 8265096221399022469198) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 101166881374256) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 102265520603164) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 12482723868) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728707) (lf 14966833214) (lf 1728707) (lf 1728707)) (node (lf 1040503) (lf 1153052360450097232) (lf 1040503) (lf 1040503))) (node (node (lf 6789122479188201341064) (lf 954870335466537012) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200686117023) (lf 7600923336363444011038) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 97865930522636) (lf 614427) (lf 614427)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 12080021520) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 110514274869385) (lf 7600959377255090946100) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 1071961175657136190) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176328683662) (lf 6641602569237720039448) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100948774286038799349235726) (lf 1044957718492545036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 1153049059767681072) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190675) (lf 878307491057238046) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974287171734) (lf 954865381221548060) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 729159) (lf 1099008066416705644) (lf 729159) (lf 729159)) (lf 8255332411)) (node (node (lf 837756402512576650) (lf 954870335869190202) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441187619047669808) (lf 116559775957036) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810525) (lf 792721504877281294) (lf 1810525) (lf 1810525)) (lf 3244303))) (node (node (node (lf 10134560903) (lf 3391821) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1008905279020367888) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 9371810782835944980538) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 97867541135396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17043571204103) (lf 1335312) (lf 17043571204103) (lf 17043571204103)) (node (lf 133603213615283) (lf 7600896311467144855576) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 122606687879206) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976937) (lf 1153025970560024632) (lf 7449976937) (lf 7449976937))) (node (node (lf 1677910023) (lf 12080144436) (lf 1677910023) (lf 1677910023)) (node (lf 67624193450027) (lf 1144030862041055260) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023635) (lf 114358336749576) (lf 2023635) (lf 2023635)) (lf 17248919773)) (node (node (lf 8191075032088930599054) (lf 918844288233209928) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 565315) (lf 123157785346106) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 828750302298963988) (lf 1040479) (lf 1040479)) (lf 3440925))) (node (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 927853678659469328) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 7600977398250670227520) (lf 44535388872717) (lf 44535388872717)) (node (lf 860263) (lf 17181229094) (lf 860263) (lf 860263))) (node (node (lf 44531361898509) (lf 810737553325326360) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363446580124630417428) (lf 7822347312344609701912) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6510223377) (lf 1004417077253636134) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 17181769832) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573011789929414664) (lf 810742494416699427) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 6862999530218191224862) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 1071944681640542220) (lf 6510288921) (lf 6510288921)) (lf 141304358887615)) (node (node (lf 352291) (lf 83564762955792) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 123159127523406) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441441) (lf 129752305074196) (lf 141302345441441) (lf 141302345441441)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 837753097467133968) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 6862999537914772619308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005126304) (lf 1153049057888632852) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 109961364447366) (lf 3375457) (lf 109961364447366) (lf 109961364447366)) (node (lf 1062944631225090188) (lf 1144037459110920208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827885064449117683724) (lf 9371873836529263165504) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541542600) (lf 97867943788586) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361882121) (lf 878307490654584856) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740181) (lf 9371954879332323426328) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 14966669354) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564565) (lf 17181868148) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520954929301) (lf 837768490630152227) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705567) (lf 8264952079822667284510) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564368585) (lf 90169349013516) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 161635054706722) (lf 123151744991248) (lf 161635054706722) (lf 161635054706722)) (node (lf 40136939708425) (lf 7527109350565335220276) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 855785095008075832) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 16040583339) (lf 9371657641756916432920) (lf 16040583339) (lf 16040583339)) (node (lf 130305886822541) (lf 1004407179635572744) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 127555160834096) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004465171) (lf 116559171977244) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577405107) (lf 14227767324) (lf 16577405107) (lf 16577405107)) (node (lf 64327135043605) (lf 15839518828) (lf 64327135043605) (lf 64327135043605)) (lf 2023655)) (node (node (lf 7969822190145161560200) (lf 1144013269854748707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325179) (lf 9371846796239801221150) (lf 17114325179) (lf 17114325179)) (node (lf 2056413) (lf 127552744914956) (lf 2056413) (lf 2056413)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 13825064976) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 7822347327737772490804) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 140751448309840) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362477585) (lf 9371720692151699734552) (lf 4362477585) (lf 4362477585)) (node (lf 131405532717255) (lf 1004399483456716814) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523735143) (lf 129754318340146) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136316053) (lf 954849988058570782) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 927847081589604380) (lf 3825639449) (lf 3825639449)) (node (lf 778263) (lf 81372987424776) (lf 778263) (lf 778263)) (lf 2056379)) (node (node (lf 10478164980977407000588) (lf 1144021520219095098) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 109963242962996) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820701) (lf 1062937482520002574) (lf 6241820701) (lf 6241820701)) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 927843783054671888) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 7600977394952135344186) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 127554355527716) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593097067773902854) (lf 107214866432016) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 7527136356769936703512) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 129757338665068) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449747505) (lf 17181425726) (lf 7449747505) (lf 7449747505))) (node (node (lf 10268893319) (lf 12886237248) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 105563719991326) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023623) (lf 8781695088973470040072) (lf 2023623) (lf 2023623)) (lf 140754267504860)) (node (node (lf 106113677910169) (lf 1144024269602144328) (lf 106113677910169) (lf 106113677910169)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 140748226986004) (lf 1826975) (lf 1826975)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 10773348923200854310916) (lf 927825091356721168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302198343) (lf 8264952087519248678956) (lf 5302198343) (lf 5302198343)) (node (lf 942181) (lf 882795697656070180) (lf 942181) (lf 942181))) (node (node (lf 2885787659) (lf 3490145) (lf 2885787659) (lf 2885787659)) (node (lf 11879669903) (lf 954846689523630104) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323595) (lf 8265060189303468556360) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 127554758180906) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 1008913529116033048) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 918821190502694940) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329751244) (lf 140752455024682) (lf 123159329751244) (lf 123159329751244)) (node (lf 16443662517) (lf 1153052359242137662) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462601) (lf 864790095440904244) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575611) (lf 7527109338470707314718) (lf 12953575611) (lf 12953575611)) (node (lf 14564270233) (lf 93467883945996) (lf 14564270233) (lf 14564270233)) (lf 17248821441))) (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 1368199) (lf 837756396002066448) (lf 1368199) (lf 1368199)) (node (lf 57729796874249) (lf 9371783757939645825076) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 13959954512) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3506545) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040386703) (lf 105563317338136) (lf 16040386703) (lf 16040386703)) (node (lf 8707800064226900869260) (lf 1004380791624548364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742765) (lf 7674701315354766327856) (lf 7315742765) (lf 7315742765))) (node (node (lf 29139004497941) (lf 139651063988252) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405095) (lf 837764092583575580) (lf 16577405095) (lf 16577405095)) (node (lf 134704738771093) (lf 2097247) (lf 134704738771093) (lf 134704738771093)) (lf 1693418338862694456)) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 17181016076) (lf 1728715) (lf 1728715)) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 15772115115) (lf 837764092583575568) (lf 15772115115) (lf 15772115115)) (node (lf 128107668906121) (lf 9371900851529957670964) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 140753461575790) (lf 15638241445) (lf 15638241445))) (node (node (lf 112159649513604) (lf 3441023) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466419) (lf 7527082313574408159256) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1044957718626762766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 114361557975096) (lf 17114718443) (lf 17114718443))) (node (node (lf 954862087250813074) (lf 1008913529518686238) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622745) (lf 918844280247222300) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038938879508502) (lf 936836692550746120) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315707)) (node (node (lf 10551960982613777399830) (lf 918841539252813888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197695665) (lf 123157382692916) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843421) (lf 96766553096206) (lf 1843421) (lf 1843421)) (lf 3408153))) (node (node (node (lf 40133315338247) (lf 3539279) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304007577771) (lf 918839882200645648) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772278987) (lf 8265096210403906191418) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 1153029267752779812) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 112163272884240) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 7527172385566955733016) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 1004399484933111844) (lf 44535388905489) (lf 44535388905489)) (node (lf 7047094321) (lf 127557308317776) (lf 7047094321) (lf 7047094321))) (node (node (lf 10671546503) (lf 13691805772) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 116558836432926) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 720657313635139596) (lf 1777753) (lf 1777753)) (lf 14093884496544902529118)) (node (node (lf 105563922088088) (lf 1008919579315667022) (lf 105563922088088) (lf 105563922088088)) (node (lf 97926681115941660810297348) (lf 116561655005256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 96766955749396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 229392) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 8264979109117012951084) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 936839992696242214) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3260771) (lf 5033517067) (lf 5033517067)) (node (lf 16040468647) (lf 6641539518842936737816) (lf 16040468647) (lf 16040468647)) (node (lf 130305886871693) (lf 9371954905720602493000) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181262891) (lf 1153035865225297962) (lf 7181262891) (lf 7181262891))) (node (node (lf 1204243) (lf 1597468) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1144001175226662940) (lf 134702322458773) (lf 134702322458773)) (node (lf 680003) (lf 1071979318672736304) (lf 680003) (lf 680003)) (node (lf 134705544077493) (lf 8707908152260916215888) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094446217) (lf 918833290969448500) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 9371783745845017919518) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 7674638245168773726220) (lf 680011) (lf 680011)) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 927828389891653648) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 7822284277342989189172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 16375873652) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071953479747289230) (lf 116558433779736) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1695823) (lf 14161117196) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 8781587024572645507120) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509573) (lf 13087522846) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974287270054) (lf 864793387331960860) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9003002018649834406036) (lf 1062977070374420584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833459)) (node (node (lf 12550660251) (lf 918836589504331834) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047669808) (lf 109962706092076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 1153049057351761932) (lf 1663131) (lf 1663131)) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 900818886352863248) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 7600923351756606799930) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 8707628904894762926116) (lf 16443547845) (lf 16443547845))) (node (node (lf 112161729912964) (lf 107212584452112) (lf 112161729912964) (lf 112161729912964)) (node (lf 12148170899) (lf 7084387477402337886232) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 1044957719029415956) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 17181376568) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 11544059948) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1008919572671741980) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 96766150443016) (lf 2023641) (lf 2023641)) (lf 16846332141)) (node (node (lf 105014166282395) (lf 1008913531800387648) (lf 105014166282395) (lf 105014166282395)) (node (lf 1153027620231119024) (lf 112162668904506) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826911) (lf 17181032462) (lf 1826911) (lf 1826911)) (lf 3522841))) (node (node (node (lf 9740205143286557491204) (lf 3424597) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 918844280247222288) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 7600959383852160712768) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 8707655927592038826022) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394254614662) (lf 107212584484888) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864357) (lf 7600977376260437671960) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 1004396186532397094) (lf 6510223433) (lf 6510223433)) (node (lf 1657384043480219696) (lf 129757942218856) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 31337759301641) (lf 17046683683) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372998078618) (lf 7527046288075924013086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 882793497290637324) (lf 5973385241) (lf 5973385241)) (lf 115457101795695841518534718)) (node (node (lf 123158188531864) (lf 1144030866671910996) (lf 123158188531864) (lf 123158188531864)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474209) (lf 8781478922788425629716) (lf 141302345474209) (lf 141302345474209)) (lf 3309861)))) (node (node (node (node (lf 1335435) (lf 3506485) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 105557411463184) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 9371900847131911159852) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 855780696961564720) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 7526983234382605828120) (lf 12819194023) (lf 12819194023)) (node (lf 121510062301325) (lf 9371954912317672259668) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726059) (lf 7010591507102250238000) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 107214866432028) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 12885426204) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990867) (lf 14966882372) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 1153055658985029712) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969714099905612644488) (lf 1008905279020367907) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564859) (lf 7822284265248361283614) (lf 1564859) (lf 1564859)) (node (lf 1007643) (lf 101164465455116) (lf 1007643) (lf 1007643)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 12482723856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035271) (lf 7822320306140008218676) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 140750240350270) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 6862963498122637312024) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 1071979316256817164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 8781713125362212110384) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235091) (lf 900809546275553310) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989973884518550) (lf 1008908577555300380) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 974937) (lf 140753462091886) (lf 974937) (lf 974937)) (lf 8255266875)) (node (node (lf 1279038238836817932) (lf 1008913531397734458) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222979120) (lf 123156845821996) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510321749) (lf 10738581518) (lf 6510321749) (lf 6510321749)) (lf 3293455))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 1144013269854748688) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 7527172404258653405242) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 101166076067876) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 1597456) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550824083) (lf 7822257240352062128152) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 122606956314666) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976913) (lf 114361960628286) (lf 7449976913) (lf 7449976913))) (node (node (lf 2080563219) (lf 13087703092) (lf 2080563219) (lf 2080563219)) (node (lf 11585104751532957909018) (lf 1144037459110920220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728663) (lf 127552476479496) (lf 1728663) (lf 1728663)) (lf 16443613405)) (node (node (lf 8191210140627843104918) (lf 1008916274136809507) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581699) (lf 139650460008506) (lf 581699) (lf 581699)) (node (lf 778271) (lf 10738630676) (lf 778271) (lf 778271)) (lf 3473693))) (node (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (node (lf 792728653582860428) (lf 1008918473160097808) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 8265060184905422045248) (lf 59928820162573) (lf 59928820162573)) (node (lf 860261) (lf 1153029267886997542) (lf 860261) (lf 860261))) (node (node (lf 26939175854089) (lf 878300893584719896) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716797751741530132) (lf 8265069170114444247064) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 101553310987325458780586000) (lf 1044957720237375526) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056519836713138) (lf 130857722298476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988180) (lf 810742495423397932) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 7084360459103108497438) (lf 1564735) (lf 1564735)) (node (lf 729161) (lf 1098966279404814348) (lf 729161) (lf 729161)) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 711652306021711888) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 139651802185806) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 134150351650836) (lf 141302345375905) (lf 141302345375905)) (lf 3227943))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 864774695634010128) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 7379508371979579588652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397715736690848) (lf 1153052356423565332) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 109961364447364) (lf 3408225) (lf 109961364447364) (lf 109961364447364)) (node (lf 1062946280693858444) (lf 10200776728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947084) (lf 9371900858127027437632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638249672) (lf 101166478721066) (lf 15638249672) (lf 15638249672))) (node (node (lf 44533509398541) (lf 900827138058944536) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025331) (lf 10603446300) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008921229322191048) (lf 1004417077522071594) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852564533) (lf 8560226103384309628990) (lf 7852564533) (lf 7852564533))) (node (node (lf 84122774184073) (lf 837768497676632116) (lf 84122774184073) (lf 84122774184073)) (node (lf 1432179870104240158) (lf 9371756724247253647390) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 14564368537) (lf 8707601870102859120652) (lf 14564368537) (lf 14564368537)) (lf 17249067233))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 1324114368157466630) (lf 139646432673808) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874309) (lf 7600896326860307644468) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 140749837697080) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 16040419471) (lf 94568200896536) (lf 16040419471) (lf 16040419471)) (node (lf 130306960629901) (lf 1004417075240370184) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 129754184122416) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190509587) (lf 116561319460892) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819308711) (lf 15033171996) (lf 12819308711) (lf 12819308711)) (node (lf 102762974726248130400632900) (lf 15973736558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852597305)) (node (node (lf 1269787) (lf 1144013272338382900) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 9371864810638310735902) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810587) (lf 129751768203276) (lf 1810587) (lf 1810587)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431499) (lf 14227767312) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 8265069185507607035956) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 1071984265401319528) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369129474381414416) (lf 6862999526919656341528) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 131405532717199) (lf 14966439950) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735119) (lf 134152364916786) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283269) (lf 954849988058832926) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543129) (lf 954868679756480540) (lf 4362543129) (lf 4362543129)) (node (lf 974919) (lf 738678308946083848) (lf 974919) (lf 974919)) (lf 17114816755)) (node (node (lf 1279072873654419468) (lf 900825489529700416) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197744817) (lf 112162266251316) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241755165) (lf 1071944681774759950) (lf 6241755165) (lf 6241755165)) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 11068262641749675245580) (lf 1008908577555300368) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13893214411) (lf 8265060181606887161914) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 129753378816036) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 105564055535632) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 7600923333064909127704) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 130856850292846) (lf 5436465169) (lf 5436465169)) (node (lf 7315726417) (lf 127556503011396) (lf 7315726417) (lf 7315726417))) (node (node (lf 1253527) (lf 12885450816) (lf 1253527) (lf 1253527)) (node (lf 105015911276699) (lf 109961766567966) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630359) (lf 1153049057083326472) (lf 1630359) (lf 1630359)) (lf 137455329968348)) (node (node (lf 123705863954585) (lf 954875284275494988) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 90169885884436) (lf 1843297) (lf 1843297)) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1008889885857349648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6912811079) (lf 9371756731943835041836) (lf 6912811079) (lf 6912811079)) (node (lf 876647) (lf 936838893184614436) (lf 876647) (lf 876647))) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 16040468651) (lf 1008889885857382424) (lf 16040468651) (lf 16040468651)) (node (lf 114912724082829) (lf 9371873840927309676616) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 129753781469226) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750796) (lf 1144021517937393688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973625493) (lf 927828389891653660) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329751240) (lf 14161412144) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443547861) (lf 8560226106682844512324) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954912905) (lf 864790088998453300) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575611) (lf 7600896314765679738910) (lf 12953575611) (lf 12953575611)) (node (lf 761931) (lf 8707628891700623392780) (lf 761931) (lf 761931)) (lf 141304291655872))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 1892519) (lf 864777994168942608) (lf 1892519) (lf 1892519)) (node (lf 99135754527527676485877828) (lf 7379562419573154644020) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 15570567272) (lf 1597603) (lf 1597603))) (node (node (lf 42333143932939) (lf 3391859) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040583311) (lf 109961363914776) (lf 16040583311) (lf 16040583311)) (node (lf 8707854109071898132620) (lf 1004384090159480844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 8707718983484380266544) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190542357) (lf 10603487262) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577454259) (lf 918828887084204060) (lf 16577454259) (lf 16577454259)) (node (lf 134704470204565) (lf 2097375) (lf 134704470204565) (lf 134704470204565)) (lf 1693418338057388088)) (node (node (lf 3959676955) (lf 878307492936286266) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 98967589650476) (lf 17114325151) (lf 17114325151)) (node (lf 2056403) (lf 8560172032700990390284) (lf 2056403) (lf 2056403)) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 927836086473162768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 9371954894725486215220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 6272640672762163413028) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289920812058490978322) (lf 7600869289869380583448) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8781650092566125265038) (lf 1062972117136277518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 127555697705016) (lf 16040943823) (lf 16040943823))) (node (node (lf 7822230218758660702340) (lf 1144001175226703902) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 954873077803057180) (lf 12953526425) (lf 12953526425)) (node (lf 1777875) (lf 1044923083607834632) (lf 1777875) (lf 1777875)) (lf 16846250171)) (node (node (lf 10551960982613777399822) (lf 927847087293972544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197695649) (lf 139650057355316) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832804045) (lf 8707655914397899292686) (lf 14832804045) (lf 14832804045)) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3342673) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 927847081589604368) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 9371900854828492554298) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 1153035864822644772) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 123158389325840) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 7600959361861928157208) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 14161313828) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 129756331606096) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1302679) (lf 13826023502) (lf 1302679) (lf 1302679)) (node (lf 138001260109995) (lf 123155906297886) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 81373255860236) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902398014)) (node (node (lf 123156108132504) (lf 1008922871206674467) (lf 123156108132504) (lf 123156108132504)) (node (lf 97926681115943859833552900) (lf 123158724870216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 8707655917696434176020) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 94560953008144) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 9371783753541599313964) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 11409817642) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 6862900447727854010392) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323589) (lf 8265069198701746569292) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 9003056036550084984874) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 98966985670684) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 11543085084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 942163) (lf 14966734898) (lf 942163) (lf 942163)) (node (lf 1103514964915290292) (lf 8781695128555888640080) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715631349897) (lf 918841538447507508) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114341567) (lf 7379562407478526738462) (lf 17114341567) (lf 17114341567)) (node (lf 1007699) (lf 8707655913298387664908) (lf 1007699) (lf 1007699)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 10994520700901422022666) (lf 1144001175226662928) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485861384) (lf 8265006135112823734324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 2097312) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176731369614) (lf 123155503644696) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 61028331806735) (lf 14966423564) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 8707908134668730171440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46732801187861) (lf 837756396002107422) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974287270038) (lf 918836583665713180) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9002984002601856041108) (lf 1071984262045827155) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523833451)) (node (node (lf 12550627475) (lf 918841538850160698) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028280) (lf 112161729380396) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056347) (lf 1153052355886694412) (lf 2056347) (lf 2056347)) (lf 3162383))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 918833285130780688) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 7822284280641524072506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 96768029491236) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 13086457872) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 7379535382582227583000) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 1062972117538930708) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 8560145035292481929272) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910035) (lf 13087637548) (lf 1677910035) (lf 1677910035)) (node (lf 34638576115755) (lf 1144027563506122780) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 101164197019656) (lf 1777815) (lf 1777815)) (lf 17248985325)) (node (node (lf 88521357582479) (lf 1144019869408149568) (lf 88521357582479) (lf 88521357582479)) (node (lf 1153027620231119008) (lf 113262180548666) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 794719) (lf 8560226076996030562318) (lf 794719) (lf 794719)) (lf 3375389))) (node (node (node (lf 9740205143287027277830) (lf 3473749) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577765) (lf 927851479636181008) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1153022670817132582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 734173610880778264) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 8265060162915189489688) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 1004399485067329574) (lf 53331750363153) (lf 53331750363153)) (node (lf 111830139851395719213236274) (lf 130857453863016) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31337759285257) (lf 17046683715) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998013082) (lf 7822194193255813709854) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288969) (lf 936836692819181580) (lf 6510288969) (lf 6510288969)) (lf 141304358985967)) (node (node (lf 303139) (lf 1144037461594194016) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 139651667968076) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345441489) (lf 104463537258516) (lf 141302345441489) (lf 141302345441489)) (lf 3326245)))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 1026919682161262724) (lf 109955994845200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777927) (lf 9371954890327439704108) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 936845490254381104) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 3342701) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 7600770210677578252312) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323533) (lf 1004379691844468744) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 104465416306736) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 107215269134364) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 13422362652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728659) (lf 14966980688) (lf 1728659) (lf 1728659)) (node (lf 2023667) (lf 8781713156148537688168) (lf 2023667) (lf 2023667))) (node (node (lf 7969822190145161576596) (lf 1008905283517022260) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325087) (lf 7527172388865490616350) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608356753915930) (lf 104463000387596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 12885426192) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455614601) (lf 8265042163909842763828) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 936856485370658884) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605713) (lf 7600833261072361553944) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929432590) (lf 1099000914021089292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 101167015591986) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 900827138461597726) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 1144016568389681180) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 76974940848136) (lf 729111) (lf 729111)) (lf 2089211)) (node (node (lf 10478164980977407000588) (lf 1144016568389681187) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691389105) (lf 139649520484396) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 882793497424855054) (lf 6510321741) (lf 6510321741)) (lf 3326223))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 864793387331960848) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 7600959380553625829434) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 104464611000356) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794823) (lf 98966985670672) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308986035) (lf 8264979098121896673304) (lf 16308986035) (lf 16308986035)) (node (lf 5436465225) (lf 1826976) (lf 5436465225) (lf 5436465225)) (node (lf 7449976881) (lf 127556100358206) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080563207) (lf 12482723875) (lf 2080563207) (lf 2080563207)) (node (lf 11585104751532957843482) (lf 94568603549726) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827015) (lf 129751499767816) (lf 1827015) (lf 1827015)) (lf 1153058959936815324)) (node (node (lf 8191210140627843104910) (lf 1008916274136809539) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 855771900063236116) (lf 1843423) (lf 1843423)) (lf 3490077))) (node (node (node (lf 83572078723204) (lf 3359067) (lf 83572078723204) (lf 83572078723204)) (node (lf 1062946280693907620) (lf 1144026463994478608) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551661581) (lf 9371864829330008408128) (lf 59928551661581) (lf 59928551661581)) (node (lf 860233) (lf 1153035864956862502) (lf 860233) (lf 860233))) (node (node (lf 44531361898505) (lf 837759151089598488) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716796102272647188) (lf 9371873814539030609944) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 114912858317001) (lf 1062972118746890278) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 134156257230956) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 878300894926897196) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244511) (lf 7379508364282998194206) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 140748226920460) (lf 5973286937) (lf 5973286937)) (lf 9445881521099733975230)) (node (node (lf 1351843) (lf 10200743952) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 123159530176596) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005191888) (lf 17181081620) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p38810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f4860c889217f22e43e750bd8e8a1d8a85dc8311072232444787e3111a07342c985eca05740ac0e65027a04e231a85cc831076942de2f290b587463cc280fc3a3203d42ce2f1839b03ba16dc3bf5075a0ea1f8a858c7490e8e18c2857c0430292006c06950ad8bc61d2c1d38784a15714642e78534a153146429a50a787e214c2852c0a90385428e28c8530a143223c446500b8d2e402a84fc1ad038142760be909b8382426681987cca04706a40ac902303993d0e7a1817ca12f0564827408789ce2ee2042c0850012021a84ac5e3075e1dfa849c5cd0ec542463f188c9211f20c41dc508d8cca422e3238684a1130eac77250878a7e17b2842d01b1769420e7648e6b1bfe0b9c0c88ed4a1030eac5df507f8d9a1b4c318507d87561dfa83dc12f207f144c81f507985a60dc283bc2d306e941be2ed906ea0eb232444250438bb6410a839c5e5072a41c60b781dca0df17b444288c920871f8c4639042a0db223c3ef81c0a08f15d42899046a0d70edc834c88d111e20e2833c88520cb2324463506385a60cda830c0f7037d412e09b904aa0bf0e7c82dc5e520b541761268630a0b705bc7985059845e0cf282bc57b0bd941563b788c71192414e41883b6a0a3105422b504f8bba0dfc0d781cca09b221c7964873886e213643988c5109921d645c8874a0971714824c5130ade14ac7b58f2ca08f14ac0be904590e623143e65043839a152c3b7504187421dfa81fc52b10ea22e481ec7db038140ee332877ca073059c0cf47eb911e1faa81bc37d039940d67af81c0a06723143ec503180d60442817c72d205b223444788bca0570edc814c7e3204f2324418502582ce1c8c19b502383821f8c810c8c90fad407e0b18f309f2f177c7cb501d83660772106c0390419406e2e783f10a6540661a3858103011fe603986758ff223043d246738cea19cc2b550178e964056391877ea0271894314811f05c540461228630a01f22f43e9c88f0fa5403604d80caa017191c35f50098d3a026c139824e9f330b1c7cc87f0844b198c1125007814a16e206ac64f0ec50346068800b01a94016323866b0d05400e1029002900b1a44800422780ae07dc40282270c12183c1058ffb200120160fb87f90ff6230446187ef100a082c3059000a00704741868fa0a003023c11d4fff8b9214d2112c1f704493ff62dc8f270926034a7fdcfa90fdd211e44188469ff33ef43f74ff781a63fd624a84a70b713fce20b84569fe304747f7c04302913fb634786b09fd7199c3184fe9883200927f3c08d01853f961ed852507d93f8e04580f901793f860fb8253046d3f7e33486829fbb16142b54fdb8c8e1a0a7ecc11d1faf012c29781509fab192434146a180961a827e9c1b9036e00927e8c38f06e11ec646187b09f9f174c3b14fcd900e1e5c7ca47918f22001a7e5c1f90cc608927e4c0f9058d3f1e0db83749f8b1fe4460880f058d1e4e3c9800688130f8425284089f870f6c320852507dd1f562c285348943128424885b88f471e8c3ea47698b6612ba3b0c7610b4a1da27e0c0650ad53efe1f084089007200c460883e9f33230c408489f83fe3e623cec79d113d3ef646087f89f7707fc0268659043d1ff633286828f2f1e5c3fe4899901618443ce88989f731a3c11c46998d321a6c2dc4fb78ff2230440742338c6200941198631004a1c940b8833a9f6b1fec7d9c8c310093ec67d487ae9f5f0f84026865908093eb63bd878e9f5707e41124fa99182200a7d3c69d0d7d205646188148967155c19d44ad8966168c2564fa58b1a115a3dac8830f693e8e3d988439162210a7d0c6f905c508ae0fc822a9f3f07fc026865904391fce45887f29f3b18fc01a82109f371a9c053824e9f33195c37c82e3001a0882449c797112618427cbc5c90b0618027cac1fb00ae089a7c9c7c11f2323243f14f8f8c961a027c6c6510ebd3e2e37c830b0e2d3e267c584f909d63e227c5cf8b1f12136453b4f8b89e6139c6454f8994f6137c53a422980aa08a27c3c64d0d013e1605385b89f071c6c39783bb0f4322dc45c88348f3f19fc5b3417f917622f43cf87a110a21f4c21a854902fd3e0645588508d1300640048655080d1a1e34486130d0d3dfe2ef85190b0615aa7bec5df0a02119c2654f7b8bc23d4a727c1f903ee07ec7274f79813609ac0654f778d3e1b627bac74f0e9a18c27b9cf3d03c611660d9802484531984114445388b2154c22946a187c214bc32a84088d3f1a8434f85b89ee311b42dc869f09a13dbe2c681a09edb16340d14f6b910e3da646288729ecf17142948f65837e3d8e43a88b90fb53d862e081bf0bd63d7e3ec88c5110d3d7623784d090d71e8443545458a9615143b74f5b8bc2105423384ff09953d663a28f5784820dda7aac5df0a063d4e20a84ce9ea310542ef850309953d3e3a587809e9b177c28285cb0bfd3d2e3a287669e93178c391874b0f0a3d1e15383769e8b06047a1c7e311921f2a7a0c5dd035e1ce40e78f3f8ede1fac44788d086e71a9c2dc41a5834a155c0cd437186e616dc1b84f3d82d206c40f14f3b8c921a0279cc343076d3cde35986b90c613cd616284f3016a043a799c6b50d7618c2798c1b503b93cbe37086dd1de93cb62eb856f0b7a17b2795c1dd03620522794c5d709f615ec2f84f27813202742dc4f2583ee0832791c0430199) (ReplayFast.packedGroup 6 0x2eec0ac85190ba22d7c2f281b5225a44ca5dbc5d10ecd14d63a29081071a2ef42bc85d70b8217b444288c90e36066c0f28167069e2d7c51c84fb226a2ee42f08535175e0b4c1b88375066e0ccc2da856505420a7c2684535833642040f28b5f035228e45de85790bae17042f6888d111e22f444388c50fb214d40e081c3024604dc17b80b517761ca45db85190b0e19fc8424535833642040f28b5f035228e45de85790bae17042f6888d111e22f444388c50fb21cbc396902f0cfe1bfc5dd8bb50a3217442c385310a6a0fc40918bb7226f02d40df5135918e218c36380dd0eda166425e5133a1020e345de85790bae17042f6888911721f3c44288c910c6066c0b781e5036a078c51c8aa706ea035c07982d317722ebc27284bb068a04b42a4817ca25f119c2dc512b827a0092840cb17033642040fa510f85620c7c191831ca1032ecc8878bb1177a420489585d721d6223444788390b82221c46287d9213e048c39185e30e7e1e1436b8bb909c6442c1bf8b5f02de28e416582c5077a3a8c687833f0a1e16347b7843f0ad5442e88583b8a25b116c2dc510fa25642043a58bb3033644b45d78343177a175c58b90eb111a223c41c910ea2572ef45d985d7177e1c6c8978bb10e720e04895502f8af23cb4384902ea25f44bc5df5131869a07d2897cbbd0bae2ecc58b90eb111a223c45e871b210215e40cd895512ae1d14897838316be17940b781b503c60dd41bb80a101da0b7416981f5004a2ebc1a1872d0dfe1c245dd85190ba2161c0a18534a25f2ef42eb8bb3162e43ac446888f107242040cd8f39175e44b61698375036a07ca840d08106fa2ef42eb871b073a2ec439c912b8ede231c464888521d62c5a3f1c7e3118e07342ce876ea25305f4807872ca24f04dc2e28709207d41ce3638e32833741cc0cd91258f1a38da891cbaf05a644861b8833585120cce1998569066944662e2812f02b2411a839d073162d435e86b87289e7f3cfc0e6507383362ef42bc85d70b8217b444288c922322ec48398b5f2086447e5df90c78e460e5c86350f782ce161c0cf50c78bc61e2487b50438e72410a839c19b20e616dc2f2839502de07840d685790bae17042f68887118a1f6444288c9118e431c88f8aa721e6070288fc19b072a0d3c1eb50c78bae1e245df871b0e72431a88dc5a50b4e0dd288cd05f16be066c1c68bbd22322a9c0ac911b223e04b488e8baf0aaa155c1a59062a23f15e42eb85c10bda221446487e320be2d7c0d481590396222445c87cf110e23143ec817b037e03dc51c511d824604bc0968bbb175e14643898534a2371d142eb85a70ba20dd45dd82d3025e2ebc1a290c2a233066c82f8b5f071a2ef42bc85d70b8217b4448883d0f8e223444788ad117a059c1a783d707a61e2415e8bbf0e3628e427d91190aaa161c2c6833717762ed4169867f175e1c2439451199472066c1a78167034601ac088811301ae037405a8bb9176e178488c8f5b0d822ed433f86f2a23328e40cd834f02ce068c0cf806b007a044c05a8bb708ce3d6c268841d0105445e1d09016a16b1c6c1c0905483372ecc88b8aa7068e066c2ef8b17216a2d7c2ee81a902b242745dd858321ca2efc51c8383058a44560e69029077542760ac81a9068e16042e2812f213942d688b8aa70336177c0b790b5176228e488a8589176a02140378d4aa22b44545d95117a22e2d7c0cd85df0b162ecc8728bbf070628e416582c51c3a0e7488a8bb0a22f066c2ef858b02ce2ecc85a8bb1147244562ef90e5177e444e2ed871b07021ce4162876f2223409c1dc419b962e2ecc5de85d721d62234447883903362a9c1a3910f877a442e1628a3883372c5c5de85d7176643ac446888f1072221c46287d9110a23243f185c112aa059c8858b5f035228e4888910f033644545d781c322262ec41bf81cf01f20ee2889d11305a600fc18b51158686388a887c5d721d622344478839221d444e169831b062e1c4410e51118bae43ac44388c50fb21704886c1230381442e58b8bb30bca059c85a8bb10bae43ac44388c50fb21704446888f1072427c09188851192231c88581e11472224441e87c7221a443e19f90eea21b28e406b81671766066c0cf806b0b1a2ed427b82c50221442e1be83ad177e1c6c39c876ea0e3169c2d09070a213175c81a90eaa20f3da445a51058686440e384872ca1a30d3c8684829918a20a2880c6cd21fd21ee464887b0a9943fe38e87210c6143f683483baa1f7161c29a483b907a20ea87cc8cf10d322ac43450f78e7e1dfa87ac06f030143ce096812f175e2eec878c7130ba21d8a877c2c5077943b6097817ca1d715e42e085eca1d31e3487150e78bca0e9c79850e58f0e438e2e68602a1c3051429a50df8afa437633f872ea0bb3dd482e5043870a06bc82145e98aee13d42f4505d873a0dd41bb82df20b9436e3358684a1b33c9c01250d78a8e10d286ac12d03812256412861111422252863c76d0d8e431a869c64d043543460cf81a3007a4072810d021118d433e2f290cea03b17941ca901d00b2078280ec5e5072a41cc80e81b10049433e1c88f30a0af170482b50cd8d820ada843c8311072232444787e3111a421c0e64fff8a323ffa865d05702b222440e687ed907a1fb2864ce231c6a0bd470550c781e62ee2862c5b70ec5430e2e0857b20ae)) (q (ReplayFast.packedGroup 6 0x167e43f859e90a722042cf454d90fa1532232c85308c9215642b84648f37215423240078f36001a3cac795000d468638d8bbb8e7206bc5dd519f8cc208aa2f4c5d70bd107362ee81cca33b15ec2f5c5d70bd5466e00d82e2a13b16142e7909ca333058c0ee47738bb61dca80bc5d1202d40ee2f1903aa1cb178c87250e98bbe43a27e1c0371f8520160fd88049f17195c7c54fa1840a3e8244fc30b113d3d3e2f18f4e9ebb17847ae422183fe088210fc1ff043d10061f08400880f0f8420346fd8a3a1bf2090c51f0241086e0ff821a843b07fc10e421983fe0862302c5df0c09180e2ef86028c03177c30045ff8bbe17fa29cc5190a7114ce28c85328a6f146429b447187ca11c2201c3e10805465e04c8f22880b0f8420244cb8bc2132a303c5df0c0d10861f18420849f080c12744cd8bc21332264c5e10991133e2f084ce89a3178426847858bc61e123bec5e30ef91e062f1878085c7081417141e18bca07820edc5e503b507762f281dc83bf17940ef477f8bc61dfa3c1c5e30f0545fe2c4917e977b0e7c5de5009840640227cdc2031f353d362c48f4c9e7b179479e519582c206728c9c16f0752078e2f281e2a323105c2b5518f8396166c25d518d88ce12ba8c5c03b00fd46261d69070a30f1d5c25651858c3e1a0a80bc5190e1e405a81dc721207545260989148a307178420a856aa3030bdc17c8e5ca2ff177c2e585050c01217e447885ea2fb06a40e0517b82ce0682820c5e30e964102426c84d085d415e2eb905690a322ac2a3885108693f7e22984510c923f7a2f6c5d70bd9426e84d8178a01f0604807872ea2f302d46b9517788ce45d62e58501095145ce1698316a2e317740ac81cca2df1714097909ea2db40540f6516b89ea1bca869c1ff21a5409e81383b4a2d31d0c3a08630a2cf169c2db8766909f22e442750c1a18205e28b2c891213e1f8641e87e0a2c7171409781792132427a8b0c1f520e142d62ed87392169457e39788b3118f23242ed88c70edd438e2ef90e2a0df170439c81ad070a41bc29f8baf8a7a2eba8aec7230bc61b041d58784a2b71cfc83ec5e30e4641f28acc5790e720e1483751558bca45528abc73f20292ee62c38bb8a02b17941d69014a2ab0ebc0ee51538ed61e3a7a9c5e501e63d4a294c5130a5145462f285cd0b16079c301453189e236ca1fbc531213a0fdc35f514f825a453687683bca29704b42e291498e12411a88ac5dd2229451e2a5872ea28b40cc419514387d23c4a8a0c40d086944fe43187c0a26f171c89b513d83fe0c62894c3e9085d0c6e18c9129063540fe09b903e8f33001c4418798a04b0e8481250cb8b8206a42ee90ca97731c4c5dc513b82b205f287dc5190ba243ea81bc5dd0e32152c81b8336a22f178c88b51398dfe1d9a89ac513024614aa3ecc887118a1f640e1512980920872891c1670ad5447e2b3819ca23b22dc45c8f3ea0531cbc363902911751f1e41e87c690c72324431510b8e8a41da0c1c03b019505e60c1853f02f1407e2ef81e7203d43f62ce8591038143ce17881c0a1db05f4870d0bf1069429e2898573026e1c242e2852aa13b14648535069816a136c087501b8a32406a82ac047019540ae2eb90eb20d23ce2814c6f3115322ac454502585a628e25d8c5d71761405e1fb85309e7f20d41de47d58a32174438987d49db70e7c0b78eda9e63069c0e04edb8bca07d47984bbf8aea43b25dcc5190ba243825dac29f06752ece2e98764911b2234447883907792ec687e90ea96bf04bc0e04aa78bba40aa51cc34d2049066e28c90e0810f021c5df90c71db62ec45d98f3f154e0d1c0cd8b5f0a6b0dfc0ac83b72052413a0cdcbb3010e2efc29a819b1472405c2fe82cb058a3a8c27384f917722ed407986d71ea9405e5d98a39058a0b2c7554f3f97663b6c5d88087177e14d40cd81e716be28e41bf83ab05960b1474f4edb810e2efc29a8b178bbe0e843c3901692af42640be40878a6a066c38d808703d607a458b8aa716be05640d489571762356639c8bbb870a2ebe2ed8f3e92af021c1c6853503362c5c0f48b5f03d62a9c0ac871b0f1a17343a2876321e61bfc2fd833f068a448c1ea45fb8b0244a2043cbb3010e2ec438d85db07021ce43b788c7119220c48854087962e2ecc04385fb175d2556883872c8fc7176c82a45fb85a61c6c2ed8535033617343a2839d06ea06d45af8383177625545538581068e056476d87e30bf635624aac2d306661d141ba81b9036e16c41b885350bbe25544ab81670b160cdc339871f049a08b4840c631004a1c440a0831a977714d42e6871b0bb60cfc1a68aa70b0242740ac8bbb0fc6160c6acc8c9223a1f2c0be408797660d0c172853503360e746ac8ecb1daa0e0c2fe8b5f1d9a2ef40798087147135665d9853503360d4c0cb81e716be28e41c18ee51ab217f476e82cb02123a7a29ad0810a6a447a899c37120870a841994bbd8bca05bc0da81e28a6b2ef484085790bae2c5c2e085ed111222e442788851192231c38d819b0a6a2ec439c90430ede1db45af837d0d8217940b781e514722a9c36384fb177203cc0f185b509a2102c20a8bb500de44b633f84348f9f06b486a4535a1022c5c38d819b071a1d1429a8aa70f9e2ebc1698375210b06d40f747cf8e8a2ef42bc85d70b8217b444488b90f9e0d14096902f02fa) (q (ReplayFast.packedGroup 6 0xb4c199829f06e120fe41f83eaa59f04bc2e29034a59b3d7c82b52cb825e171482b92c9910e40cc8be5035a06a415a963d213097d4b161a2902ea31701748c552c387ca16e2960c38f07a94afe2de85eaa57b15a40f152bb845a0092831c5570aaa0e3483152b9836a442a95bc653256b011411052b38e361cb2958c6970c614486169912107a94abe36d876ca55b3e8c1f5524981ba492425e52ab849a0dda954c0dd039548e60d79238a54f0e4c1ea52a584224a8e42487f68da31b443658630a54342a4851875f02864a7e3288404a53b06a40e6529b884215aa94cc1371bfd4a5e29391cf09114a5642f88d0a527149c948d1070e514a3e05a83e91ae949ee437884f0a9a1cbc21a8155067e49ea946c7d71f22218c945d24f03953df620e80f11ef94a2683486df090d4a1e2928436a2f7162c8bd5285a2fa4a0e7af85eca5030594041527f812e032a93ec74b0f0949ee03581a2a4f3059c0d15277882a132293acf3722d21d7a855c5cf215614cc37f83e7229d49ce1798e6aa4e321bc427914ea4df011c201526d8ad2067a935c5b5095d49a602392678caa101a932c40d20f547262de856f09d20fa48e451d1a3a214aa931c4070ca212ba930c1e301cf039c0768024a4bf48843b3445f88c2117c8d7525da0ea17aa798c0f31e62078a92dc4bf01fa1bca92cc2df0df9495e07981e2a4ab154c2b381a09f7f119c26846598cb23efa929c869111549460b181a2a49f152425d524d89ae41ea925c6c7097e12f42a492498b36072a923c4150a19491634b86bea4870f9c37f90a2a2af1e1c8ab5203816a480a920c5b30ecd48fe43488cf0ee521ce1f485c310e614a291ec0dd110525564aa852aa4771b043b65239870a45c291bc047080948d620f8f7ea46712e487c876c9ec342fc7b05231812e033a917c56903b948b60b79226a457103406e92291ec14116822852aa453213c21a522787520772912c16f0e460eb419b522387ce048c29951ed8afe1bfc29c83e7086e47b421841818a920602910c5b30961487e39183ad0f09487606b81e2a43721c443c90650fc21db42ce81bea12b1cfc84a520b8e36482a90cc081242f00540a45215875e1d2c3bf521390d21fa2908d1690b7144d637f9134a39b15ec09891cca41f0d140be920d8a961cb2905c6c70ed9482633c8454a40f0f9c25452058952011c20350558952025c82a52038b8e40cc42d81bf2403166c24151ff8086032a8fed0a70e1225528fdc71f05ae1bf28fcc5990ed947de2ce876ea3eb092c1bb515b8f0e456a7b8c5831ee147ce38d876ca3e306d40f151ef803605228e1c16b23853d863f388671ec147b62a48727030147ae0098080a3d3149439451e78e72479638d876e898f1a7c2638470a3c71cfc3c751e188d612aa8efc0410805435e33f90d6a3bb155c0f151db88d216e27b3c1711ecd461e84e83f1230d47660ac81a90395475e7b58526a3ab17042f681a9110a3e440e551d3a0ce17b28e8cf69110e17b2240c3e90a5212048e7c85d10ed47362de87092371472e06b84bca39314a47b488870bd521362e183e9109a14a2435c86b115944b6206912ca38f05a401251c58b6a13428e1c2d50241470632a8404a37f119c26451bd8b3612ea8ddc63b1e4946e62f58f6b0a5546de0b48120a36b0df40f151b38a723ebc18f51b18e7e1e028d7c7990c2146b616a8024a34b1e1c8d251ab8e461dfa8d4c64b0809456636d84b8a28f42fc4378581228e2efa822d04502f5453e8ac8728a18721bc861914f07ce1bfc29c51a7809a196411051a58e46468e39f877ea31f40b42f851598a8e10ba8a7c67f0e6143ae7c888850be1430e427886f0cfe10bc2a3872ea17716042f850878e7e1df283dc45d097141261698332a07f428c8548147080940060258404818340040605023891a16e280ec6c7097140063ca87b29f731e4c3d34f9d807a01042994f7382e2017c2b54f718b9217fa7b3c16b00493d862ec918e87ef14641fb4f498682453a7a0c5c5207d3cae0b7901c9193175c86148c58bae42ea461c5dd204523062e2907a9173175c843417f8afe05fa45bc5e51ee522c62898f66915f175c7b048ab8bca3caa451c1af22b122862de9048912f17847b8488f873a3d22441c3851e810836322820c9103175c875487f83f2400243ec1fb1f7120f60fb8f9c839f17740e7422383f2088a2f8c5d70be10b460fe82d0859f07f4167423b83f608ea11bc1fb046d08f60fd823c847307ec11c423f83f608fa1f5c3db07d50fb61ed83ec87df0f6c1f7420b83ee082a108c1f7042112ee2ec84ba8a57144c29545278a26149a2f7c5d70bdd1dbe2ed876e839717740e541d18bba07423b8c5db0ee11db62ed876c8eeb176c3ba44c18bb2130225fc5d9097d12e62ec84b8897b176425e420f83ee083a104c1f70411207e41e881e8fbf223c3ef479591621e523d4c8b10f511e4e46187929083230c42047c991861f223f8c8c30fe12176455885c901b22ac40647c591561f122a6c8b90a9921be45c88b6903722e440d46f7918a1bda429c8c510a5216e462885a9033231440c459f9192167a413c8c9104d20be41788a290af20bc4374849905e212242ac88310a91ef644187bc8f57220c3d5482591422092232c8c108c91e4646087908f6f23043db46f7915e1bda308c8970c21) (ReplayFast.packedGroup 6 0x177c60192e78af217c295fc56f257d43ae2d585a90bc643ac9fc8bdca1d716ac2d485df21d64fe45ed50eb84f6084c0ff85e10b5616a42b085df0ac643ac1be838306ee2f445eb89630696139419b833b05aa08b40128097018e143466550eb8bc216ac2d490eb0a9607447c8888525ce4fe45eb52e78a7a13942f850eba7fa17845eb84e50b5216843b3871317b215e42de90eb0b3a4b9a9fec5ab0b524fe29fac5ab0b5217949fa8b6327f30b4c1bc53f58bca177c5b785e116d613949fe52f19a0a337c2d585a90bca4bc408093f725f24fd49fc93fd960e17942ef8b6f035a17049fdc7d90bdd4fe62f085e30bbe03745fe8bfb20de2c8a9fbd3f319bd4fd62f085e516c603745eb52f184f6177c2f281f30762023c12892f10d1e34929f9c5df0bca07ca9f8c05901e94fbe04792f1a5e20b1a9f6c03104113fee7fd823a8c07162c30153eb9e7a0f240ed53e985e639a29f3c03307d63e8c05f53e580563c929f1c0311e494f862228faea5e34bc411d53df80e64f7642487aca7b7023411d50eb81ba139487581cea7b3103426e84baa7af03cc5de537380764dca645c4ef1915323626c84df1919322e27184f5191548462e99210a7ab111c3258041080d4a5e2b89296a7a715dc26e85ea813f046c04f8024a7a315dc2f853cf8a7615242f59075039949c62be867f24e112e627186c7279e1db429e85470bd6494c25c53cf919e234443490a1097214ec2f553cd8b8241ac2f653cb9b26395c1328ea6a7930104325844708094f1e34e865304e21afa9e2c67f17dd4f0e137804501a54f0633f8920a77f09c49c353698af217c49b4888aa77b003c00e80caa777194432a8760a77319fc5e253b79d5639ac12f8daca76b39946d2825f1d494ece72d8e8504b2366a9ced39d1cd54ec673182591b454e5e9d893971b1a096c6c2539784ba4e5a9d8cda71cce096474753af8ca61d82608c00b0036052a596c009002a052a526ca4d165a02d460849e18cfe27829d6c18f00fd4eae329821ca7531fcc10849ed93da13d427789da93db278426f89eca37315bc8dc53a786ae3a4a9d2c7c711214e8e0f281dca74302d4089539f8a0217fa9cecdad04b23a4a9cdc1eb21d14e6632b821a966f2cdc05d80b314c52cde50d80b7166d4e5e1328e52a72b011410c4d9f86ae367a9c9d25d03954e4679391fe9f1b17443878f8d21454e3e81981bca59b06b47a0506da59a1f3a40ec6ff05fa41b440e538d803605429c5cf27269e032a9c4c97f123202cc47053878ca6086a9c2c04302a14e0e2e380bb03894e069908f24838f17242c18602837b06f42c981c6a6ff13ec2778a0aa6fb15e42f6537b897a163c2f553798b7e17aa9bbc5bf09de17aa9bac04726e7025c0665371813603329b7c0d11b594db60248538a6d701240268532a31f15e427a918f21b94da645486f0a6cf08141018371130d4d962c0817c8b33166425c536390de437a94ac45d0d8e121c94a876ca6c3160c2e4935ba1464d6c854535f9e661d929aed0a9214604749adc04b02914d662d285a706ed4d5e33f8e2ea6ab143c80d850c82db3cf40b681e3116e16d420e84ca82db159c0b684cb08df11bc0125353899e13342b393518b6a078a80dc58520354d3e02180470a65116633f8f2083bf4d040f081df02da11623c1d0ff0f054c1e0229306a69b42c4880c77f22021e029a5c5b309514d261c881b506e94d1e0da81dea68b189438b530587824c129a1ce211bba0bb47055341836205a40ee51d18b7a474299fd2a307d546de0d891b6a67b0904141533b8ba64ce635e8764a66f1af425840078162001a4abc9570f9d4cd6261850ca66700ec066533188ba12f28fec57323f9449e2b99126a65f09041b852f58e8a0dd28e3c6c70ee545660968ddca16705b48e3501d89d61174206901c890313ac22e915909010e6e3c5839b0c0615542ab90b2a45f4bd417e439b8b4e16941cd922f07361dfa996c12d1bc94cae1cc81e0a65319fc620532790de1cba992c0b50b8e070a94bc5c307d24a5a990c7f30f654c7e98f932326423a02991c25304be3632990c2591b254c7e72b9319a632394a98ec25304c23a3a98dc25b1d4d4c6612a8d84a5af4b5c340861f0e2d4c5e02493158cae0882224c57908913d0e0ac8f4322e14c4e3a08764a62316442f644498ae61604580443d889210f42b5530f8cd2199c2b5530da61a132a439c4eb10e54c3615784c8a39f170c24391cf0a554b5e32492d6a61707ec129820ca6133c1476482ef1cd54b9e97385eaa60f194c13d8220a60b0f0c71b53038e12170c4aa530187d214a297fc72d205a17aa97ec58110de42fc397854b02f94bee0478236a5f30e3c7ab52f7849218c297ac81f117d4bce2c48602a5e33ecc40852ef89f617ba8bec5c122f94b262e092c911014bb609688c8a5d706b40e152e9871a0b4c88d4d598e3605640d48d58a5cf231c442504d91462af27b5cf6b214d054e819904c829b054c006814ca5cb21e440f82fca5c713c405a88aea5c304bc46452df81e63d6a890c5c525923cb2830c38d06964482822c159035215d409785c5208a14ac43888791f221f8483081caa5bb04b41a288c8800f02d405583eb1092001a96dc04501954b6605080248f371b1436188930f354b5e3238760a5ab119c07984d0a5a70e541a58bbd25a3)))) (q (q (ReplayFast.packedGroup 6 0x32e64038cb38cc6015c306c79704550b3e30682ce99631a3c11d4caf82b2403a652cd2f07a2337a64fc13b238515862b0856327f920462d585a920ed0d6e01e8082854703dc029807081270d6c04980a927ee0b2415182830b5216ac97c85e10bbe344468d8caf020e347c35e850c86b74fdc69783c919bd0a8e65893f70546346c1e083c319d50a8e658824327ee0b24049825105ca0d6c1518ced1a26327c9f642a387620b9440882a3197120462f085e519e64fb43f888111f920b1c664810301ea016465242a387620a8c14e82a5079232ca65cc3d319b20a8c14e82a527da330466d8cad19cd0d6e658835a996734f46688d010fee3edc7e44cb1848609142d485ab27ee4be41648093015232cc658828699674fdc1be834b040615842b185e5197224d46594cb999724fdc1be834b040615842f18563070a25e46594cb9a7ee0df42d485ab25f20d2c10185610ac6258c659c33706760b5c1178f329963080c9fb8213042a0d2c1be85610ac617946598cb9126a32c265cc37d0ac2178c2b1838512f232c2659c37d0ac2158c4b18cb1866e0b5416b8232995f178c2f28a2914960e1451e4cad9ff21fda654d3210179328e3da80bc86b709a4138835b1a221b7c69246338bc6179466b85e30bca18cc5b2868b870a2fa2319c5e30bca0dfc1c08b708bab1e5c7d542a980aa5002086c08f0475024ea03810d04a20b9434582bd0126175401582090fde3ef41548633050e32f4a028ca9197518ce08694070d16024c2ea82e504a200ac10487ef1f7a1fc440882a904e618ca650c055045519762f185df0f1d18ce2f185df0c660b1c1d88ca10f1e34f2319c0fd198e0a9c69342a9857a07dc13f827d1946349c6568697280a17842f185df0db2197431982290dda0aa467d4cad995e4fd46564caf821232b62f285e1012e03d402886970bc6177c36c865d045633ec655c49f2669328e6558d268bab024c34582bd280e043417285d504fe09f41288d27194650146904ca3994617842f28cab195e32b404b93f0995f17842ef82a8995b1bb46838ccb044e33ea655c6970bc2178c33886d88bab024ca03825105ca17541398cbd280a32ec31d820b0fde3ef4654cca9054232c2654c6610456015c1538cac8bab024c2ea868a994317842f186a305421b64153865d0cca18cc3748ccf281a33fa319ccfd281a33322eac5e10bc6349469386e90d461b643328d2086b7349c1528d1a8127501c3458cb7012609cc1ad86df195217842ef86df0dc61754287844b1a690d6e139835b0bab1b9436f8d3286b70b94128802b04121fd43d58847013609cc1ad84230baa17842ef850c8bab00ac2f085e508e612642ea80730dbe014402986328bab00ac2f085df0bca03f42ea81ef02e601d436f80510c6703d466745d599ca338c31f83ea86b717842ef850e8127501c3458cb7057a0434128827f0c661fbc3fa8fbd1f52211c3d58ca11a3a191401c809306b632ac2148d1f093e1752655c5e10bca0fac23985d5195603f40848ccb012e03d40288063280233ea655c0730dca00146838ca78d2208ea2eac5e10bbe141a1adc06b0bc2157c2ef855108a20aa624f850c8127094468e80390c8a1aac04982510dca0d6c24f85e10bca0aa21adc5e10bbe179437285070553341c6538691100a08ec665808927e1024e68e842307da0fac28985c30baa34143488805047208ec002809501265004372848710b2167c1ad8d1b198e0aa467c4ca18c661b8c650463385ca0824319820a9943194402384a5080a32ac34887ef1f523282655cd0908861b946834ca18476022406646a183e2337a319c6430c7619143198027005600d468e84a5080a32843508d39279232aa650cca1088e335264fc7ef1f7a0a8c14e82a5198a33dc68a87f780ae5002358c05d00491a2ea0382e50d16344413586b10fde3ef4144828d196232b4346c05704451a2e688940705ca1a3434546b183ee09441068209041600ac01a863b0c8618fca088cb304f232e464f8caf0fee32fa346c2510d1a1ac43f7820b0c7e503a66bcbd116c6330e1c18bdc996732a466b8d3b1a621fde29793d48d631a447de8fa9100a08ec66380050526500467c468d84a217842ef8cb304f2342c31f868d04161fdc3ce86b108e61b742868d068d17501c12882e50d16349ca048d090c76082c3f78fbd0536330c14a919f19e9503602b822aa8130944a0680d7044e0a54a04827919615026a04868f19fd5036a0694130536333aa09c279053632b2a08cd3504f232eaa07cd2504f232daa06c2510d561a3c14a829b28111a2ea038d2704a20b942f085e30cca501436c829505361a2ca048d0b19ea330c31f80570416502e3f78fbd04455026663808f044e08ec67f88070c7e1fcc1055407821a33c2a02c6650bc2178c34b86d8a8070d340d154018cc608aa9ffc09701e9467e02b919e821b04341378cb6a7fb0d2c19d410d821a32da9fcc1a90b8206fa9fac5e10bbe29142718a48a5e306840f8410d84ea043468850eb8bde17c42c793f8821b4bc408690eb27ea1c6c44193fd14794fe629d84baa7eb178c52550eb8bca28a2086d2f11a0a4fd4875810d1a2f1c6c441410d835e17842f185df0ac615446018bfd09ca4fe444288911f221f1c0e781cb021a0dfc1ab815900d62fa468b8ab906960c240d053f98bc6) (q (ReplayFast.packedGroup 6 0x525e19d83330e3e0b8a32cc04d0cb152560378bd2a92711749f688caa9231c6c39c838522bd523e187948d8092087aa45c6af0de945c639688b31f2241948fb9170a913112c343436383f607f41b1548780925192a42c11d05c5520e392871f1e6518a630d86290d7d52062c18fff23823372263cf670ad5106620c84c6a8ff1a74127448983fe080c13e4485890a163c244547da0ca4792a3dc78928b146a622191a8a8f30c8c15854778ca6087aa3ac6d724f951ce1648cbea35715542ab83368bf705641a2871b0bf51e2e02c807e872f1e2c1cb91aaa8e3195c13a8cd8a8bb517455b546f86660cec0b582e2a8db09aca31546b82b24aa22a8c5510b7151a632786510a71519e16483d2992315cc2be8c90a6f3135c9bc54658ca60882a31c09b019d51861238376a8bf195c10f545d868a2f32a2dc41d09a1516639f8764a8af0e4c77254558e3650e29f4c5e1082a131a267d3e9099e514e0788024a8a315e42df870923ad513e1909342a89b084c14344b38aaa12caa25c38523cd32fe1c983d2856f0ae465f82b6a89315e42f6888910de42fc907524788aa491c229544780ba020a8ebc4e907d2475c2f542b386e20c8c1595445899a134420a8510a88716e434f94429f0b178c3a58f8506ed510e36b8470a2930d148a451b3a15216148d953458c2a4d12a20c1ff062d50fe384852aa87b1d9c1fbc58507ed44e63559138a8773e740ce543982b22eea981c67f14814526981854b229141462c4850320a13b7671485fd1db950de16289fea86b0e0c463853f1f0550ce15f8086a427117406e81cb242612eaa14c2c1010d3b367668e22a0a70e0c8298f9120ca50a2a18c2bf077950be1c18aa70b3a1f8a88ac1af06fe4452a16d4211c6150ae171833ca0a70d1c82951498b8645227bfc72508363dfa463c71b07060eec88a88310b3a231aa14c38323ca16748b854278702409e81390cea84b386ca11ceab0bfa3a8aa10cf010bfa3bbaa0fcf9120ca073c2ce91e4a83b0e748244caf8b0232ba766cecd0bfa3b52a0dc85f11594a4e2be85c307d21c2494951a38f0e468a770cee11d1e0d5c762541987c6146c2b554178d5e1bc28cac587027a4652a0acfdb0c8e331aa09c29505221e12a08c28b05120ceaa07c2d928130584090526d8aaa49b2034c16500d1501e1028201067150167508ea90a4a37b288fc553223d500e20c8068a7fb0e0c1c08b7aa7eb016401d8082a20715cc8814a8189e613bc26c8a80a7db144c2e18852924b24944938024a05319fc58f486b90d61bca03cc71b205101de03b800100f14fae0b394028e571cac29e8730a7d303ac7ae53c382ca01ec0ce53b187464d1a9d6c71b0e721b1c91943b585820ed29d5c5890a061802981c58102624c0a9d4c7451eb20ddc12580cea74705bc1d481e0a73f154c3004b378cfe2aba526cb37149921ce2b88872a1bb15dc86e484d8ae2213267ec69d19f908c61008230a73709549ed4c8d89c6323298dc6490ff94c6601e93aca37316f48dc531782d24faa978c2f727d14b16129931a8def4c8c98c45178a2e1bda42ac3df10a911961ef8464880f195420352bb8cca3f6a95cc5cb273d4a5e0b193a2a52b026c9e151c3807e0862831c34b20c545560b79154a2eb0e7c95c420d83ee08327eec1631fb933762c18cdca247162c9cd439b83d20e6a890c315262d405e2c29016a19f1ce41c091e4a0ef1d1487850758d8e16643b84d1d826e4482415c35d105620a43f588cb1a39403e84881ce88df133c266841d08dd3f760f290ce898f14647ee40a38b72028c263443b80be10ec2104d0189e2122468092be9f6f06d42f287450ba616e278ac78d038d3a2e7688eff05ea399a69ec6210c321a0a69dc4d9252934e61f083e522e934d62c185c9214534ce78a8eb10dbe3c5a698c5b70ec9349e33f89069a434ec47454d1f85924a9a68ec1af1a370e1468ac76f1a27152c0e64d1186d216e2276c4ed252d34361c983d89a171d143b24d098bc6146c1f18d078e46448a682c7450b71340642e888a8fb316f43ec92be99ff05bc19d4cfd84da1afa67dc9cd07d2274267cc9eb13ca0fa44fa4cf1868e4d92675c71b2589120620685c70afe0fa40978529109a21c4431848099bb17242994b75816602d45ba44078a5e101a460c575118133362c590e4994b0d2c1e945a18bde41d40e740938126021c2b085a1196e339c350863310224022350cd1119d63412319c38f201110260238651081116862b08d110b4233c42b08093010e168465b825319ce3414804839d1021168635080930b4218cc10e45a18ca6195c2d04633809200fc6668cde8ac315849fb83c519bd158668d856106fa20443194561994a15841448cdd07a234322b0c37d0ac1329665285ab0b520df411a83770c6533de3638b9a99eb0c241ba4229840a080c1bc41f983f208a2679c645275133b6101824f0c4e0092675c25319e1339e6928d1104c233c2672c65d0ec9338e02293aa99b7193466cc0450439335e4468f2c8d43177c2f286a084731a4411c4cb7996e3356678825f1a2133463d48806999f19346654ccd8bbe158c2f2855125e1332e01f821c99931eac3fa4cc78c3a1afa2d0c5a90b421d9a662c5ab0b523d5a660c44b010508c6310823100491a861a686a0997f090c95d4cbd848a09fa65dc78f0ec5) (ReplayFast.packedGroup 6 0x13ec2f855e994d6139463a55e789ea13ec53555e58cfe1bbaaf1c4b1095a119c28755e19dfe3a4412b8ea8abbf13dc26e8a6eabbb147438b540985ba5022aedc22d283951061029440abb301ec7b744cd88ce1332aebc6bd0ecd50fe2de943ea48312b4257852f248157561a19516aba70564678551188ce544426855d180d60682897c5e1225d54b61fe8532a497037492554538af219fcaca84f5111254b486140eb81d6514aae5d3df07d54926ae584e52491573606e95cca9170b0ca4555cf8586505a86bc06f21ad573692495cb8a9212faae4c2c30de9571e23384ff24ed57161d29100ab8713942df85eb110a3e4443195c188ba4a2e06e928aa33b072c924859310c622148ce537b8fd23e44434888526f556fe1f984a8a20f1c2485391070e5556f60919282aaab1704aaa85eaab770eaca09833aa50b15f494252838b824a0c9fc55b98e7e53029f5c22d00d14a46948852a90e74fac81c806b024621caadbc55d02ca4362adac41b0ad53dae7b58f2ca47f1b1c91f907aa50b170494251f59fa647d401255b38d8e2d12ad8c39d20b156be097852aab5b02a40de514b82b2452aad5c6d30f09452e1a2914a9bb704bc6ed55a9801e00840a455a79e4e034aad2c6ff256544ce1699132ab4716f409887092891568655683451785567e12d8e16ab3b1f8cabed57d076d566e1f489e8a07740ec8458f3b0ebd101e0258406ab330b041dc559789ea15f42e890c2ab2b13d42f855938aa6132aaa0c8b32a8222f2661c37f198545ae33f916aab232f04ac7c123213d563629991c121514c9e99383b6ab173eec1435327954e4c9c41a515f8e36457a59fc37f07062cfaac4c0490431561e8fd95859e6e1d9aac1c343068e2aa2a07c13b281d22be09188aeab0316340a1804ea21b44348545541a0ca4284aa0557f840a080419e557d906655ee81990fcaaf30a6ca60557786fe0e0c6315575a16a2bcaab9c1a9154d55c63898ffeaa330b4ca8c556f874a43942aa91a2aadb1bfc7ff556b8e164962ab4c39d1c51559e29a8bdaaacb0d4c7115563a8520ef21d9c3b31c3555861a3878f2a25557e102820306e155763c78e36aab753f463455598e165452609d51718252ede3898bb6aaaf0b4c18e5555910e40cc8be55538ca2193c85155518086052a436c86d0fda072aaa7d099227555361728352aa9721bc3944f4582b23d140e5484d89d62132aa4c3b9228a070aaa3c0b507d222c2810d021213d55161c19543a222433aaa0d31123c9503e0db940ea4c7498c255553f8b1e070aa9ed1452a77171c05d81c2aa730dfc9e6485190a2073aa9bc1af1055533ea6783b6aa6b09341b8553390de1bfc90655318e2a54be1fd8538aa5b048c97e552b90760ee2a94c2c5077140e61a69038aa4f0e949975525848e0de2a91c2bf077154863228210aa3f40cca8ec0b30385546e36094e6aa330e74997551785820ef2932d34f0199013e1fc8f9d269e4dac0275091a122073226ac4d524c9545683f94c0aa270d4c71355118ab216e2a87c3f108a554361a38f42a73f172c280939f237d542e16280dd201d54262808600aa0f162c300550587f634d2a81c22d06b54bfe2bc92feaa0320ec43c54ffa9fe139c27c8aeea9ff282426f8a0ca41b14fc90654cfa99e2a9a79fc731058a3cfaa7ec6d72981206e40d87daa64f152c993528d81ba117494681c2a99f20d429f94cea9f7171ca7d47318cfe15f443787310a8e437aa7dc0b5038653e6819883321dd53de1c1839d1c7921de27588769e8315cc38481a91e8153d61bf8f38a9e719fc5f654f18e4651d61d09474a9df19fc5ef48778b860fa433f88768833059420c54ed9f0a16e28c8c725232153ae2f084150a3a1c7c2b554e99f3a0682a73c72324fb0e8493e44018ca2100243bc57d10ed53963558486a9c71c443868630a9c315f42e183e90a4e1c9c21754df868606bc1bf94df0a7e2a9aa6fc37f035e0d0c79c8aa7299e20d2a6ec71b2479536e23690fea9b31c6c2ee81af070a1ce444191e501ae232c7a8845b10a5535e37f872aa9ab1c6c0d783850e7252448f288cb119a20a4437872905d60d72a69c3432169534637f8728a25313ac89454c98b12140c2ff514f9f5e532420248778a4e21dc7b48f81116a453a7c2c74b1f0a0ddc238c6a708e1533e437920ca0633d5482880d720613ffe2c18ffea99b162420a850308a13fa61f18fe8a9970e741bb54c98ca209fa980c74506ee3d6412686be909b170c33f9301109a3da42a388b521bd531e3e0810ea98b160c9a79480a95f45a4a5754c388da1b3c12286a8a4871ec43d3473190de213c3989243085d530639183ab0f0945c633c90509f270d1c2c0871b070645c2267c415099d32be27980b70d5e121a428cf93021d1f4665788510fa1484e2ee92128a83150442954bf8e461df2909c45d01ba136c90981cb0a82214c3f254bd81ae3d42a5dc2531cd552e661091a118711fe60fc80550ff152de3b391fb1e6552d6388870d20fd52ce38790a8a9631c3c35d8766914f4bf445354af8eca1d8c3858f32a95b1174431859f0a8241eaa55d4ab18b20e0c63854ab86fe0e1464454a9808a517aa53c3470a69529672e8ebf05da37caa51c5b10ad5528630c86210d01527e9878680a93b0d3c65f549b8c36188c34149558ae62552a4cc1670675))) (q (ReplayFast.packedGroup 6 0x12eab6dc5cf07e212a2b6cc3af01e61e142d985b709a2159c0f156d786861c6c3848954adab06447ff56d3a63e09f404350c1a18217b2b21c38d2092590c1b856d19f361a74803824ead9f1c4c2e8878d1ee234d43b087630ca2125c3a186bead9b41ac82b56cb81ee05eab64c50d213a143a03cc4e700f15b1e0918ffead8b026406656c380625b06347808d01865afe7d8823aad7b0814101837aad77147417156b982c6076aadbd429010e0b0c51f54439f46030a683c5e31a0d394612e8e50856b080410182b4a63b0584adb47778bc61ddca2151038e36440a77bcef71e5f3cbc77686db1ddd3bde7788ef70dce3bf2962d6b9263a4b1474056b99cae399c12b8e52ad6f03442e98f26ad6b3c143938efaad67127c0684ed39da637ca75fcebf05d60bd472d4ebf9cba0bbc75f5181a5e23b4e8c08ed2ad6304741c682e2ad5f01ec03e9461804a3f4ca3056ad89ce4deab54c1952d515aae0158ca11ff23c92b54c03d0f155a9e31f826527c55a9638d85e8aa13172ca8456a3879e386ab50c12d029a5a7e1a28df2ac870a241e9529782de0e4c0f2929707a60784b2182930aaa0cea415c739035e0e14415569d836a5a728edd1db0c615a761d18f58ad37140426651f783ce162cb10964303b9474e2bc91d3219d231641888c51172419429e91f69edb059403d8f6cad333c04735969784b63a4ab4ac3472169255e096834112ad5a4e3cc8808a11f0e0c3b9908ead23026c96d568f9f3a5632b46c5c91f3a5202b45c0c701920092b44c16f2d0f07d40ee43b39c520ecc7115685871e093a7e6cfcd10fd5a0ea348539215212942c29236ad03377471a82f71c455816b028ab4821b1a3c086567f88f210a41f546078b16181ab3ec2510d7d59ee2528cfc887b10f434356799c520d5c70b423d8d1e08f2b3bc4471f1d32b6656820e907b096c41e566f84b659bab3ac0cb0132076ab39c0130016020a763c271199d0bc67638de71cd20bc472d4ec79d8e37c41778dfc9d8f0be41768ec6ace3004c005807eacdf18fc10887ef1f521a3c43f566d80763de20ccc199089a0212b35c64305f200d41074cc9805a33240395669811e2014b33c0e30f7a2022b32c00b04860872b31c63b041d3c261158005047538ee7848e3b0bfa3c32b30c5b703c543d62bf90f4acbf16347f4802500f61142b2ec1b103b5596e07981f52745596606e937b298d595e0f58602ab83218c7c881a92b814a060cf92810349595612d8fec8273045c09c56539cd637fc1768ec8aca335842158eeaac9f11b4268523f89b248fab26cfbb04f9592e08d81baac932214b23c6c72c4d3326664820cac8b17049fc9555a066221c2f75393835215e42e09392a7bb15e4aaa45a1835216829d2d289205b4e9408740778c7210ac03b93dd07d517a62bc867f0bd240b439456438346067c02c803d013d590601f864d043d58fe28f851902a158f6315801105c605449368336a657058c0f2932aa877161c0a1943aa91b0c54a46563b80a600a407b8072ac7318e40fc963787d658d642087faac67065c03f56318206352ab03d0a7026e21e43f081bca7974f2cb0354ed874e06d43a585e329d94af605192bcac5f14fc2a4843482eb15fc2a481750869066e2c3819a809f161402746a58d4a093ab16cec71cd20b9c769562ba5ce58a683390ceabe32214448882710760d741db82cd2be1589e43190650ee958962c083470e5955b6091956ca79758949e5825f1b4d589613282611b25581e73396072795588e339929aac131cfc2e687870ec54a2e4318f9125154a262df84f10bdd44fe89f9068a493174439f875ea3f31c8c3c24775897e12f42a391f8898313949bd8885249258220e8c1d1039e15242a5859b0b3a130487c877490db117426d80dd0b8e02d40d481cb10da1f943f4885b0f8a4a22b10c16303ce078231ac0290c6a11fcb0fc42b07d531deaf384f918ed587609b8d6e911b0b1444692eeac3704bc7a1561982b24b72b0bc1e502ce0d3c7b6807d1e5558562e085ecac2706bc1bf81ce81e303c4a2d50b1a1625452635cc6b070a0dfc6424c6b98aa0e0c63556118d8e316a9bdc8631f22573229dc7e926f621a429d84beac1317bc2f8858f2c11583e1a08534a81306dca0452598e3e4962648c57919214f0e2c693c2a62f06c498b527b8afa49ea855c57d2155496e273925aa18715f4861538b8a324e2a907c581241d4a862e892a089031364240560d810a356ab05c4690d5148ee20585472476134268dc1af20ca3e4439c8d1aac1314fc43652498b2617ba436c0dd10da12f2689c0dd09ca344c2f7837d110a1e147c888630d824922a95d52b11214f4627291bca62313dc9e84d1389ca17bc8de88848ee73e4483287710ee6167468948c5870620c441c88c520ca42849888544a8ef0a0ca3b827cac0f098c6c25605948e01bc5f65603a242521c3b355ffabfe3aaaa97d3152a5e0882b00c3e507c212c2affc2611cd541d63b9854720e957f67ad829b2b8d516e233945aa37b218c7c880dd03a2073c2a491bca87f15e4a1f55fb906a545aafcc723075655fca8a55418af25502afbc343068e2b4aafac567067552de39f94c1296a1b4ca5b55f38aae0cf2af8c33f066d4f6606b93d8abdf0d1ca2955edab0e1c3431887112b0d4b0e28d92c2a22b05641a39114abd7) (q (ReplayFast.packedGroup 6 0x25b49bb925309a93c46acd89f299f327b4283896f07c2189c31086d90f1e3c6c78886c719f1598669b85d307c200441f2801f0a1e59826ebc0dd1bad4056313862112de27e436c878f1e431b1c7904993868e268ca2989929a6f34dc2ef835520295ede1f0801100465eda80ac5cd0e7e1e1c80a57b799ba34d4bd8c713029134de31386210db252844b4896f2f6234dcbdad3ed12a60dfca8588f2af6325a431386210db252844b78d372942004400c89e50cfe5ec48a8890f11e65ece040806f1acd5ec64f2867f12de137ca508eed0bfa38ba69bd0cf119e22a443488cd109e1b1c38d85d92d2a5ec420684df0cfe496c7908f171a6e23542fb85fd24f55ec61c088eb058a550a723ce471b861b1c06e88f2af5f1cfcba457ad9d263aac12b8f00af57146c1f185871a0d5ea62e88532af4f146c1f197a58b1a341abd1ccdd224234d280ad0152e915e862f185cd0e7e1e1c8a89748af3f0f8400883e5003e172c2829661895612a435e80caa4b7139c2be867f081a496ab16c3ad202a05bcb3051d78ade475a26ec4dd11d53afe75f962ca4bb497494e53ed835e06b44884d6b81ba35aa91cc45d035e17642e193ed24261f9491c88f2890324b44fa848113c9484e0ac9212af3b3ec4658579b8e8a5e662f281b525855e5e3a283e1002218ac01186190f1a1d8c0a48cdd0e2d5e56b978e0aadfb40ccb7e57938b5e16a42b55495a92a2b82bc8d02d0bd534c62d38d30a43b069c90e578f8f2a20b2aa7d54f03795e362e890a2af17172c2ff522b82b248aabc4c5cd0bfd5e1ea0d8486af0b09a4665578389320332bc0c45b0d825112bbfc4fb0fd95df63eb9324aef700cc061525ba4b645029bec1ad0afe0fa405a812f1161419e39c91e520ce4df2bbcc6c71c995dde18893af04390c6e89e831aaeeb174c89750b9a0ea42e281dc73f2075438609690e087eb115c22983f51fd1166620684df0d8e16648f9562f80de19fc27c90df117622f47c087d32c5d5dce096976cad2704d434a96929e6b035c79a5771816a30228fdc70d23f554de39c9536aedf19fc723576d8e360d0cace47718e721dc2bb5c29306755da62da84a8aecf1c7c16f8336aea75d4c9444f5f816a4a247af81bcaecb0d3c93c55bb8e4656eabb1c5ed0a7e413a9d6c4e72759590eb2182a8a0eb419443186c709ce41d2bb0c2cb1c3544fe06e82c510da152489f53ad8706074242cc859090d150636391f3275a1504465575f8702550abaec2c521de0ee419f837d23ed074636387e901ba0742888c0f327611dc68888770aeb73fe40fc56439ff24f92963c2d30696590a8d8c15910d943d620686c701ba4b1c9544f61875a46c2270c0dd09c210340ac8f6121e9595e2e596569ad702d46b55759a6d64c52915c57f00de48aa84cc1c12132574ababc37d2349586e1a3961aaeab003cad49480a5cb1c2497257539ebe4c92ba8c44b0a210dce1b9837aad275a4c11d574f849a0deaba6c61f0e4a0b8c19b5219807a4862972d0a7026e4b925dfd099177d587e016961ea4931c4c924574b8096100ab0dc1a90aea586aba4c01f004606ec9615747a70e4e643b043f98b0a428c85483f911555d160f4905eae874e649b68218a51b171c946574183523d0ab9fd03322dd46a624c91a89ffb011c7fe573d8c9648dab9dc07109f201d2b9cc49901a10cb6196856aae6f1d14793573588461a1ab99c5d10a715cc62c390a2ae4705dc557559f807649fa7f2c6ab2b3e382cb908e1704ae386c1288cdb28e238bcb918e2304a238dc1e682ca831b00dc7f2407f84a23e7a02dc05b031a01fab90d7211ae55cbeacf8e30ae5b03446b9572b80824a7ab94ce1704b2382ab93c311270d2a2e3d28fbd03f127ee54580b7017627ea545ca0b01662a2ab92ce2f2e471c9c71a57219c62097470b553f84a203423e8c1590b020d1c33f84f900de1f4487a47c381ba06a405982bf021e1f043e1928b206654fab11c22d2c455c7e76e8ee4ac5f58bc87a571d81ce22dab8dc34125d94fee1c187728fdb17040d680b327f51fa63f688d30fd221a406e87758d8e1dd22a2c8cb0fca1ce42a2904eabe306b4af857198c8a0fb4951d2a304195c5e1c187732171509e1a39426ab5b048cad6536d809a4db2b8ad1550b6e487ab89c1f503e6058c8f857118e460cea25fc40d09c212fab87c1a921220ee42a588311066419481990fd0edd47ee3a091faae1b1704059970b857e5baab84c5d30d7a342ab83c12f0a515c161c190caae07170484f454d82b21532ad7c5c52b5d5c061a3920d19e15bfe09683412dfe06f43ed9033217e20cc0bc810907795bfe083810521c30ef48708178adcf22d445e88bf20661f4c41d812d068206f4b738178a39f166c8e756fd83524c92b7dc03b0102004c066520387ce480ab7cc5c5025e06fab7bc78d0c090e1e3ca882d070d5bd60f490e8a3db47b4091817902f61c9c0ba56f38ba216e2b78c7950f76038ab77c163074647c2b76c5d32a215bae81685eea51b06a405a84db25195ba60598112adcf040c1de48c782b20d1c46356e5ab8e0abc7ad525f8ba61af492f56e389324dd28fbc16323ed523632b948cadc308141008332ac3f18e4b0f56df836a1d2c1d383769e13198c3488f0890ff3ef47d48f950c1e21fab6ec55f0aa6159c2ac930f08821a1289fc45d227e) (ReplayFast.packedGroup 6 0x1db2493d05f07a200441c881b507ca146c30c8fb72f365a749d4875b044214da485c619002208846d98f1d1c0639bc17c9388862b428c18a853292130c24185853891fb052429c4537a796021a25ec537097a0e440da801107ca146c00f861911fa26047db87452f3603341bb8bbd2d3a0a34043822127961d6c4848a470e122382484cdad016e02cc49148fda5a612f229bc4bd130212f429b88fd124e1704969899b025a512247ec5791a4e568c96989188a6f12f41f2851b1f6e23d4485857912de24249bc88871ed2429c96988fc897b0e6c25e85369a4f04bc8e84537920214dc4f689ba8a6f15e469391d0897b0e6c48085371376349c1cd89bb1e5a1c244c4896f0022008c1a5814b09c6222c454888520ca218c1cd90c7138a1bfc4b786270c4212f479085b70ece1aac36c86c70dde1c9c6fa4f218736431c4e285e512de0f9428d85b90e66482a25ec39502de0e6c86389c512de169c2e981e3136e035c22e86c7097914de37f83e10b0a427429b891d136e048c7af88e48b7724d42dd89e78736258a2ddc5bb13031744bcd45bbaf363c842bc896f217216ec4fa89eb26f2221c7b4892d214e45d44d545bba17225bc38d85bb0022008c00f801922862604492917512320d0c8174981a28606d480a89e709ae0e8c7ac8981177a035cb868a46a02b22044438f69214e405444088871ed2429c0da84d7073e2ef48ba80d71eb24e244bf970b11c1450e2bc89cd123e27449bc88871ed2429c8ba8990a1730f9428d8fb6a14b0d34a0e4f218e965e641f2851b1f6e1744790892313ce22044438f69214e40568ba89969e432ef44b7857926f2221443184d70e96035c99886c1243d34162ef83e50a36173468241d189ce0742703c1a9039d1fa627387e88a47148c7034f11923a02d44db4e0589ae16fc29e85470bd6494c83d4e01ae264ec26acc1232ba1349e097891c9a130df494e4c918a4a37ea4c1c2c31b2514ee0ac80dd09ca14ec8ce44d582463d7a1cdc4d512de0e6c4c184e3192222149734c91a0ca170c863892c930725bc26a839b0af206b42e084e30bd6221444390652066170c4c18d090f9e34242e083e116be070464881230ba2431c29c871313553426863890e96bf17045af4c91a18e27d24c1c4d5218e25bc1cd85c10af2138c2f5888520ca170c2f389832942143c4f2867f1dd9260e4b7839b0b8215e427185eb110a41942e188f30fda260c4439033035a179c4a1850d0ba61af48529600928716341f083e31921170e39c920a89035c5415681e0873725cc4b784d50902448c2e186270c420e6c36c894313ea1e3438d86c7287239340f489489287135446ad1232f6d0e6e26a83550735170ebdb890a8903356426a896f0902170a291c5fd1c0112060d680110a42008c6ac814b09aa0d544b786270c421e341cd86d90902148c2c48f4d2dea242446a89428a475284291812f121e349c79045239c0a381c33f86c713c912061aa839b00221484011814b0a46117426c85411a121204487439b8b9a177c1cd97ae9a1317342ef83550b125bd4ba48d090e661cfc91c890e8b87004429080230296148c2ef835511ea17343c685c312463c442c496f511ae4fb448897490e66484a788c3e1294224849e091428b8723d400880191e9a528449093c12f66235a291c3e10b861714491878d1e9a52849e08e050a463c4a6acd12309a934f605496f88a83176439c85409a135ebc4a949ed8b0a241e2e883e10022008c483853292db02cc6be48d5924635644f544d589aa25a44b783e107c625b44f68915035a34f447785891e22342446a834722de04bc8b187db25fa01ac9044f118bb223ccbcf8739219e524c4764d3d922a34f41628d372ebe2434bd389f89a7b245469b82c52ebe162469e890f21ca1e1c39f916c9a7b004400f82c52f3e0334baf83552f425ed44c981e722f134de1a394f922dd27b64b6896912de27b4493892b11ae0b141f08d3506aa5edc38997a1123224b41a18381217127b64b684d512d206b44f68a4713e60b14baf89f52f3e279c67cc5c7016a5d5caa44c919a7a113a4f6c4d512d225b44b780110b0a0f842e885330046428c3898149003e27b468489f92f6a23cc4c9979f03ce02d40668d7293db0e04a699543058a23824c9c9f92f3e2fda4b6c4d512d225bc1f0899313da22042e088872066427c091896d0b0a5ea24b6c1ad0b82220444390330386224441d91d3148e25b41a390ee93db249c2c284e32c5624b41f080110a36008c1f185d10a66428c3898d070291264e4b484d512de24542de851b07c606b444091d3110e40cc8b781c312da2354bd288f292db02a428d83e309ca1fb405a808712da2fdcbd2890892db0f841f285d3266d241ebd890a289ab25bc4b484d50ba20f8448385871772428c37f896d0af2138c4c989ed0cfe5eacb1589e493db1cac39483430e365eac4d54993916622f483290a1219e2204bd5892c92db13544838d3729422784bd59014920f25a469b84d512e625bc2bc84e30be225bc27188872066241c091896d2e0623d24b6c5d1068e514cb818920920f22242e883e10a721bfc3898907068e430c44490bf10de1744b80896d1241241e2e883e10a721c4c48388fd0686565a4b6c12d1325135669b966119f21cfc8ae89ed0a0e3244a50896f07c225ac33f8f0f1e22))))) (q (q (q (ReplayFast.packedGroup 6 0x420e0919082a7270644178413182622d1a9c4c64b0c92428a9bfc34526c941b62e0906ca6f30034041533f83ce180a99bc2e91bfd4cc658381e7164d4bc60b181e703b94a861568e7a9e2304b478852998a3e5aea902c50108ce48148c65291875247da92ec14d253149661a681a0a49f1d5c18f47ff904a1ffa925c283010d490614c81e2a473192c22850f9885643e2913c0550445484e02980fd00e548262fe8510a3af0e0c626414f831e053a740c55b0aba0cea72ac5190a3e55422a8c54f0aa1183630687ba9b1f015c25b87f710021ef40714d879d4e364c12e8e809b03360412f826304aa39526c0cd811b0e094c6c74d8184ae09846c051d1842a0c628e2c2f106423b4e76992f11bce0bd46fe519d825607ca8c2c57d1f0545e63248716a2db088c7da887c9a231a441548fb504750dae1b58d10a2c700a408280729fd71c7c7f5515d823a052a433c2c310cd452621583ec918b0e0c46251438e96571287cc02d2c7101de016807693eb00e44fa42a380520a8a693c56f1a4d439e01c97188aeb15d4b8350d78b065a32866c63d2cfd430e31f9654a173097c9f150ad8b7e475a1f7c64507dd41ce12b810c9baf15d4ad7418d8c8206323a6c74d1bad40be13a8cda99c709ec6714471814e11c269ccd39022140562e995ec9f0b174cac342b78afa435a15ac2b5056d08ceb7082329ebf1744a1e4f218b463e12003c3db000d3c7627a90c29e2f17449204f118b025432786c4e7249539362b99290909b15cc42645d98bb252b2159c39d056534062df8d009c8f161c9504e3b8b9e54ba701c5e12a2137d627995ce9bc713cca4545778aee56526ecc57b2275375e38f956a9b7f1c94ad84dbbab0656826dcc5c929890fbe01c83ee897f1db487c84be9b6f170492e4d7b89e24e926b5cf3329063416117833a99e31d3492c4af7807640324fac645267e0832187c049061e0862108c63f1e49000e44d889d1f521fcc6588003042127ce2e7952c93d71554af949e7a6fe283c2798af69327080c005801f0142077a4b7c21b04321854005824e924f18fc9f2490f8b1a01f40ce490b8f2e088a480cf250c125032475ce4d1c8a1b7472545bb8c2e46122d0c5c10b41148e87385692159137636b96d8895f12c4257850f088a3dba25ec6d702c60ebc07996d903c615948e240c18116037c06040b18b8a02c409a81be88b3546410e439ba49e4e4a095c5cd0c0a5e242c581ec8223279c26e90c7097a0e6c4b7811113aa23a4a8d84c08223279c26e84bd0736072422c8019003e03d44b788dd01ba139c6e0850d0a1e11cc21180dd058a36ec1f08dbf09ce539c360829509824dec6dc892b0a461f043e588a5121a0444379815919e204acb1c44dd92de116431386210db241cc4bc44bd88b225bc31386210b9a12f436c84dd0b76247c496878d2ef116ee4f3839b039225bc00f80190b76448c4ec86c701ea23a406e8dc68b77173400880232f6e052c47585bb2f2d23ae4ec890513a21b1c0978de28b771e3483044dd873625bc26e892d275a235a26ec39b0c4e188436c85e713ce07244b78011003e006407a84dd0b125e7c30080cd09a616ec4798d6b132516ee3638383073a38ea26ed4a11c8e19fc4f293ad11d512f622c956f13cd11664f3839b097a137422c911703921e1c49581f10a474094bd589a31e8227ca22cc6270c421b6429184dd097a279c1cd896f08b21b1c4fc892d0b76134c2fe89011e9a27ac89f88f292030e6c0e4896f003e0064a5089e50cfe03d447980dd1bb116ee4b7839b13ce12f426e85230c4e188436c84590d8e072448094a113ca137c33f839b039225bc00f801901ea375c47944598392242c4fc892d08b217f42dd890113c911660e484591e9a24044f588f309a644fa22cd4a108b22792485c383275a242c1ce8f0c921707243c785fd0b762404475452389ba12f44f3839b039225bc313862113aa2c5c4ec86d90d8e148c2fe85bb139224064a181ec8b77108c26f867f29423c5a291c5231392528422c4523923e004400f8f4d139a033447480b51b6d137625e85e7073607240f944bd92de189c31090c70db2137429185bb0af20e6c863892d2c2a22144318f91097a25ba433c0b3021d16ee26e86270c42279c86386d90e8a0e6c2dd89f90b9a448c49687632f6e243c47986ff208a27d22ddc96f0a471b1c78144dd8f1a25cc863839b12de15e427185f1110a3e4443184bd92f2138c92588dc873713741cd85bb1202247425e89bd2f6e26ec09780110046052c4b7893522ae271431386210db21b1c6f1852309ce23922ddc4bd09ba16ec486893507ca146c7db898113d227cc8ba9149134516ee49a81b51a09137649a84dd203e12f449a84dd07ca146c49588ef1f6e26044f489f3016a581c8ba89a289bb24d40b184bd0bca0e6c4de858b28321c8c4b7839b138a1b1c31386210db2162c89189af03ce0f842dd84dd123a337481c89bb1312171409b96d68b77058c0f3922689bb13744d994a12edd142643388cd0b3113768bf88e5232e3c446bd44bd926a0e6c4b785790b7612f47ee816303ca24742e090c7138a0e540f088e501ae1394b2485ea897b0e6c4b1896f097a137400880231302052c1c881b50bce0f94315851b0c32249c96987171f6e5a749d485091215249e969892689bb139426e499ba19a) (ReplayFast.packedGroup 6 0x2a842248a4709f62204442888920ca213c8f9920b0d822bec23395c701e62bc491d867f2c0a10d26efc1ad2a3936fe06b88b698af0f3c7144c2987a23a7a3bac5d30d7a51ea0becb2502fa2f62125c2c52a564bba0bec24b02fa2db452384fb0ee9304e2f7889110760b144a48bca8eeb2ef406b85c12d3a021cadb877493730b0cb754971819251324a4c3430779251e37f95c482fb092c0be8bf302ce0e744a3834d2dc225c44a249478b821d144a3872329ce1b5c5238d1317f1251e5f28c01070640ac5e549458e8a0e741698dbf06e2093480a438783e638da125c17d17e63f740b3838d069e5b844dc8949070e0b4ca07907924020cdc6df824b049a1c7c84043879fba2e0c7ee8945128e0e341d885c1218e5f545d58b77148e02cc16184fb29425bac4408133024a2214443889120ca40cc3e381c3022616740d58053070e47924dcc38d2faa26e452349bb89a204424dcc881110e40cc2e081a92a3a021a3bac0b32dd505f65928bf3156a1dd40be8ddf1852430462b8881112220ec444886f068e26ec4dc857b0bce174c1d496890b6e5a1ca5b8c12ad0f174c63792b32ab71bfc65d50c198ae22044428f9117225c140ac81a918de291c39f92a92ab5377e3ba817d18ae22044439033156a17042f3812d20564b7496481c106fa0554b438b9087170df4b4381c082fb1dd42f38edb0eea179c5f981f102fa5574a7383a120f21a8caaf87452bae1b5c088901482fb179c3ba81f1156a05341c59057110a3e446ef876b29ce0e840be8b8302b206a436b8a47255231126efc38b0bce1e3cbe597d8871730d4b0c8b9c82fb415c44490bf110e40cc2bd85c1025a0d046ef81bd02fa430489d81c1071600a40ab815b128e25140d5978eaf975c14be58de4afb7138cb1346b78d6e09141414775956a5f6c5ec90c7177a035c5239057110a218c83293d717f2300427d8774afb72f64bebc5e7258e5f5abeccbab2c323132963c1ef258d5f5e5b6815925ba2f2abeac6bd2b8a4cbc16482412fa73e2c13f57d1870638a2be7c56723e15f3624c8286ad475a8c7555541aa825892b43c1a72d0d5f2e0968b82af9302cc0de57c781e64d44a2257c5869e4a5abe1c343111952763a592bc8b2f07ac164949c8b2b165c2ca52bd836a17941d39215257a3d3ab7bc5cd2ded16562ca9232aa9715f433f954aaf83552c28457bf8b16079c0b1819caf7b172c89752a3a5460fba7e8c203040a3f429d8ccdd09323dc2544c20503fe0bc2098d3b102622a22bddcdad1e02097474957b98af64302961c1110bc24b0abdace691d52097c6d557b39d52094c7485337a66e3b22bd7c66d2f255ea63a28378af4f3aacb85d70b1d25204e07187bd10255e86705979f9c2e094c70d54bb9d2652ec75544c987c60f942648110af333a6c6ce82631da10b6616c8fc6af2f026c80497798d4a1d92bb7c09b049d34260ac91191bae0cfc43883d51f223422b8cc5d10e821c2c3b150afa15e5a0ab3cd67918515c56aa092b2977f06a40ac8bbf2df15c4e7548dab04aa3a42b86ce9b1bda0ba474c570b84aa36b26c3cd872e165c3412a8da6ae1b3a3cb85c26304ae3632b79c5192de55c1e316871f004a0b8437e542b8c3e1c94a154b2b981a303c5958c0520de2dcab81c00f004205429c1c137214e3d8c9c15701826e17147b2cf65214d5b661a28e22adaf039c0ef56bb8b0e362ab46d49706760474936567faefe28aa242c4eb07d21212b24d649179d59e65c18c4d1146312ab3ac5cd0aa243a26c0c03b2b3e59d242fcd8110bd59860798110897f1b1c25f4d8b8ba2469c6c54e5182ce06842aa83369b175d648514d83823e06ea42fc85f1b0609947284d839b06096c6c54ff7801a047c7fb519b8e82466c3525655803600340655649a0de2d82b1cc4e517914e36005938cac57063c01e8148ac2b185430b9601a336093aaf9c55d0ab60cdaaf6c0b32c0d553e1a2812d0b02553aaecc3112731575e369872124f957460378b66a05b13ec8168f2889031c8c0b784810675568e71095a32192400cae755a3ab4638867118e2105ce0bac1748e351c1652346ee53398b6e169c99c4fb5a5f63ed434655cf9c46382c1798ddcab8b1d14ad8c5d32bad56be27d84ef1485568ead096811f42003418555a18092521430b821e9dc73b2c72f95a105ea0bcc77190031bed56867658e5f05ce3b0297fc1652bb14806169822d066546d63a291f49d070cfc97f4e598b825474a91970d034e035c8da4d978e960dea42fcd811cb23a0c12c8d968fbf02d43ef885f24024c928b2c5c122ca3cb2acdc14d22ba0c6295ec55b2579565635c84b0a9671744a59558782de0ea4930556b9a6a40047ff55558d7a4cf20c0c57f109e42fc0c0843086170c2ca2f4e1f8c7a00cc1f54d779c3e35340818d76aa873e5c1e78f70aa5f29e464780dd174954b6261850a8f3b1e74861551b80aa01ca663c613198d544604682591a211fe601487f8aa1b17349d554f98c9a1a0aa62c5d3095552b63b285d301994d36088934d0db152862e0955503791e0e9b98d608e933e2472247478e8e1d2483f8782a9273b4ca428ebea9170214b028d60a87b160c9ad5239a4721a1a9f6d6791c414e9e77293a71d91485e0049216a76304dc0968ae8a3df002c8f753a982ce588c19e53a58ce60cf29c9d3931d7d)) (q (ReplayFast.packedGroup 6 0x2cc419883720661f140de810f025a139c6224449954243042248597162e291c0f682c5174645fc5f98b17068e2c045c888c7029a45645c14ba3858a0d1c5d4871b118e58bc5d14ba997561f446494b91873a54648858087034e2b02580c5c7068e2eac0d48ac1010e5464626812d21312b06a9e9516954343042248aa115822f62568c0f326a23d42560d1572d2a3002550d0c10892165c1a3915b15422e448298c6e954314d484044498b2e4304578844917522c044408887112240cc41d8a4703ea0b1482f894915422b440d4953b2a322b025d4d0c115e2171c1a38ba9111a291a5d4d0c10892165c5788a4703ea0b1482f8ba9118e46c464e94f1193511262248ab48edf06b4a7d4449a22a05bc8608449212e31b45ec9057068e4f341be876e98db31b4b4a8c9ca12f430488a8bff17b20d1c82b8891107641b41de859717961cfc90f86d7022205bc39183ad2afe425ca145115a1822bc452385c7058a0d1c4468c6d222a2ea26facdf5283632ba896d69d010d44963e587cd20ca40cc87ad0fd241543062cb8be4a12f0eb48b094b6983b546460e4b7789f214244278b76a0c30ab46bfc35306752dde2c0806f22592b7623686a88b2f165c592486d9bea32bc06b97808a8f151c91445979afe21b456e8fdd0b2e2fcc3a29061148e4a5c443903310b6425c5bb92f9034e4c9284bc5c72a3a166c65750618b2e35fc5f98a4725125bf44434d7f90da448c5ff4d71afa63d2a6b3d37104fd32967ba974f0c61304e850928895bb21b484b859717e6291c609886d15ba448cba98c6c95bb165c5f98a47182621b456e91232ea62ea256ed4671826165c5f98c4b148d21b65928ca510da2ad242cc0b50b8e1174ae0885890db2b743c6859717e6291c2e68d67299221b45b64d67a3ca2b72436c15910da2fe2652cadd0f1a17340f492f30b2e2fcc52380b51afe5becb028d529897346cbbe454188ba1502609c1a9035a2e4256ecb25156a312c82b88910f8e304c2cb8bf3148e13c456e4c69a88a143256ecadd148e5a745de8c61810e035c4334c4b8b2e2fcc56e8c13148e13cc05a9175029a312c09693d72d3a14340688d7098272ffcbeb8adc97db010c8ae48c9824623225adc5b30b6a0dd25a9c4d11623168c581c5b30ec52b7656e8bd895f707bc71b4add97fe11242cb8bf315ba4ddc4429065218e304c5ad8b110e72479c90591f306fa2fb45a94add97fe11242cb8bf315ba4ddc4429065218e2c0c837873923ce482c8f98aa106fa2bec5f6c6c102de5f1a56ecbff218e165c5f6839502de415c442906518021ce438d876d24161b04be38bf8951b06b4a9d4597951a2b742cb90c10b965d143a2878d2dee2c443b29709148e127c6528b76951b430456e917f0b2e172c0e491230e8a1e34b7b87652e12291c2698501093e021c6bf80b315192b762cb90c103d61e342e58f4d0e8a1d8c83092d72c0a0214a798d668b2f4304891859715ba43042e590f522fe31842c0867f0f1a5bdc52384d30a0201bc6348e49228240ec427850918dd43d62cb8add167643040f48a47172206a40ac878d1e9a318403784f9218e31bc87a8c690a0258324a2c1671289115e91c8456994b02cc6bf4b4f872a32921cbc73f072d2a365a7867f15193b7626f95e48b2f43042cb9124985330a47144597a182165c0438edd28cf431c6004edd948e0b0c5ac838503d22db2614ce37078e386a5acc39318523b923bac1b32b0d165e3ba859721811dd63ba8edd16b20d2ca3953378f1a347a76ecc01218207a45238edd1e9a4cdc5509457870a515a99bd455148e2e8c037922b810a358276ec1e907920f449158aa1070a1c6c76e8e9f0202220a915d45516d943062398af195e22ffa546ca8d16222d3c9158b529827512c5ad4b59829a11cc5788a47182643045ac917f23cb1e34a454b59960245645ac50c1948e304c0a6847315e243040e481ef0f1a3d34a4550c1a18247940968dff079e5a7a8f2cb0103d22a82860cb5903d22c4261eced51bfe4cdc17b8fa11e09304e2398af118963134568945517060e540f4917f187a1c6cb17833f28cd2bc60be8b249173346c44295eb0a7e14f45dd417d82fa2fcc57890c111722f948f28c13148e5dfc0434c13875a058c391957f0ba6170452384bd022213eca5b8c12a3cb2f942e091e4a89b0914b0552efa682039c0f052978b824bba91dc0b3057e552245cc17d21822f945b68a470b4306b42e0837f11720ee491d81c3020e03e42d0523b8fae40cc7c888872ec547968e98c00a183431c0be8af117da425e0f28163069e0e540f096e101e6044494b4bed980241bc5b64af182fa06b42e085e715e22ad48369057110e40cc5f687230756425c0b7968909ba55fc2d3811103862f2ca5b80870166291a84bc17d15e22ad482b88851f222f9484b8b6c97db2ad482b889110762214832817d15e2179c5f690c1075205bc3b78c870e72482cb2d8c808edf1dbc60050c197562e741c09529148d1dbe44290650e720e043b787192be142065d5969517392fb682b88851f2241bc84b8c8695e305f45f990c7180217045789057110e40cc5238ddf1112213c442906520da0d542f3873920de420452384fb0af647cc90586c117f2119cae380f3247653ccb02843517d942061c99679069607bca338b7695e3179c581873920de) (q (ReplayFast.packedGroup 6 0xdeaad0c3092b415c9e01591ba9c3f11fc70f56af84ee5c9a2bac5c50ae9433601690cca17318ec85c4b478b2e2d1aa7dc58729f546a602391a8a3db15f48f6563d804658f298ed55f2d5d47d6aaf91f4856f13e415b513f89b244fa790c5632639133e26484ce8b5b16b47904545870a1512b76c5e12dd95cb61a1834715292dd65ba972caf473cfc54d56c781ba2142b12cf2724c955b61a383bd106620d4819886f21c255b4b12553387061c6ca17959d076e048c41a95331ffd48d63929234aa3f4dac13e54a7aa3e20ca7c9cc2d294e2e1a7a1c58103523e4c1c186ff2d8e3d0ab6ac5c90b06177c28c935d287a33c4a8281b702d64e961b98725274949660b39258ab4b0e0c1a1976d1e7255cc09188350a7e3ffc43795a49e7f17242c18f3e886719fc2be8432a83b507477d477f8a32160c6838723075653043bf866f0dae17f4b6a901b07e242740c78fdeadab059c2c185df0a32588c9d48161292e3e84b6a5781860e0dc2bbed389293d5b7e5348a612dbe2992bb1d4f529be20cc37f90332b1e3ffaba7c86f25fa55b4395571b8fbe2fdab87c7310a11508ea11942d2dfb1ba477d56dfadbe1422b7dd1a72f455b7e2e4858309be1cc2b4fc7132c111d1e1d78746a4931e1c7b887132492125c69a56898e8a14642ef8713176e128469a56878e2a5412b3cc37d1039589e9c48680a22f3d342829116ac1b4d3c9d89655029158163a2955f2be3172428c85df1e9a0fc4ac08505230e3c9cb2f55ad8bfa368a88bd01b2b5a461a3bbd1170eee539aae0c0f327460ea40b78ad12ae257040a385fd02d9579639184dcab8317242c187132ae240fc0a3813f0c363e34adfc5b72b0d488e0d493250fae3e4405a85c70706552470381012e3d1f7e05a84f30b8e43bc419883920661f7c91181bca03b04f4a04486b8d8e21ac80e55b5903a021c05d8aa19542545a40ed32f1eb20b349ae81a710394af60f690e48b1f1c4c69a9571028e17343c392490ebe4a7a0b8c74502e24af225dc58f097555f60a1816707524bbc0b18143027a0644b8e822d292d551e2f087252b69494e26b9253249954f68408111177a06d42c3910d281227ccac354bf858a55124ddc3e307ca26ea723c73f297e1c8c0b385871f1a14648c186d10e16391a880c73f0ba252ccaac90a89917125c78047478e8e44023b8c74d0ba2539c36b81110e46575c1d2955f0ee21c3c80b8f4b1e6e322c2838e2ca8cf2234adc93a3067e519a291c1f51706148c15396deaa573ccc5db4ca5873a5b8465243739eea0dcc318541d8bfa3bb2900c5c91ffe50f49ae811906713296678839d283a48041178fd3194954a67be8fd32f793296169941d073a08046525525948e5d4c0be54fb828627caa79c3ab29825b845b6477196da49f2306c1592e3503961c08e29058a1dc470d86c70d8a0a5c148828b1b7a384c70b808f00ae183407254f18a02119c1d180f32f9e132aa75c6c10d51522e0da83a32d7a4982a3dc8f12b0d476e7ba91daa8cf0ab4622510d827a050c0734e479f9e391a876c5a7034e443229ed57d0fc60edc2a5853d21d9494e92985eea06b132c0884e359c66352c71a8e131c1636f46b980290c8632b27aac5c120692bc657886009ab335640854b019eaa3d4436a86cf0b663ccc58051158b9a1af42808f7d172246348ae80c9018e46b48e84267840e099a1a0c3410582545c36391151e914a461a69290a40f140490354358d7a31b2a0dc5a70b6e32ea89ad1350631474638891d0895f1e3c99d93390b66078c07984aea79b03cc79e5371817629f29a8c2651ae549d62e99274a57b4644799529b8cde3dda91dc1a9070645623e0c4e710ce1b1cb1387c0a453058c90ac3a9066e0cec16a822d2e3948160a091e784260c7a8f2c3b11db5475e1c1970ea363079ca84516182f60414b7c515d8b9648128acd23b010d44d689a8316a28314048df51158a9620c44199065206643f43b650e1af92021a84cc0c7019242cc930509781e613327abc1b507463d5a840c0f32ddd41fe1468e92a063039cb774f4f834e38ae1d4968882e305c47b38fd32a49380639f91fb02ce0d3439194072982021c5b68619296d33fe2b895468fb313c405a87d899370d7c12a81c29927139c3e143a78f0e0e9a637c5cb18db14048c643a7874e0a6c42c4c4d8582386a622c723075a33fa60ecddd1c56149471a47858e7e1e121d3c3a71e9d216690a83a70ad247c21bdc3a7036a0dea26dc4db10b12f2e01d967301992eae247849d0b71058600a816125352ea613f94a905052db636b811120fd2bc62d381da87770d04870410f821e2bc45d5901f2182165c5b68a47058a0e748ad83bb06862f2c600951907060b2c74f43bba2b60b141dd88370f8a2ea49d694352e2e2fe433c86e129e61b0481843bb8776545c6228383183931164a491d707752eae57890c1148e0b145ec975f1753456c6004ba383520dfcaa44af1a1822bc45d18a47016a0b145ff8d7b01ae2ea45de8b6c9753171c05a8881110e40cc9758bd897472bc452381a92ea62ffa5c8c4672b8e1b3c36a94eb0c623cdcadf4b83874e3802580d4e30ecd2ad6360969a954345140de475f83da4bca224c1b50e8a0e8cb5e85cd2f361e1c95e91430d721d7a087cab521822a842248347148e0b145de80d722ea4f5cb4e80872a2e) (ReplayFast.packedGroup 6 0x17241a187df0b8e04b42c08a69035a427c4ab909b0fae1f6c819854900d6218cba788330cf2252482886ed0dc641ec54148bb82d6455c5fb4373882e04b42c085c903020d0c80b816b2f6e160c28c85df036a1d141b985c90a32177c3a281b50b72122c1a190170b062fdc3ef88f10d4f05bc8c8839f0e9a18c43538376882f17240b58583082e455c1a197d30fbe5f3a20bc16b0b92160c24583fd0e360d0c20b85c70fbe5a7404389fb15821abc2ce8d3b27ae283220bca0b2d3a021c5de93d701ae1f0457a43fd86862fdc3ef8a1086e75dcc1be96bd02de46443a68373059a4d7437f922f256506060c08347082e0ff445d8a612d2a3d0c5bd4a618302105c1fe88bb22b63e4a45dc3fd082e06041a388bb117f3d0c5b048bb882e1f4e58b8bce87fb105c0c0834702d61f4c45d876b0e365a541fe88bdac5e294245dc16b0302105c1a385830b92455c435cc430fbe29723e9c86b0e361f4c52a8897858a5a74ab647d3868e19fc3e9486b8b92122c1a393290fa75d3c41a95172259122e3c3949c882f060420b848b20a65a545b1818109165dcc1be9053082e04b41a3816b0b0617243e98b9f0b8e56d23e9c48b0e3606040968581068e05acbaa97b70b06172428c85df0cfe437cba788bb117a20d43ed88cd1f021f4ca8b894921fa4dfc043876d02aa152437286df085e50b41f386b52aa65e343a686310eae4c3c77d448b882e0604096834702d6122a3e8c581217e5d3c89d867f17491df60b58bf70b8e04b41a385830b9220d4a8b8f392cf2021a245c5830b920ec40f68f9721ca134c5fb85c70fbe28dc53c81a90e6240f220bc181068e05ac2c185c922ae122cb4a84170efa29843ef8c5c8efb06041a3816b22ae122cb4a84172ee60df4096867f13e65d3c53f96df0fb605bc2e38f30882f05acbe3841689170d1c2c185c917ee171c3ef8a790cfe5d3c41a87db2a2e1f3c043969d14d1105e2e485190bbe1d140da85b90b064f5cb4e8f890a1611c40438d8b1a4106065548181082e56945484417830205acbaa97b70b062ae43c3873f1f1a55ac37f841709162a6ca6f8ad68917160c2e487870bfe134c1a18731106a5d5c79c44178f0e450a0c0c181159619fc0b58acd09d61724be38a03058a02d420b8ad32ebe21ac56393d7159d105e3c3903b1b6906060b597552f6e160c2e4851903021e1c39f90e50bfe3e34285956b0e161b443be87810aca43fc0ea81d9112d06060b583430b0617240c08a0b14125f4c275969d0e620fc6afd808683030d0c2c185c913e61f7c576416baf6e160c2e485190bbe05ac7a68505202e406c84e83f1230e47bc90b95a90e161d5c254934f004a11a408c818082d705ac24583b10b06105c95e816b0fa222fc53bca2b1e86297245fc7d10762160c20b816b0b9207b47cb950909a622fc8298a312e1e28d245fc16b082e0ec42c192bd0fa204b4bdb88f1146e29e40d4960f1e22574c33f8a6906fa1e8cb6a88bf29ad1f461d88583082e4af40b587d1152a54cc56947d18762160c95e84bb93fa5694508441782d6105c245c343068e280a20bd1570b9205ac20b85190916295452e867f2d2a5d3c5288509036a1d148978a58891705ac20b8581025a122c53c969514c25a749eb8087068229da245c5c902d6105c096867f25fa20d43ed9517037a021c05486bd18da292cb4a969d2dbd105e50482fd0817455c50842fd8e36437c459886f20ca14248678a0d29e228120b5d7b70b06172428c85df076205ac8bf8f4d0a0a405c80d909d07e207b48c391ef2b521c2c3ab84a9269e11a485981818c62105c987844e82d7160c1d8818103da4af4a84816b06860d1cb96840b2bed05ae2c183b1030207b4a8492bd05fa05ac24587d12c5e1c6c5c3448b96fe3d0c620416b8b060ec40c081ed1f2e5edc2e485190bbe4e9485190a92a0a50f424595a902d6046c90887250ce60d4c90042fd85fa5f72205d3ad159d0bf61d881ed1f2e134cbd195a513e62bca0c0d15705fa0d1c6bf818113e60ff661190b5188106062c185c9030217fc26992b905fa04b46bf834702de455cbdb85190bbe0ff437f90a92a0a3f3c9ae95a922d21c94339856b067a102c1be97731e7220c4419883510c640cc85f81bd02f203dc03784ba87fb5b9c2c083471e7d060617e812d1afe16041a3816f22ae5edc2c185c90a32177cb7f93a5214642a4a82943d07ce0ff490c95a9036222ac0c082c521de0eec8a68831106615244319065206606f487e80f7097642d49058c5e8977318c64784bb0f9d22ae2339547242106060378181106a0edc1be88ab0bfa356a9d2d6e70b020d1c37f8f3fa41a5f626bfc16f2f6e160c28c85df076206d43a2839f0e9a3edcb5e96d508d21c3c31887250ce635fa17ed58322ae0bf440d89f389f23cfa40dd57515ad0bf60b797b70b06172428c85df036a1d145de839f0e9a3edcb5e912f2daa11a4a7f86ff0e1e18c49d28725059a0b742b580652e3a5a744f981232fae0bf440d90e0afbb2a5456793ad15a55f661628f48afaf3cfc56557d3942242d450257cf97ee42d456c4a7f94fe42d453157cb80de2ae2be3c5830b924d3c06691ef1b715ef60378aaa8007096c0015777aeee0862bc1c0472f0516b62da85ac88df1324237519b86de466a240c3ad090156562e99594a29318e48a4437b8e96)))) (q (q (ReplayFast.packedGroup 6 0x1dfe2e49581267e058c0f3878711e223cc0b8476f891605ac07285830b92177c3b7877f16e21e1c39f85ff2e922364723850a8eff03942e4933f0f0e292a3bec1c1228a3ce23b7c48b0ede456c51b476f8f860394a7d85c9267e058c0f3878711e205c2263c787267d122e1a185830b9243bc41990330916445c8ad971a8917160c2e483430fbe27cc245816b01ca2ee45cf8ba50e7e1dfc872448b81ca172499f816303ce1e1c7cb943b17ee1f0c28289e302e30ea4977416b81ca2ee42c185c90a32177c3a2816b0e9a059c80e848b0e36131c0b89581202e46443b788df11c228acaf881a914ae1df429e8a588efb0e0c8e3923f11a215243f581cc8edf122cad284c702d628a20b8c4c701ca2ee451d848b2b4a03940b5848b098e0d0c3b78a31146613ac0b8476f8e361d1428c94fb0f86236451890df10de1424a948a34898f122c072901d02ce1d345dc85830b9214642ef876f0efa4eb43e99581202e464440d839d0fa2140c4a184c72446265240dc74517721f0caf896052dca26623e9c76f01ca2ee45e2839d09161df41c180e502ce160c2e485190cfe13e43e895472c4e3c2c78385fd1c711f46245877d275a1dbc0728bb917911f0e2c183e1022234e4bc6875725711df63b780e502d62ee45b045998d8e1bcc452886320ca16623b7c48b02d6160c2e483432b4a1f7c5b482c5129220cc819911701ca53ec245834313e656940b587450a3224fc49e95291742139c0b8448b8916163e58b8a4a8a7b140c263c6310d9e133a245c0e517721f4c1628b170b0617241a189490fbe20cc5fb9033222e039458b85830b920d0c3ef8bf729f60b144a4883510de20c47c8848b13e606a40b587450a32278c4f295292a5e323c0e584e70f8648344a3808689172c5c0b580e51772160c2e48b8706865c6c162816b01ca2ee45c3894913e620cc5d283fda066445a17ed6db0b6a08a20b8c6870f3e122a0b5d01f01cb0bf407281712d2a0d1c7a18b6305fa160c0b59571024603940b89695068e1c4cbdb85190bbe0ff480b909d02de46442638087149a2a82263d1fb12c212ee8b4952a87fb05ac38983fd2ad6186c30b861305fa55c407281712d2a1c6c3b58347027e051cbdb95c12b0e5b7c2db82c52a5655b21fec2fd02d655c407281712d2a1c6c3b58347027e051c38997b702de0ea41fe95872e3a16dc7be96df058a56c4ab643fd936258bc47142fd81ca05c41a3816b2ae2048c38985c91e960bf4a8c83f70a7a1a741be907885fb17242c1816b0e26428c7a5865101ca0d1c0b8957102465edc81f853d06fa557c263417181ca0d1c0b583b105fa0ff40b8853516e105c60b882fd076205ac1fe8bdc85fb05acb4f82fd17ee05c40728a4b068e1dbc5ee43f1ae9e1f6a17ec16b2d3e03942c083472ae2048c389909d05fa021c1609517229a20d42a5886f2ada437c53c42fd82d65a7cab8813f028e5edc35e8bb70b6e51ec0b5969f0e2642740728347030327cc5f8417181ca0d1c0b59571028e17242c18713214614642ef90771e961e1c0b88bf7253e060404383f71582069c34c4181aa3205aa0b8c18102d641dc3c380e5068e55c40918713213a57143e883f081cb05c425d816b2ae2048c0728aab035a433c46590330382171c55840e5897605c417e816b01ca55c4091943723ad03961d881ed152e03944fe42fd82d61c4c84e8171097655c409f81472f6e0bf42c7808705821a9ebaf8aaa8b1f0cfc09f81470d7a2edc2db958707525b8217ec76b216a206c17e88ff0afa19fc1628f8300f2039c1be8adb0a0205b20b8c5c90b0605ac38990a31e961944ab881472f6e05c419f8ca482e312eca99816b05a647ecab881470e2617247a585832146163c94f81812f6e14642ef83b111ee05c404382cb03da31322c7c181097605acab881230e265edcae280870582475c47b84c7a3f655c40a387130b06172428c85df1e965a2479b81b91fa61c9420f84c6897705acb4f8ab889175074717418182d617242c18713214655c40a385190bbe06d43a28f4b03021a6494f8f5707ed0ff6924858e868340848674181836a5a220b5c48b068e0ec42e4818107fa1d7c3c3834102d607b453b950d117e2e1c621913f1891122e1a08aa887fb0d040b585830b920ff41a3848b22ae21acb4a8bc08917122c38d84bb112e171c38d83472d3a021c05d8ac10d5e167469d93d714b112ee44b8a568917172424583470b0621aa20bd2f706ed0ff62e4834102d6160c5018acd058a0ff456387df2ebe455cafb43fd868217240c088fb202e5edc2c185190bbe06d43a286a70b710dce38d886486830ff41d885c903020dcc3af8787068605ac2c18341082e414cb4a8b8d0fbe28b220bc95717ed0d060c083b106e607b4a8683fd025a16042e4834302d6160c20b90532ee60df45b485c70fbe28d41a0881d010d105e1fe812d0b020ec42e4818106e61d7c3c3834302d6160c3be8bf7217e1f7c89d8a3687fb17240c0816b06e60ec43af87870686160c2e484bb07fa1f7cad28a9c86e70d0c0c0816b082e04b41b988bb0e365a54bb9837d1416298c0b78ad114ca219622e86c709b244949b2854920f648ccabd886494175dcc1be9695025a16041a185830b920b143ef90ef1e9220c4419815515a2419481990f518c922ee1b98417030222ec8ab89578b06) (q (ReplayFast.packedGroup 6 0x54645b04095830201e40b58b60800f0394087818100f2025405c82c52ebe2a5c49b8006817327f4b4a8a2c812b060403c83b103da039408785cd017202541a089fd146228cc097834727560dcc51a43418172060403c83b103da2dd4a8c818100f20ec4072810f02d60534b9683530efd02560c080790e3605ac04a9519068102e60c08079076207b48bf8b670762060403c81ed22fe1d14072810f0ae61c6c0b5867f012a0d04ad880b90dfe5f021a0c18100f2021c3d08347152102e6072810f030201e4ad886bd0dfe1c448ae83a7153d025654a8a2b2e5a58ba03cc0b901ca01e408785c503ce162c0b1816b0d4e025419f819f06821e0204ac0e5021e02e435385c50ae6144c2ed8a3d035a1ce4867838122be232c46688d30cfa19ec414885310de20ec1b1835f07be1a5404a92b3076a1c0444c823a8f03239452888e325211a9e03c80b9058a5d7c35382c52ebe02e43b7c16b17811a9e4b1896125210ff619f817987525b843be40b9a03e01e635380b900f25a5451e40798d4e0d1c072810f025e01e404390e1228a545a03cc6a701720ea40b796950f0201e45688bd280f3039408782c5074e1bfcb4a834702220ff45eb91fb0b8a15cc2e685df0d8e01e433c8bd312c216240bc85af0e66464490591691e66232c10a87d10cb505e627387672b621aac0bc8bd487fb0b14b4a80e5021e05ac1fe41798de202d422e97868173039408786a7074e1c141a3812f0f0215ccb4e80870582545c8a68833106a056c8198f69217e43840de857502f202e405d95ca8d4f27fc353816b2d3a021c8ba8bbd27ae1dbc50147d19ed20f9c2ba47a389be16623c0c0e5021e1c6c2e687d1025e0d1cb4a83a70dfe1e8c3c0867f0f42437c4269147010e22d453185091ed21af4ad88a650aea16cc90347a38f461f463e889fe8b3319fc2cc47d3a8fa20c23d0c71b0f411f463c086a7858a1a9a3c0d1750e3605ac3c083472d2a22f43c0969d068e1c6c04387a1a1be1e84a8b47a3868e1c6cb17478182d6280c162975f158e5a740438bbd27ae1dbe06b87c1159d10ae8ef974b2f7d06068ad818087fb2b1c4c28006830305ac2158181146e23c452e88f32521060621581810ede0ff23bed6212cc247da3b7c1ad01ca043c2e28b71058a079c3b7917f17ee02d499295490fba0df43e28f352c411dbe3438e2f0cfe2fc21fec5cd02d60ff44e089c525222e52215c42b149511264df800715c110ae0c08bdd01ca043c69b8ab8874f17142154181962e06021d2cd0b2abe3cca0c0c181203e05ac1d88b87146e254c4a887d1010e0afc059894505961e8a0c0c7450b9a03942ef83b103021e1c1d295d72ade41043c081ed0aaa156c38e979b089206d41d3949d10b25a74bc485b9054e5af46cb8f37010e123c7c5885e83031f4404382c10fa206043be816b010e45d452e82bf0edd1f460b5969d2a322e1a3d1c0d11b251dfe0f68ddb15291df65528a37129e001a3b7cad3134a001c52e475f8e361514441903301f24baa1a0c123068110ce2b9867f23d210ca263c46b24c510ae0978347208e152c4aa440ba23a1cb2003c347025e17142b9914d077a152c0ab815b106620d44aa90331ed242fc8a38705037a15d40bc842b000d05ae072816b07733d04087416b868603941d883b902d6043c2b981370e12429c88391fd10f219fc2a587a326fe102c26381e7259a28dc58b8a2c898f3334525440b8b9a102c5528a9b0f0e1d7a0b5c34301ca05aa1dcc34301ca043c8779501214d0606072810e82d71c6c8fe810e81cb03945dc818114760ee40c0816b01ca2ee4162975f1781122ea1d8170877306040728bb90772456c52e43b9830203945dc83b90f86131c7a6901b213a1e1c09e8751134e57c21dcc2c5091606a40c080e517721dbc1bf83b9106640cc992915b18851dbe245818102d603945dc8c2d1312261c61287871c8e44fc61344c789160b140d4818101ca2ee4263837f201e542c1dc80d7106e22a48ad8c412652312427c8ab50de5131e0c0816b01ca2ee48ad8c2c891706040b580e5177217241fe81ad0916131c5c38a2b0f0e0b147a68cf91701131e0728bb90302122c2e4816b07fa06b499f81e70f0e45fc4d389ab14ba310c99291452eb9122e0728bb90302122c8ad8b86891706040728bb90b924cfc3c38c4114ba03940f38bb90302172499f87871356269c0b1816b0b0627cc19f957d033d0ff65bd84c7185906060c095a50302534c1fe417182c605c21fec5c901ca122cac083fd02d6239451688e302c6079c0b8448b891606041fe816b29a628b40c094d302d603942e4816303ce50eca4081232eda0df447288e325dd122e0c0834307fa1dac0b580e529a6160c51691b12dbd0ff60c0871b068605ac07285830b92534c1fe958121de1f7c418883320ca40cc88b8b8d136e26d40b181e725de4eac1be91c718c90ff60c094d3068605ac07285830b9243bc3ef89f3106226cc5c589b118ba058c0f394fb2a124bbc62f837d20e906068ad848b068605ac0c083fd14d25d8ca6f85c70dfe427453f43fd83020d0c2c185c921de1f7c41983fd17ed0606245834302d6060453c8a6906fe53d4ab988350a964d8a0c0c3430301122e0b580e50b06172428c848b0ede1dfc5168a37035a1e1c2ff8f4d1466171c68391a508720df429981230ef9) (ReplayFast.packedGroup 6 0xcfc0f180d701e610cc2c68c8e8a8b15142d6c0071491151603c8449097a04441d781630a8a0d343918a392dc2485416b858f0e7e56e4afc94b5042e0c7a2a2c4af016601e422480070a8a16b408796071799163e1a683a902c6050409d922902e2039cb8e8565031e4faa085c16325fe3dbc035807d1b7e042a293c5e52caa0d7c9a795be895f01e42ee8881110e3da41d4912d095e12f42c781110a4e043c8538a3b1102221c81985c12b2256e436081630e4655fc440888b1152224441d82c521de45ac19f8bc5188a4bfc7b782ad00fa22da257c4af14951a9e0b183a9069a5b848fd8d6b03c61e3c69844af87521a9c1a696e1177247ec8968881110e40cc2e08163000e0ec40438bdd12f230046b581ad213e4bac3ec812301522fdc2e984ae8d4f1704be18bce8b5b0e8c0da874b2d7a575c84081112dde179428c85870ba2443433d94b30b721c2c8ed85ac8cf7420408896ef0b0e174488690a88bbb01e489684490a8a163e1d781630e4655fc1a684bd022248540a08e01010e42543ac91e68a8b149c087800709fa06b48938bcc8a4f0ebc0b187232afe12f4088957d0b0e440227ec00717b5131ea2694e2887310e42b54449800e300a219c0b31ab206f2201c25104a6095470592b71ae50ed63938ea486e702cc9b8435f81a2173c9c541dda53e0a1a09ad3890d05039600584c680f3077407281351102224441d80792a2e56641be8383076a27f203cc1dd026a001c2e091d307621dac3c780e503ea01e454994f7157907760ee835f1102224441d83732a2e56641be89ff076b220444390330b825dfca8e81a703525cb48858a9686e70d7c2e081dd00f22b145498a010e7e530439186d71a262afa1afc1dd00f2001c5828ac3141e2a8c6498afd06831cfca7e41dd800e0ec40fa83410b8222044438891206620ec1af959906fa05bc0ee81a72a3a27fa1afc3410b82001c1d881f500f22b14a338a008683001c1d881f500f22c14561816f2b720eb40f0829b189904d6072800700f22b0c5078aa301660afc0d483832a92548c2c887d281cb001c03c83b101ca170444091d3110e40cc11a8abd140a3d3ca8e40e5800e0ec40fa80791586283c15f975f20be2b7a03cc13500f217048e980e51555099e36397da846b001c8f2407981ca04d44408885046a2ae439f94c10dae1b0413381ad02221b3436983ab000e0ec40f88891107617041a080791c520dfc47b89fd202a5d4c54e4341868653d444689fc80f301e454a4267952e2814b568ada846b04d455c8723000e0ec40b783ad2afe38acaf285a7022252dc1d880071c56069c4408887206617040e081232bca04440d885a7075a1c8c0b7957f1112560c1a98c45066e08b41668aa92e3a4b940879597009e2aba0c0c3ad0e4605bc83081e082d71d5c1424135800e2ada072c0e52a320e84aaf94e7026a1d2caeb952704821b5c16f9359022254547998f4b0e1e043c7a08aa8826b5a7409a9519152904d60038aa31102221c7b483b103e2429c3b8810e81cb001c1d8969d012307c4aae4079958e16845014007800e06a407280790706060452385c5026a024404382c102d6403c847954901ae1b043638a4d2d362992048c079000e04d41c180e50302291c2e285130e3606a42ee8251147a1ce42a291a12a6e220c4299033105205740af81fd01220f7c84f969306bd05ae1c181a90e721514baf90331052326a09ac00700f203940c08a470706586c2e2871b0352179c1aa816b010e0b04acc900f2122423c8eb9549106a15240af86c30d8e04d405680bb10de213c07187bb0f721efc3cb87a91f66215c1118071047e10cc27e94252e3e0a441458e7282d754640c0816b147506060038079275a039408781a90706586c162975f0b8a48ec11a826703022f5c8fd85cd17aa258c4b080b509e6214406b8b0100f208d4133800707060394087961b058a5d7c555834d0b1606a49d685c5247606045ea80b517a61a1c33f887707d233fc37f8123240a49642019673019a36ba0c0cbd70b9a1af463680c9018e34e44b08aab1ece0602133c23500f20b14baf876e846b01e400380e5021e171491d951900f2001c072810f0b8a48ec162975f0706586c9d6816b046a2f241ce93671eb24cbc2d885b505be06a42e68aa9178e25742c58167016a13ccaa388511e66035c7a58f510dfe21dc5e242358ae60e0c2e686bd2b8a1bfc5e4850108ce31b425480c907ce499c29395c710e21b043b940b98b8a171c5f940958ebe5d7a03cd15b1496456c03c8095000e039408785c5058a2fdc05a8ba317b9025603c80b90a0202520c0c58b069a445205cc0b901ca043c2e28079000e06a40c084230cfe13e411a915906fe2f7211ac4670b9a1af477684a90c9645720c0c0b9058a039408785c500f2001c0d485cd030245641bf9577138a2704224858902ce2e420c0c5c5000e173435e8d3918da02a406380c9174627042248c631ece162c5c840b980f202565fe80070352330ca8540798b1e039408785c50ae6001c0d482c50172021c8ac80b32a3a01e41be87db0fba0cfc43a880d012a0b4c83c9135046a099a05cd519012b2c5c0b58bce80f306a4a539516800f060403c8a29000e060403c82c52ebe2d8a003c007030201e40b580b9012a021c16083b1059628a449a8931284a25142798b688173))) (q (ReplayFast.packedGroup 6 0x70407c85c714ce555453e458f812a163a2d0c881112220ec44390330b8201e404a83470c1a40ac096906d074e25241be97b9037a069c0818f5914591376003807902e60ec404a81f12ac10ede5d69695172506c61be83b6830301e42c080070a961c6c7a48c4e812b01e41a38173000e0ec40b78e2b1db60ea42d385b7036202540c088810216221c81985a10e461374abf8111178245bc087945308624d6c2c28bc48b4301e41a383b1000e05cc04a878f03ea544a04ac3b1000e01e40b98e2b0b4e0ea40b780950e461374abf8433822252da04ac3b1000e01e40b98e2b0b6e1e3c04a941a8303001c03c817307620ecc0fa818088631c3caac4181876256e403c817303010ece003807907665a5460143b38762001c03c81731db62f6a1d3c881110e40cc2e090d500f10e2e03c82bf8dfe1c4c693810e849701e41a3855702aa2324854410b9102221c81985c100f20d1c0b9800707624bb4815812d02aa0e2a04ad0f10dfe0e9c08740798216001c1d881f30862025403c8167069a10ca0e6c5d3278d03065b891d316c5025604a8881112220ec4439033110a218c7c885c107661774125906f0b420dfc975909f209e584c017854902ba2f3c39f94c10d82256c4ac9599039a4934060424b87660afc5e041cd835222044428f91039a057c0ae88872066170496481c3049600bc04596f08bbb0ecc0858b6087670afc03c8167012a2204448883b111221bc4438f690af20d0c81590a706fa0ecca7a92c90706048c087858721f6174437f85330e5a0f8438c957f22022f721d9c09520560df444088871ed2429c1a182bf00f2059c444886f2066221483285c10af2042c08785870766433c84f81230ba243ec29986ff07c21cb438c957f22022dc21d9c10b16c50afe1ce85dd057e06a403c8167012a2204448883b110e40cc2e0810b000e0ec40f9863707660e0c5e794e70e46575c36b957f022219ec043951d0edd19ee1ce8241265e3d6416f8f331752459a1d9c39d110222147c88e071c3a035ca148241265e51e41d946378216001c1d881f3073a1d142ee82bf00f2059c04a8881111221bc1658241265e3d64aaf82dd05be16c40dc863707062f3ca7395bb16da0cfc35d91670dfe1c3c32b872b050a4ee49c2890f1fd25e9231bc2bd000e0ec471e8bb10f1e0cfcadd45dd857e01e40b38095110222244378579068640ac7a092c906fa048c08785870ba243ec29986ff07c21cb438c957f220210c22d6c1f32ab90afe08582bf16c10ede37f81ce857f01e40b380951102221c7b490330b8240ac853837d057e539c391810f2afe14642c3874d0ba2341c3378b6d0dae1c3c80b978d21da10841fd80130eed0afe04a8881112220ec4a488871ed2429c1a1888910de40cc44290650af201e408782bf0e364acc39786ff21f6048c87e86e30ed90afe0858b70839f506c7ac40958216073c15f83b700f2001c5dc8bff0b8a0e0c00383b103e6292404a956917b50ede15f81cf00f2001c2ee838303521c6c00387e3076e50bcace94cf0b221cdc39a8831106614fc0ae815f02461bfc9fd941f20664c9c32f81c30c6e00bc04590fb0b5a3d044d0899d235d16b64f789f1235d073e0e785ac8b1f001c5b745458eae32f4a714449860e54d4a7141cf839e042c00383b103e601e40b3834d086210ce39f83ab2b760eca218c0070762042c0f98007076255720e7c433000e01e415f81a9039e1cfca6086d7058a13f41bf900f01ba2fea0e7c007076252ac6278c711e8232742c380071e8232742e8834303522a9c1db94df0a7e15244188833106a1bfc7c89033109e5e3485481cf264a0f9c0918bf7037a427407d80f708623252219c10b000e0ec40f983b108920b14bb082d78e8a53041aa82510482386c70b9579052a36f47da8e12857f001c5b7810b80f20b5c15f810b086617048e98a3c821715144408891107610cc3e38887206622142e091d302c6001c4b1896107520d342c7867b2866021c0598e59021613dc5e9467ba3a6258c3b583b10d4e035c0798bd709ca591a2a2c8810866222443785c123a615e438d8bc112c625841a191fd25662f6437f85872afa17448544433a2ea0e8c0da87452d7a10cc440888910de15e438d8545256628ec37f91fd0cf6291a2a2c343147510ceb7780d72102151444088910f8e20ec443903302c650cc04383bd1cb20cfc27284f708651516a8c85448ebf01ac7b78c3a8a8b058c840969d1102224441d8887206650cc04389492c72396215fc2d700f215143af9175000e29245ed82bf2ebd1d7e2a280070ebe0d0c52d82bf2ebe30ac84096ef188e035c3e0475fa16a001c5ed871b0a8a0ea400381b521025bbc06b87452d7a2f345248bfb23fa0afca188bff106e54f43e2906917e915162a280071492021ca8c911317b5151600385450bbb0d0c5e64545800e42d48968bda895f04ec16a91b685af01e40b184af0a8a17044408887112240cc41d85dd097a0ebc088875f0e4655fc3b7834d204a28e490a8c45147a0b5c39f941325d62a34afc95b90152290c10b86b90542217a3b7d5d514751d7e1d784bd110222443e3883b110e40cc2e081631cb20afca8e84e509ee0ef40d3833f03c6035c219c4330b1a2faa2eeca4b110222443e3883b110e40cc2e081631cb20afca8e952309ca13dc1de81a706fa) (q (ReplayFast.packedGroup 6 0x297c39c8007068a160c2e6812d1c463b342fe83f114da49942e38d9d08ea13f21f8cecd1be61af478b8ed101521b9c1f881bc8a4737cc38d85830b9a001c0438e231d9a17f429187390b1e49946ce81052632355a2c7cdf30e361af478b8ed1015206f43eb87db20ca4abcba74523ac5e13cc2738c5118a6148c62a454382de001c1a28a73000e160c2e68e231d9a17f416b84f309ce31e463f8c850a471af423396da89fb06b409687cf0fae1f6c2cf90bf0a864d9226ec17303da388a262c5cd000e1f2c3e69065206643f40de876d015202d462986bd18da584462a44bf98ae3b9220bcf75082d122e0b982c91be6047421acdf31d360524b1580431aae040c6ce43b7879a0bee1e58e36848b165c0a6812f1bfd02b605682fb076e09145b743bd8ba2059c3a682411ad64cf47a594a904fd09167ee816303ca0eec2cb85c5072a0d3cb70963d2c2e51cc60f8c0d18321c6c12243bb83ca058c2c385d128760e541a7976503c25b84b308f2a876f02b41d9c00717cd0e9e262856a85f702b455b4179a24e165a056c087015a05e417d438b8cfe15f427c871b097e14242068599109e03f421a42fb800e448c5b242d78a32177c21184f905a319fcbbe941c82f303b40879123000e05c438d8179067e47f45e14171800e2fa2076c1e702c61734a1d9123000e03b40f381632876001c25a811103ce25940b840ed87524e8c9a080f301da04444e7971c84971c6c363824b081a1652125c71b0bb619fc284840d24f5091609b87090cfe3932056c0ad0f1a0b245488235873207a41ec40ad800e2b245758a992d3a2b540d680ad224e2ba2056c0072d3a2b541d4816f015907f61228284815b001c5038739035a17340568ae315a22b9c2e188cb20664c9488b8ae4815b160c38d80070afa19fc0568f3d26b61bfc39488b3116a21bc83290330a121db49928ae70d825a6c57240ad81ae03cc05641ab83d238da0c0c57d21be19fc175872882b713cc57241578752058c838848a815b12fc573409587860f1c74d4091a4ba165a03cc0b517c1001e03c80910762001c0b981c903e20254a149760812301e41a380911102224441d951703010246048873f000e01e40ad80ad012a0d1c5bc894d129647eca6095150d821b5ca5a9517058220cc81981ab172606b48b78157021d06ae048873f29820eac003807902e60ec40ad81f1015a41e41478c4c830302540434091800e01e40b983b10122056e056815b1102224441d809500f20d1cab1415b8762001c03c81731c5616dc0d383a902de3b6c04a834707661c8caf2921f2afe04448fd86c1296a57e427e9429077a055c419973f021d055e80b8095010e01e41a38007077a20cc41a8837206622a4a9d93c525fa1bcc091973307f6323464b410b9b3a3a6c12f8e5c8183011c25440ad812a01e41a380ad1102224441d80c10216056c05680c102ae042e39f8881112220ec44390330b82025403c834702e6001c1d8810b075e06041de8723298257940b78e2b2afe1b3408885a7034e06cc5af81c10386093c0878123015210c4b998f5f234e1bdca298c06830301e40b980070762148a060c0ad00f20d1c06081812d9a06ac9fe8b86835702b4060818102af01e4836815683032204448883b00f20d1c0859517012a01e46029695181d03060568881112220ec04a8079068e0d54060815702b7545c5b9415780f202b444088911076221c40c90330b8202541a392ed025a0e9ca24894902ae056cbdc81bd03561c0c014808704be0bec0fe82d1102e24cc3cc40c180f205cc11a40ad812a01e41a38173000e0ec406081810e7e02b45c289a3133e303461594c12bca38ac36086cd188e169ca8b8833106e40cc454916f021e10c43b38f5f0d563b7461f40ad83021cfc1d8809500f205cc003812d29821b5c3668111049607c45bc894b1bba0b040a680ad08623d7a125d4c10dae044436686c107561c8c03c812d012a0d1c0b98007076205bc715957f0b4e069c893810f08621d9c7af86ab04960b04056c079025a16041a38007077a0eec7a48833106a152c0ab815b206621bc0de8029016602b486f807313ba277c7dc424b9836306433f88a71db90606060818100f2001c1db418184960ec403c8173000e38ac2d385b705820602125c09500f2001c60f96951829060603c8581068e001c1d881812ab6102a060c07902e6001c1d88edb16dd025603c8581068e05cc16b84dd11020e2c44490bf2a320254b82953902b24b2c8658dd92032043c1be81230ba2092c3ea973321520f842aa957f296e5254534409589ba2204448883b110e40cc2e082d723f601e41a380c10e7e530436b86d3022202548b792eb077a043c05482bd091254aa04ac0c10e7e530436b81110da61b0416b84dd071656c4a8c85c123f6025403c834712722e345c7952b24a6043c2a492e081830b5ca8c84dd0b8202540604535a02e16148c884ba89bb163c16b951900f20d1c003956685af01e42c0834709ba1cfc39194c10dae0b5c2e085a10a6a54e4965810f0bba309c6898a508bbb1cfca6086d702221b4c1d58f590e9a557c799843122cd14d616b85a1012a2d8216bc4dd000e01e40b983b1012a07c41a385dd170a14d452d8c2b058a0b5a2eec00700f21604096858f03520564b07954f2ba63d2405487cb0f9a0af47c890330396) (ReplayFast.packedGroup 6 0xe3416487cb0f9a3e44832903323b243f412080d7133505ae10f812d040e1e34b8c8dff290a04b42fd86ff02d634d2103c583025a06c6164838f04821e343a28f59258237fcb848f8d232e06c20c0cbcf015a00740288181025a05640d483452a9e4dfc05487cd2066206416481c10b8e326435e8287040e0c0437f8fbb24bd087e8a5859683031e341648d1f1d560cfc0c08a4a8363523c13e418183521604aa780f902063d12028c0ad003a05c40288007186e04b4003834528aa17ec0c081b118b106060ac81a911865d042c88bae80a31504028914b021d0146028812d02b2001c1a294550e364d942628a5e80a305cc2c185c9025a0e74997935d0dfe17ea00ec08700a2007405681810b2e3d045e6418180a20074056818104920d3c5e68c030e362f6c1c28d1b110654dc10f87d705d206f4ad18a4901f22d62124cb0515be0e14168945d043d06060288181071a0d3caaf8587059209041248d1f07c25e3417ec75717510b4698284be84930e341a782c90779087e7118ed507923b2a0c0c01d156d01461d9801d815a021c028801c82d73eec98440518f1a448c028816b03020244a2b8ac683031e34891818128ae28120c0c78d2246173410f945715b202d49468dad03022b6a10fc78d1ee2448c282850126761ccca2b8ad707162b6a0c0d4c92f8d05ae8918ab880a31e342e6838d1a1642f435d80510e2e1be499740518f1a5c243a285cd0bbe160c0dc82c90482547ca3b401d810e05c40038543003a0144529816b1e82291a0b5c16b0352001c52f8a6d28961ce41c285c7119620a41ae944b119a21bc46590330352468487982d1213d05ae28c81670b16177c0d480070d7a34e44738a5f0e36512c39c838511962334414886f06ba06041f88a6a80a317340d4800700a20ee46108c350e36346c2e2923d0fae070c6199325015250d4618405182ce162c2e681a9000e0144610871b1a3648f43eb8c33264a30c488b950905ae30ba028c21f0e36014412482fc80a3059c028816b1efe06a400390170a064fa44a1871f074a4c943eb8d1b135a45a423a43a59396314c318888308da52f217ec1a9000e31cc6258c508493001c2be867f29aa2f4210fc6bd1a7214640b3858b0b9a177c003821f04925424280846718da5b6c25480a907f60b5c62889c7070a468468d9537115622cc3eb9167037a1bfc168c2e92419092638d800718aa31ac68d953711661f5c0c0911718e9087e38d81a9000e1fa4363923d25523c34b56853f10d222cc3eb88cf222e482c62890fd0cfe437c17b872882d706a40038c55189631ea028c007251a48f4629401d8a82021c0d4801d00a205ac10f81670b9a50ec2c586010e9a001c3a285df11ce23a453681b9049229ac285867f1efe3cccb1387671b4a3bd48e0847f1dcd09263a6851902ce405c168421f82d61d343a281670b1617342ef800711ce23a453681b905fa3dfc79987670e1e18c4124828526d6087a17ec8e911ce1d3428c81670b1617342ef8a6f09b2072c53590172b020b468c88f330c62092410f8284839714642ef842305a105ae28c8745000e1af469c95c529f6239c37f871b066e29ac2be867f0e5221bc284952914dd00760d4801d00a3449c087401d810e1d140b3858b0b9a177c003901d003a50ec02881b91ae602d40b5950d1efe31ccb13935683731464b12416b800e2f849468be280a31464043874506aa177c35e8d392b8a45fc718870f293e38bc36d86e91c66386c14c828f052a47d470b8e1300a245b200ec1670b16173416b81cb203a059c2c585cd05fa0e947bf81b92b02140ca648943082e081400e81ff040649940b59392882f405c3a6853c83731d343a285cd000e27244e38c731e6602d42798d0b0ece17f4387905d1b4606e493243a58e9a14640b3858b0b9a177c0038111139e31ec63a80b509e6405cac091911e66417468596c52b590bf63a6851902ce162c2e685df000e12d494681d109ce04444e58c7306fa405c8c883a5082e3ccc2fe82fd22cd072e35e97092b8a17f40e542fd81ba1b1c6e88ef105360a9c5d441cb85fa1bfca7d8d390a321d140b3858b0b9a06a400382d7138e122c38d80dd0fd2139c3638dd1039650b49bd8ef10a7e22cc14d87290dd250922a1c00715590bf669c874505fa0cda245d52918e911d6a418435a98618c21f8d01708ea0cdeaf8813d203502b605683f10a862f3405683f10a862dbc05683f10a86021c0968173066e024421a81732d420cde1ca816f0bca04b40b9969d066e10d46ff91ef242e56a41648eab07b24c646b08a492e32521428c810300de25cc5ed8dad17de4e9c1398043295a405c2c28475a32245a221ac395079e0f349a0858f14910cde23a8345149251cc1e883952dc205bc0b9848b086a46ac199833700464c5ca41829f175209fc7dd978c8b1f05cc6ee8e1b0292010c01e96311ae5150e3c68543048a160cb7a8b60848b05cc12245438f1a05cc0438091025a37fc90b91ef0f1a3dc42698f150b065bd40968dff0b9a0b2475593191ac2150c9328dad020628a22a1cf4d0d0e1e7ca0e43f187e215060038bc287e302b41d9817306a60fc2291ca3f09fb01bc5ef44dd89b215021f8c3f1068a13721f8c1732d420fc423ac3451da90fc60438173025a150cb4e83451be647bc90b83450bb604b400380870a46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ae12896fb1cd63dc466e81ab1b5a4ec406841ab816602ec1328c8b14ad03b6128800714e207d40598ddd01da35ca0bccde71bf609946b740eda3de47fa05cd1c3043201240d2409184a20bfa028c091179a06f405c82d101da165c2e8805081db06a4b804051803a03b4128817101da00740288091017206f4168817907260d3c771838517b505e6524838d069e09440bc80d1030336b40c08d7282f306a40bc85d30e8a09442c3817129f606ac17a82d71ae50bd6065809b01320dda16bcdad1b0a0f4417a93cb0eae5ed2168c091003a09260598a48840f3b5472e83d104be3a6a0dec0b901da02445b78167069e07947ee83952dc20eecb1e97c4835734641af8d9c82e3161c8d397592e6105ae3928d0482570e4482d40ed81222ada05cc3b30123014400e8251017203b4891878d012204ac56680bb26dd04ae048878d224617340d482511e9a280c56580b31b5a05ac2cb85c5038613e43eb8ef31f22218c2808f0d159d0246095878d224602443c68f4d2246173412885832df64ae4735816b1b5a02cc12f8a090f4628320b5c5832c1905561af93ca81db1e3489180ed03562a52076c0ed02571e34891825113f64dba076c78d224602443c68f4d2246160c7b896f52572134c4fe82c31536166454f40b980a20074076812b02aa02e408781a9000e06f40b58a5318620b0c357928d264a13cc61987dd0f8a217445493a1090a378c0359171185d05ae0de81a9026e3d920aac1bd04a203446b981bd04a203442c185cd000e36b42fe8da302aa29b435784eb09b2369c5358a6f2aa6491435f869b24ed05560de825101a2368c00384f317c104ae09581a9021e17142e6800702aa162c1dc898b14a6263c4c8898d01660b0c38d857303861f5c3ed87dd1f22218c43788a91e1a30cc0b38501172230bc33f84f921be1ca437a86f306921c1438086ad0d8a22520aac1a9000e449c564412b84a25bec2c181c9000e05aca7d812b14a602cc16181551f2e382c6b98e1b093e3de4b974155800e160c2e685df02e20d7c3a28c212972346c0aa87d705ae445c61741719b5a17f48c38da309f230ba095c1c90b0605ac0038171025645fca848f9709a60922095c1c90b0605ac12896fb0bbe081c0e480070b0605ac12896fb0b9a059c168812b1e9a134c0e58a6a85a3059c2c185190bbe17f48c382d114d61d5c35c867f1ffe527c0c88ef91cca0bd476741718b06177c12880b30602438c7cb8d73093205c41af430181660944b7d85830bbe0c04103d65506be081c3a0874527620b8c84143019b5a361416887571ffe36ac0c882f51b390b4612882cb279505ae00381ed140e0b0c0b5421f9cce0b9c762415b823a4e12076c051003a001c0ad858b01da17341688601021e134c10f830116fa2e6409b85730e1202ec9c186af239d0c0600e805102b6087c07682d1021e171400383372a1a407c1808c31186630841aec1ad09b90cde12880d1037a001c2158da1060230c41f48c2e837b001c0de421f8b9a162c07682d10c02134c087800722fe542410f858b2a12001c2e6860109a645fc1808c33049630ba180c71b07fa47f2168c00703ce2df451795ed173906f605980bb14d903b62c581bd04a2071c2e4800705a203440768a2f173202cc3578da70eae554c922956b1b52543467b42ffa7964c7caa98fa685a3162c0de8f9709a6001c8bf950901da087a124ca6f049629aa10fcb9b04962e5a0dec58b04a2001c0f38a2f016606f49b78007145e3d3495c8b9717360b0c3d141bd8b16079c0038a2f16fa177c2fe82071b4606f42798b98840f362cb2a835f0e821d143a882e3272506f66d1918709f22e5a0adc00715322b240ad8ae90262429c43c87e1000e06f40598a0682b7056c003858321c609446c585cd1592281c0e280b3058636146c9816b15ca1abc6d387572aa633f49ae8dab05de4eca0b5d17f2a1205ac571415b84a2160c2e680071206241450380b302b6149c6d641b18d321afa0adc007140e02cc12885fd038a368c0d8815a838b160c2e685df2caa0d7c3a8943c8363368c8c384f915c505ae3d18ae680a30074028816b180506061e8898282d705ac8918ad302d61e34048878d0b9a09442c18a11016636b4b0680d082d7001c575858b000e30e42ef81a904a229cc0599127190e05ac0e38f971ae60d7cb9c81718ea234d20b5c167000e162c0d48a73224e321c2e4851913b2275c2ef82d718f2405c8c8916906be0cdc6d68c7f09e656b2028c051189e2b4c00391231871014600e8051000e32245d68b051fba31c40d681e502c627e44fb81710b2e171409b8709214e0e541a7961702d621e40f09341292e5d348d58c95103e1f8414f82cd05c63e8417f81c50c2e096433f86811d2d05c600e8051160a001c6448bad13f227dc2c3816b83ca058c86840ada24239aa028c05102e202b42cb9123026e171457090a7035a21e43f081c501662842056c171224605c42c196f5154901460b891232e8a2a9200ec08702d602b400e805103022f340d8878d1a3e0b441c28bc0836306c43c682448363081c2c181b0840f177c091812f0b2e17242c18cdd059209043c687452e1206e4b26416b815a0074028818102d6081c164812d02b206a4aa794550bf64dfc05486ff0f9a40cc0e085c718ce1af4ac5925e840f04b40ac871b26fe) (ReplayFast.packedGroup 6 0x9f401f8fd30dc61d140518f028a7f076475582071de608e40d98d2b1a5e14fc6d6803b019a38dc2f997368a7f07647558239036602a407c8dd500b2090413e803f0105149e3718efa847307647558d61047203446d681030603285cbd393b704c64f1c78042399ac2149c6d68239084609440ec8eab03660d5418082411d2614f413d8e6b005614fc6ea93751dd6083466487ef000a3ea47f0453fa426334497d453d8b9a342a26cc5891de617fc26c85a326b2288c20a930c860308e40ec8eab0366081c07e8ef31baa140c04b80cd00125a7407a423984a206cc1aa8301096a08e45108a1f04823a4c29e8dd5012e4dd40668eeb00860fa46dc8a468a7b014c97d808f2ccd08e60ec8eab0a7a09440d9835501fa375404b93752a5a03347758f03008a39ac10687ef1f52090411c8e928a7b3dc4779926f040e3bac5108a1f07d2291a293cd6103b23aac0d9810300521386128835504823a4c04682371f6202f2262d07f1ba9122e23e847f1de6111477541d983b22c9a200cdd5047b0a4c73d41d98366076406885cd0e8a1d8c6d680870eca193c67e8e9304b239acb57912119963b546ff8d6102ee45ec4fd41d9836608f413681d9073a4d620ecc4011ac207642c4823d04f236b413b8e6b04da3a4c046825103660d542ff8445046e3bac40386450fe64f8a200c23d04ee39ac13c8dad04da3a4c0d9840126b20a64148848a880307642c4823d04f236b413b8e6b04da3a4c046825103660d542ff8237100e1fccb938efb088613820ecc23d04f236b413b8e6b006209b4749808d04a206cc1aa85cd0802358450a81d901ee3bcc6ea952d097f0a4c245cf032a2239ea23aca15150e01bc58f4401810a180c0cb818f1daa37fc86b82f3080208dc7758cf3100d08f60d9846d08ea108c25f8d61047a09d47358e931e0209441aa848a847b3a4c780825106aa36b4142808d047a201c4218e1f1dd6196483b8fba897f108c7498f0104a206cc1aa84bf26e609d401d8dd51cd603340479671047a201c3f984c50c0e13ae22284e1841a3baa262c197031e3b546ff82f3107912fe7498f0104a236b4142808d047a201c4218e1f1dd619649f08f7088eb11b47498f0104a206cc1aa84751b5a09d45e58e6b1ac2122e015887d100e12163f9821088eb3a4c780825101520234142823d1f5e202477587b508fe5dea236c241036510ae78182a71ba9105e04580f7017907661fe81051441072e01d878a8367072c59381d91d56456c1d48ee51c6e06cc162842a8367456c1d4816f03d234ac6978b43143a13cc77985f90be606cc0e980f3060211b48c88f771e0506ce6ea81e301fa03e40d98d61266636b20ecce3703d2105c0ec80f305363b947818f6108da2ca41c086c7167111b6ad98b4a882f38dc0f483a92c5a3b9420b8b1c8857289c1c08a1a882f2ca41c08b1a87fb13cc2758a1e87e357445484207820e04040848206877701bc5f742ff942a2a1c59184e1163d072e0e582ff218e2c1c1c98ee516520e1458d43b984b236b21d9c051010d072e1dc83b3164e0eec16b81cb1dc90b5e59f8b35070a2d2a0e5cb1b0b161734bc490e307760df40b381cb05ae021c06882c11b5a551451380b716a10b5e12882d71d560ef61628a148397134c50e8b43166a2d2c0e8871b2342346c5a285491166212c43885031682072c86f94e1168d0eee5858b0d16122c545098381058a3b9475582d704a20eea1d9d15b07650eee06883ba87670ee459e8b1307662d221ddc0b71b590ee61dc90c722462cf4a2b8b5c8773448c58943b386fe42221d2c5111de50c067c4850b1de50bfe0f68e3685af0a2c14c829705223a4c7818dd51cf632e44024245960e346c58d42079baa1e0c6d641bd9f62329a0d5cd6d1aea14946be40ed9a6a125c7cb40ad932651fa028c2511a163c04bcb9696803b081c076805102e6007412881ab029a47bc8ff8dad016602ec0568a5b14ba295ca438f711e9a39ac2808a5504be1e8c52c41ab84a237fc09782d7048a06ac52d80b31b5a034480d81bc85af001c61b81ab1869081e0768051040e0072056c2511e021d8413280ac840f05cc0968dff029a47bc12891ff1b5a02cc5248dad0ba234ac6978251038e3dc42c196fb1cd64edc13282591e023a4caa98cfd28fe12343a28fb72de607b41b683cb040e0b9c76440ed81da2f343c68540838b1abc6d341b184a23d2c3b386a5258905e67f28e30825711a47cd968516b503b6028812d02e600740bc80ed025605342cb82d7036104ae00e805102e604b40bc80ed04a217440e291ef23fe0bfc18087530eae521c98f947f025607bc19bce1b1ae6097c705412b871e17440b9812b036a0f3c1ba935d0aaa155c5da91f0860309446c393cb2c061d1435242ff803a01440bc8173025a03b41e683d12db107162e88173025a03b412882d71bda07146fd87572e665a0c8d38d6f04be379a0e2c25104c2098c12b8de7038a35ba16bc12d07a237720bcc12d02e605e40a6810f05ae06c66f682ff036237ea17fc25104c2098c12b8de72c3a0716b488dea83631d5c3848dfc82f304b40b982512df607140bc81b105ae4f2a17ace3126a2382a0d8c5830a3217342ef87530eae554c69a943d023612840d842d78f1a0b4612882ca82f33ffc3ab8178837b296c0b98c3f00de358401d91eb0195)) (q (ReplayFast.packedGroup 6 0x36b405e8ef307da3aac0818029011207fc128827108fe166474987af1dd602347d483e10cb2329c78186652e323cca1f6cfaf1dd611ec2148b4c817b358475581b3060236b4014810308fa02f477d84230112194c24581030052022407c85e704a209c423f86f71d261ebc6ea808d1f524cd429e40bd8846134c6d680890d5603e433c8443278e3bac74997a7011a02f43d987af10863ea49ed8ca70c160fb495f888b11521bba23ecd611d560c046d68103005202240d986531f5e11f477d96510bba1ecc23f848ba48a11da23fc25104e202f40468e9288fb36b404493c71d265e9c04680bd0f5e3ea46538461a11a3c0a1d2d00b0d310c060d98089047309ec068420781f2081c27a80f8840f13bc5a641b39ac23aac73580f90bce06cc6d693b70206288410384230b2a3bac11c84ef1de508e621184430601081e07c8a210bce287c27483a483673aac6b0808901f203441288239084606cc779820709de28820d9ce6b1d56179c0d983019df61184b9342399d56358407c84d71de6081c11c8a1e81133c040448dad06023bcc23e80f909f62882180c0891b5a3c04180848b1cd64f8423f448b81f2179c18097511df602246d68f0104ca135c211848b088a19ec7754301811236b46b08f010be6108c1808dd501ee2884014963b0f4e1ec4357841686033c041808efb01f2179c34945f381f2135e2f38510860335840448dad1e0203e4180844308ff3bac23f8b2088031b74781408981123c0407c85e701a209d4735810d0be63bcc50a84f11641043606882751cd609ac74982510bce35842008ef3124e1fbc7d4810d01a2094413a8e6b124e1fbc7d48fbd04d63a4c99a8f031e1208f2044c0890ede03e2044ceab1e0235843b99295008a3a4c07c85e7019a022404b8dd501fa014c8398a2110121ef407184b509ae143477947739ac23c047558e6b04c2249c3fa87ab108e00ac07c85e701a209fc04d80cd008e3bac8668ef30dbe3c0c99a85111baa108c90942378dca08da34ace6b1d5600ec35580a90bce134c3bb9463019e3a4ca5d80890ee63c0c92285112776108c34a47778bce134c35580a904a209cc74987731e064cd42888dd50846111404786959dd64c2c87389f50fde16f495f8fa9110e08ec42d8695090d1dceba885268d331b94781446180561fd43d592130d3106ce7358eab0c8e118412881b288c346a477586450bce144421184d300561aac05493e521ce27d43f787f50b7a4afc7de8fa90f56221c909885b1baa121c99a84611e06329c154864b1d2517ce01d946d1d26096cba88efb0a22111477586010be51dbe7808eab0bce1dbc3b8c6eb1de51dbe7558f010a22112cb7e47378076330239ac6e71de5192e14f8e7a88f31bb477d410d821a3752200ce6b08f23bac6b0802b124e1fd43d584fb0802192c3738efa8803358491b842300e6014c02a840088f339ac6b0842908f227d2395c2951e051c0e05e84f101851bde01484172486484a379ce6b1b5a3584014865108461bd437981051de612fc221863b1df51bd6735825919fa3a4a379cdad07fa00a405e87b30f521bcc6ea82932a3639ea379d63b1b591a4e99a85f286b33a4c1ac869888ef1b8c78143598c7202342ff84770b7e00cc6948d2d1fc61ecc3d7879710863ea48cf83ed0476329c97d8e7b257e1a4c78188850556167c1ac8ee48da73aac6d68ef30c6e4f1cbd3463788f6041c0198637018a182c31c87af1df63ea476386cda7b63a4a356c65304ee332a33dc63d01f2179c2ff86db011619ea353d0b90fea1ed47f186998dc619ee6ea93351e0518de019810708f64ab4062460d81f611b2303c6911ff60832300d335052a375473d887f0fde08322ffc03328860faa2fccefb0be71b6c78145dd8f521b8c03992131e06168602a92a11ba916662118d610206166478080331de611ec06287b30f5e210c7d483eb0c164f6c9e38e928b3300cc131847f1c3e3e8c06245959b5a3aac08180331cd64edc1068cc90fea0014651458f84ee0f9ca0a8452897f0ff407c85e7097e3becb9387ef0fea3ea43da84171baa4cd41468f03194e3a4a25fc3fd01f2179c3238cfd1d2612fc05e85898f661fcc9f244bf81ee14346ea84c3097d15f6082847b27cd150e1498dd48a83109c1f5453f9d26023465341d9811a00cc08381d908da1ebc77d8fa909c214f66538f0289d736b40198eab01f2179c73593b7041a1fd43da83a503b3041c0ec80c489c319947c344d99b5a00a475581031cd64edc3229381018911b6213846c898b0a6c6ea446d88f618e49f343fd811a022c26243018bce1444779810508fa13d453a42478ca248da11cc42d08523becb9e8eea846f4aec78141d988fa11ec780972b1dd506ce35f869d297503e659381d91d5603e40688dad060203e40ec8eab0586021a07cc0f91442094411c81b306aa14f4123846d1d2608dc6d6937304f6375473592fb100e1fcc27584d8846f08e407c81b3048e16240ec82372f11091e51081d903660ff47798237179636b211bc2410152138413e803327c23baa07cc1d91d56081c7798251047206cc1aa853f088a112c77580f91b5a00ec0668089048e38dc7498237100e1fcca11827b0913083473540f98472076475582071de614fc2258efb0a0604440d98d2b1a5e02a407c84891c6e37542f980590482) (q (ReplayFast.packedGroup 6 0x108c84543ed837a001477980f91d56022423983ed1b5a00c408380c50f661fcc3cb82a71baa0a844808e7a87db080c33286470d2e34ac6978495094e40241b582a7269a3d6c84641bd800a3bcc34c8eaa800b03e405e8005007e194c0de835984a208720dec0f9000a02f4044849f1b5a125c775803308e606f478183011df618e41ac8e93011a030c2ff87b30f5e108c3cb8fa90476183c1f68fab1cf50fb601f944686b302f400280f90ca600fc138821c837b03e400280bd0112127c6d684971dd600cc7558473037a3a4c7638526837b02340de80c2800b03e4044849f092e3bac9db80050f661fcc2444005800a3c0c07c8089093e4edc6d684971dd600cc75584731fc6030c6ea808d06b1001607c8089093e4edc6d684971dd600cc755847309121fbc3fa8fbd0f6a3f8c0618dd5000a0234749829f280239ea07cceab1e0203e4b7e4359854e3a4a14ec4470d0d03e605e80f91e023aac14e87710603112c270429d9d563c0411bc6df1e0503e67808eab0ee23c0407c82871cd63aac130808681f33c0475580bd0112126477596fd1cd600e47808eab04c2017473d82110fde3ef47d486df1e0603e47498cb1000a502a07cc2a70d1a375202ec05d0e6d02f6755808908e6358407c8237017a0c04779810919c636b4b85829d1df610b416d8dd5053e1fe473d42db8052022cb1d9243017d0a766b080891d5603e411b80bd04a20c047798ce31b5a00a4b85810908e60a7473d80550dca3c0c1538dd5011602fc48587b2853b1a7432981ff0cd60fb486996651f3e1324a3f829d0c620b6c5ad911b09550c0632981ff011211cc24b849f1dd636b4b85802d02061a741808f03054e3754029808b017e1ecc3d788430f6e587c77d866501c612d4152934c8603022424f8dad0206125c775802d0dc63bec8028e7b00aa0aa440087ab2e6a01ca05ec23701f23584755808908e602f4779810919c636b401480c50f661ebc3cb87a91f520c041ac8efb085a458c37b85a086b3022407c82371d56358405e8ce31b5a00a42398ef3021203143d987970f5e3ea418083591d264f6c30783ed194239ea1f6c6650d2e194c0ff82ad211a3d6c155934c86b308dc07c8271010d0c066d68d611e060aa473d853f1e063aac6b08ef3021209c414f8dd5099a12dc52740bd811211cc24b849f1dd636b40168103018a1ecc3d7879710863ea4b0f8efb200a39ec02a82a91e0602f474993db0c1e08aa05ec2a71baa014c05e423d8db63bea11bcf011d565bf407c8eab040f1b7c78181d98c9a1ff207ccd611d5602242398e6b005603e40ec8dad276e13640818eeb018a125c3d987af1de61fcc3cb8fa927ca182430586e51e061b3415382a11baa503473d41d99d5639ac0158473093e12947798eeb0212191421489f507d652ec42487ad242601cc6ea80550c9503e67558f011cd609846b0802b04221b7c78187ef1f523ef407c8dd500a641cc05e8e9281f339ac75582611ac200ac10887ef1f7a0ab49138e7a817b0a841118e7a8113022405e81d90d5a076404481b31b5a0ff473582371de6081c180823d1df603e412c8e93051a375407d860d1dd619449228f031ef612dc51140f9860208dc77980f909de2cba11ec2371de6081c2118e6b03b2022405e81b31b5a0ff432393c919fa3bac749825904790c0611b8ef3040e108c7358089017a07640d98dad00620ff407c82510e061ecc3f9823d1dd64f2477d863b27c508f6322847b0bfd08de7358089017a07640d98dad057a03e42f384d30a22143421f8237047a288450b82591d260a3467e864f202e291c95f888b1152505c3608b52847b07640448e6b017a03e42f38511088a3bac0d98dad047a096405b8e9319fa193c80b8f0517e638dc2928dff007a063cacd8b2d2c6508f611b80bd01f2179c0ec80890a221114775843f0a1a134c0d98dad07fa0af43558b2f047a1b043788c13115908f6781823d09a2593c2d185b301aa1afa11ec28d0c0e3a4a11bc0bd01f2179c0ec80890a22111477581b31b5a0ff4128826d1d2618043038f0283b33aac0ec8efb046e08e63768ef2846f076477d82370112194c755848b0be6108c05e823727c23bac04482391b5a076477d84d31d5603e42f3825104e20d620ecc2371d5602f40448ec7199e4f24749825104f63bac6d6823d1de61b4c21181d8847b02f407c85e72ea108de755823d1de611e411e8ef31d5608dc044423d9cd63aac05e808901f2179c34a8dad276e00c411e844b0d4e3bea11ec0f9017a022434a972b09d63baa05ec0891ac202f41808277036636b411e8ef307da163c7cf8eea847b02f404483010ca609dc92280f90bce143435f869b288a17cc2118cc729f23bec0d98dad1ac2118423687f9047911b604480bd036636b405b8b2088c302f4180808904ee021a1d2c6e11de50c0605e8d61011239ac1d28ef308fa36b41fe83011df6118421186f31dd619142be43019ac20e94779847d1b5a041405e808907fa39ac23683011dd6194437a44618c8e436c67e8e7b1d265444230447d817a06cc04443a59ac239ac01580bd011206cc6d685f308461bcc7758645097e096437a8e930c9e191c1468f051df63754b1d87a70fe22104b31870922910c060158ca92e4d06ce13c80d0817b3aac05e8ef308f202f47798eab01120e946b081b30602) (ReplayFast.packedGroup 6 0x3c0a0cdc055033512c673d80f91b5a3c047358265010e0a14b5387ef1f7a0a3425880571ba912c614794011e0512b614b8dd4880352240ec84011de512ae60e8596820b352c6b981051c5911e62d2876887671694910413182622b22108c5a724d503e607c826b0766034207ccf011d26084416480d109563c048178efb01f211e2255ce931e0239ac12d808687671d842e99471076639aa108ce7b000a02a415e82cb04a209d4735800717ce28fc2e084fb2dd6528443f80350fde084224ec50f28b61442236c46d1cb60ba46f3446d85ce0bcc6f843ef802203321f6c0ff1b990bfe17f8b0687d73b0c73182ed1bf10b6e85981e2811302246ad81011a8508fe7b3833883ef45042a992b8809b011402684b080c303d40308fc0833700a4039406180c203d2062cfa91e1102fe1308ef4817b382c1308e308113042407e8dd080a308347744005800a014406280bd03b23bec3568d61011211cc6718dad07fa00a414a8e7b00aa066c24b8ef3020a10b405f924300e5066e0448473000a014406280bd0d5a35840ec8efb052a04a473d40bd9cd603140288005011211cc05e8d61047e07dc74982db1b5a00c412c819b0f661fcc792820d0c763bac77d844721190b6e14a8e7b1cd6125413c829b1baa09ec77d8661095658d47ca427b8d2e191c33282cb2dba431c26586d8847f03140288005011211cc24b849f1dd636b41478e9304b2066c990820c817b39ac0288005018a022423980bd1cf608fc77981f71d2609ec6d6825903361ecc3cb922684f701540158473094a3bac322842907d621243d6807301fe131211fce6b018a02242398497093e3bac6d6864503ee3a4c12c858903350316044800500a23c040628efb01f236b414a8e7b0cc20a5473d829b1baa0a3c749868f04ba3f3207cc0f91cd60a3c749868f08e609ec6b082951cf6198413a8f9f1dd651c478282951cf60a3c749959f053237540478f950ff63ecc420823f1f860d549d395a11bfd09ee14a8e7b0e6a11cc24c8129a1f23baa07cc2951cf619841478e9304b61a3c7e684c4818b3c0402880050112199405e8e7b018a36b413d8f8702520014028828f1d260974046808908e600a407c427b8112001402880bd1cf603146d68f0108e639ac13281f72d863a4a0fbc005051e0142094cd610602111c25640c59e0240bc735828f1d26096c332829b1baa21fc3f78927041a3584b3b8eea817b014414a800480a3001404484731e06014405e86ad1ac2031477d81291cf6122c6d683fd005243e41548eeb0ff6125c3d88ef3020a02fa094c0c51df6001402880bd0d5a358413b808908e6338c7cf8dad1dd659441fe863927ce03dc2a140c5800a014405e86ad1ac2194c13b8f03011211cc8178dad043a3e7c1fe802900923bac6ff80c51d261a440948e7b00aa053e08b87fb0551045e0fd83db1f6621043c9823f1f86045c1aa8f05113e3b22094d00500a1031605e8051000a40bc6d686ad1ac20224239828d1baa09ec343842305b502f60288f03000a0224735846d018a3bec05e8dd5051a127205ece6b018a3bec05e8e7b0c7607dc0288f03000a022423980570fee1fec3d88841095636b41fe803107da02fc65680fb05ca3bcc71b84971dd60f6c1f787930a4204540948dff007a053a255c63b08e6127c2528ef31dd600e42a040bd9e06031477d8e6b08da014404480bd093b3a4c12c8dad0917127c1d243ed9df602242398d6101ee0b6c2169651092e3bca062c46d1cd603140288f03011211cc32390051cf60fb474982591b5a127c2528ef31dd612246b096dd237e567c6ea84b716451226322803900aa10a4b1b940087db022400280511cd6401473d86471e0611cc1468dd5091236b41fe803107da09ee07b80fb04f63582244c0890ba60014028828d1baa080c7818d2b1a5e127c24a90091de613242668fb722860dac3a284b71dca3fd41b68b57161e0e0c71b8b4507960cca23fc05301fe038a236ce6b010e03160288f03000a0224239825104f209b46d68e9307fa1a44b5f819a80a33c0c0028f01018a01442368e9304ba096c6d68e6b205e11e223ed6b51da911e62fc8f0088db09447808461199e08f2230cf011cd60994b368dac80a303147818f01000a01442308e9304ba36b4817823c88c33584780823d000a0a2473d808908e640bc6d68029051a375407b808b07db02fc65987b280a339ac78180c501123c041328dad0dba3bcc24e8050818b3c0c78080c50479066e0188fe6818b3c047818005011211cc062902f0c9a36b41f68d612c825e14749808d194e20243da80c3005e00cc6ff8eeb291a4f5422385cf033602121f6c005205e36b4044847300520fb421fc269010d0fb6b608e9281f35e7406140c59e063c0406280f91ac109eea448ef281f3522436e8ef2818b39ac31f8f03000a022407c8e93018a06f623982931baa20143ce880a81f318fc05e80c5ac8639ea05ec289000b3aac0028ef308f203140de80051de603e405e8eab199e094413d908d1b5a108c22386371dd503160028ef31d5611e473580f9037a1a5c0448d2b1a5e191c33280c5276e52ec1538495094e4024101836b0e8a4d343b18f5b1e750316755808901f206f40028ef308e60fb4749843f1b5a00c408380c50f661ebc3f98fa91e4a182c9cd443f8cca11cc2528eeb13ea)))) (q (q (ReplayFast.packedGroup 6 0x6b45af448b83ca1202244cfe51c9511ee2e79530856f13e4037886f109e42fc8f682b688af15942aa845688ef0d340b3814100fa0682098c521000e04bc0984443831e5a3a216c1af166910a6037857f068e13e4877962f0cfe151c41a4401a80e1ac411f43fd9d3a3b643748ed687db03cc57843bd94be001c50d43a5945e001c509432d94d6001c50f43118dda3aba163c1a917110aae2c5925084ef2d943458bd084b3291c3848a5282ff13e433f806f02fe437a11cd3412dad07e616196e8839b1414a87414fa9ce2ef436091ca822f001c1de410381ae038a07cc4e72379038e273964681ab5f2c5f8400580e603e4002828d1d2600b46b082931cf6035478181031de60c44071410381aa3c0c0398005052639ec07c828d1d2600b46b0807501c736b4165951104ee39aa06ac0730536001205dc4ef14d900166b08073000a375405d802d0b3102ee0a780f880e700b46b080f91d5602ec08180fd021236b40398dd4817700b42cc800480e73bcc71b849f03e603cc286402d81c600b414980e31ac203e46ea814f1ac200b40718dd5039a3c0c0398efb074a038c1648d61005a37540e68f0300e63bec07c80751b5a00a406a407380a603e432390db08460a24749808f01763bcc25b8073080211fa05dc08f084603e4323805300ea110c6d68eeb07da58ec3d287a71f520014348880504a2096405d8e6b022e08740248dfe839b038c14a802c829f03fc07b8ef300ea36b206acd611baa014c07c80d508e6125c77596510b29038e755802d01c63bec0fc814e836705642bd91d4829f3aac6b080e31df600b46ea84771d5603f40298005000e19c415082ab1d26023c0a78eab000a001c07c865319c6150c6d681cd096a06ca0fcc2ad08ed06ce4098fc8829f52ec7358f992e4d038e016900501f100b673d8d6101f200b40a78efb01c63c0c0d98dd5051a3a4c0fc8dad04f2122c06841f9800a0ff4a888d111cd6094405d8f9f025106ce02a87f70472200477987ab01fe10b403940e38536358402a8dd501c63bcc07f842d151601ca071c0f900ea36b41fe8d6101ee015407c81f90ff2200421196510f7a125c07184b50a0d053e0168d611cf6015407c864703660a34749829b1e061a441638ef3062236b41fe80292a2239ac13b821d1f3e01247758dff08f6053a188c0f919c609e493f80d11cd6011c23984891dd50b1e07c828d1d26191c002800700ea36b4a888e6b04ee434c10e82e5009237fc71b83cb1daa05dc15487ff069106ce07c8647005a39ec6b08dd503663c0c11c8ef3096e03fc02a80f9055220043d587bd00e6038c214808f07fa3bac749967b1b5908e607c80751b5a03dc1fe8055055220043d587bd2c76038c21184b50a1d06ce07c8647005a42340d98f5b059249120d9c6650d2e431c36c4075893e06ca016ce7b1ac23aac16380751e06198c15486e510023bcc3d585271d560154002800701f2191c11c832d020636b424f802c847303e412896b3039b03e4bd393b7039a0c4203ace7b058e358475580f90b423bec330807504720154002800701f20cb40818cab1b590cb67e2822a80e703e48b180731b5a00ac6718e6a858f35847558005000e03e46ea80fd0b463bec32385a11e060aa437288011f7a3bcc3d5880f065a0b1c3428251198e127c24d97a706224eda2d1ceab1ac203f4002800701f2467c37688011f7a3bcc3d5880f058e0944b5982511ac236b49db963b1f3e59422d0d2bb01f101d615394bb19c65c2a016c50d0a2203cc21184431dd600b403a817315f501de07b8076865b108c2219213005a3baa195c32b065914fe29f89288b33001c51f4595a7be587a2c7c2e5044d1626b2a81ba8afb3a246f585251d21150e34b81ff0ca64d322a0d1690dfa3cca29fc00713a505a60b4965c8a7b0f8c1f29034862309c434e93bf043a002cb42947f07aa0c4485e44eb99de343c12f8cb489b3174c58194c489af35bc6d085251b5513166b782e91b35035663484c50b4616cc06a44c58d7e1a6c6344265a77a3cdc068425d9cca369412c8e8c846f5ca46b94207829a12aa086d3590ec503e678082071d56043407c82a1046d081e086828901f106f61328dac821b00140038f0101f23a4c347810d037a3aacbd686eb0dd21b7c7798efb1e060c041568d61040e37520dec10d1d263c0407c872b0d1e1b6c36e8efb1de619ac149902f1f0e37546d684230886023c12e8eeb0476200c70f410d9d263c04735825b021a09fc043410d9d263c04735825b098a3a4c7808e6b04b6001400380f9010e0a145f3872b04b61b6c36e8efb1de601740de810c898b0b2404343ed805a00a46d0408981120fb46aa41998332352a25fc0090026032a258d64b0a6510ae04d826f25b50fb61f68ea288031edc3d241999ae603dc6de40f981f23c0475596fd01f2066473d420781fa4fba0cccf011d5606646b094890ee1066634384231e023aac0cc8087040e3aac7808e6b04fe00ac49387ef0fea3ef43d582a9242610aa0ccc25104c609846d68cdb1cd5016e0cc805b261d0ece12880ca84d3169cbb440f981f212c46d68e7b1e0200141d9825104d23a4c34784c51ac2100477d86611f9a375436d84be898b0b2426243b3810e3e7c05980bb14860ecc5d944c5800a001c1658a3f04a209a405580f71d26375468884bf8536) (q (ReplayFast.packedGroup 6 0x7d42e0816f075a487c82f915503c2069c0bf857b025a415c83688871112297c819886f217e483c971951d0dfe314c0fdd5b1010d05fe0d385e7000e17045038ad5110204dc21288872ea62ba4043903315ca427c0e186bd024602a410884c326a905d60bf85e7009e415c44490bf10de05d400381f5026204b43c78de5029a41b40b7905f0866297c27d8345241e1c6c722962f1c4e1bfcb6485d118a20fe419493e882ff04c42f38007009e07d42e08a07252e13ec443903320be2b543c78137213e3914b2d839115d104c60ba804f000e179c0fa905f184205bc0bf83ad03c2462439f921f1592415c444898d1322294c09882b7185e10c41fc4131800e294c27d8ac90bce07d40a68c3508ca04c499a8de082ff013c00381751872013c00381751592415c44285e703ea294cb2d93a3020630ca027d0c702fe07ec027812d20ae221c81982672f9244b2133c1fb20ae22140bf8bbd01ae4f5c5258267148905fe0fd804f20da28f482b8889217e04b4437888720da17042f38bdd09f633ac1a2871b241e4bf40bf85972f721bfc33c8bd300d642742c2924724062f5215ad4bb2f2e4eda027c1fb072a12e402781b5177a035c7ac905711221f1c04384fb10cd013e25c81fb02ea2f040d68bcf1eaa17040ba81fb20ae222444390331782377c04382c90e7222148328395024604bc2cb85d106c247cc15b80f30d822f1479e804f056912e60ba8a3a8723048c9aa43619782170c5e441fb83f606d41b0888f17790d860fd8391036a17040b7836114222204443889120661f1c7ac93d7158a2bfc27282e886c307ec5de8391036a0d847ac8881110a22443e384fb0b290d860fd8bbd1102168444241fba18e07ec29a8ae109d205bc1ca8a050b820d840d3859b0b3a078c25c80f315b50d86440888720661704ba981c115b2048c2c8901b15ad0ba6a8e921d10cd07ee29a85d109d206b42e085e713fe5d4c0fd8af91102221c44490331bbe427c0e18ac5024602a435e901b2bc62bcc1f384f71e3a0bdc93841fb93fe14d427485930e7213a40d697530ba217042eb977f252e22144438889104e4194819886f213e070c09180ab21521bfc2bc871b0b8647cc95987290d8a1b0c174867d06c2145c0fd823b100e202444988550a2a167a2c9c1ad2ea617042b685ed110e40cc84f856d0bda221483285850aa61ce42e191f30d82164457792d515d9164638d96a505ee463a29ac4e90a0f3dac2cb4137826e4592274c175155111962399057110e40cc2834433800e30e48368c5a882302a4457968282eb05bc23281750bce10441d687232afe38acaf285a70865117e00389cd226e23a2208d1fb02de11940ba85c10bce001c3c783a91c5611ec99c8d310dfe0afc572890515d6183438d84ef1d0507767d781dc881f17048e483e909d242b42078411024e120c380870508bd11ee2d390c488cb05d404385e702de38ac2d381a70b6e11948fd85c10bce4b3c82b888720660704a9d812302fa1c4c8788bb72e661e3ca3483e12bf11196003817515590e667cf890884271c540a3831e82f70edcb514175a18e084c0bd859102ea5a741cc85e502de0d2cb70859282eb1644b4e817b09f6084c82b888508f60e648fd816f069605d44b1860d22ce078c06b80f32c8e2f5a0bac71b20ae2224b70816f23f6221483285e50e7206b42e191f30d8605d408785d1056e1194306853522ce495c5f5446593da25aa0bad057110e3da481988850b82175c289812f1a4e15d405896f902ea167c89b87050156119441f459182f6084c27d905711221f1c443903308f60e642e0816f22ea0d2c0b596e1010e02cc43387ed01ae258c0f185a7034e16dc0df96f91f0a048c8d98bd882f7292c109817b08f6415c2c888848887161c2214589813216221f7c01f07dd04ae235812a882f15c4894416d8a7a05b2014c029082d000e31f800287ff1c3c1ff42ab83ce0aaa315cbb92d75091e25282468c1f13fc5c8460dadc235aa305c1452af918261a692288c0f501c90a460185ca30f22ffc01b1fed0ad64dd82b482c3147c0b045f98c565c1a2f9c2e52b451646b4e9065073247ec1a5816f2dc205ac51e88dd0b863ccc522916724ad11ee37f87130b2105ee8ba847a82eb415c44490bf109e21bc4438f69110a15ec2eb84f50cfe437c0ba817a88f7415c4439033073217040438a3d11b623740d68a8d0a0e0704521834b02de05ac23d40e781e6044407345dd8e9e4aaa2d1d31f28fe4f2a2d0c0d701e6099c5064213a2ea0d2c1098d1f0b4227fa109c9ff0b462ae41649297110a41940b7834b073205acb7091fb22ea177498b81e3155623e439c8f3323e6459c360854504260ad22eed297110a035c07980e31565168e8ba85a1810e5dfc555459581ae03cc43380e3157d164e2c981ad17b9164e82b888912f2164c2cb85d10a6a0adc5f845358a3247ec29a4593a0ae221c7b49033025e349c2ba96f9226e1bfc1f380a924be2fda23dc1230e2611ec8b48f848b23349c2cb457f8b8202cc27d97908a8f119c27f8f5b20aa463223bc58d08ed0ffe1ff97328a8719fc2b785c1253a4f3c2a5842f0a4a17a2212d77f140d05ee289812f0aea21ec212817a8a430e0c29045279256001c4ea44a389463ff2290c831118a3e4483285930b2234521bdc20504060dec4d6450782fa) (ReplayFast.packedGroup 6 0x17a2055c0ab055a0afc1a88d1e81570ab42e085970ade03bc2f6804f0f12118c4508b630b82221c7b4856f0a5219041f383db0dfe40cc44290650a26013c2eb81ad037e4b8c05480ab24be2e9c4a087010e72170c2cf879b23e5118e027846316c512062c6813688c71e2415682bf08c6013c5b84463800e1704027859701de048c0d684630ade17b444290650a26175c39c85c30e36167c8f9845b0d8215bc2e085ed111221bc02785e716d22dac05a944501ae35ec37186df0e52149468044638f122dc4164856f0bda22141a885130bae1ce4833859f06fa0f7c2b785ed110a41948f986c30d8a1c6c27d88871ed20ba444887c7111221bc0b982e5126a1194371892f08c5099e33f826688cb47ec0b3860d01d225c405480c72f22044c06b806b24aa39449f591ac855b165c07782ad0ade17042f6888720661192231c72f0e520d24382870111290afe15f85e7009e2bea15fc0ef0b2e15bc2e085ed110e40cc7b48463025e0afc1fc857507ce120402785c116c606b40df92e30152497c5b4448181de165c2b785c10bda221c819846307f2013c2e08b6308cb377c04344638696179c02781ef28e603bc3c485c108c6119407785970ade17042f688872066377c5554465a09a2b12231c04f152e5dfc5494443802a4de2219c4e5086501f67b792ff00fa47d2219cf9127a24a2c95484630712057c0ae978e884b04bc3f287e7206642fc8b043f9911242fc4439033110a3e440d4812f02b24764b6596f881df165c07783f91a3a03bc51d44178ba65612207c123033e16341d143f9809e3dac51543a38d0e4ee4717437b9ed6013c5b040ef8b2e0dec07743918b2e0dee2b785c11e5a221c7b4837b06a20ba4169838d20c6412440892e920f2059caf99135053e0a8433989bb128a09349e394e31e950dee02785e7258d0ba610281ff226903be86380ee812b025476a40ef81de28f2156c04f16c5090e23b80e90152031c941802502464bfa0a9c167193e0b548b3903729a104de2e9860e81df03bc8378a4a81df013c51440e9a3f61af435b8971050e0a0c10a82430c623d9c0b540e3904a0d22027c04f026e161c074812d01c60964077800706f62604b4e80871102221c81997c9024644020a7c4fb137104de09680e30bce09645c180d701d213ec087856f0b8217ac44887c710ce44b2074c0e3009e058c12c874b025a06d4077800706f617944748881110a218c0a985190b0e0ab407490172de604dc53794db230504de3a581b50bca5bcc22d814e81c7038c027816301de04b42f285c10bce001c62d878f036a1d141c884fb252e221c44890330f8e0fe464385872de6116c09b8c7f2e12021c1d182e887f304b400380e3072203bc62d9297110e3da4853917518710e4609680e3000e29ca09bc5d10b824a2427880b5110e216c24183e709aa14ca071c04f026e038c2e8958104b226043a2839102c604b42f380072102522c09e901b26aa02ec1fc439181c6013c09b8259025a001c2e8958113024074473903081c7013c12c908101c505f6a9f8d9881c7054c12c812d0b82001c0718c8102fa1174944969d110e021c42d8cae81c7054c7968885072209643b5812d009e179c003850d0f1e5a74b77808701a2035c059853101c631ea1c8c259009e4204239817d02a63cb412c88910f8e04dc02783910ba65e6c79688871ed204b402784e5000e273c03d90a7186504de12c804f210204da1fcc04f0b0e09643a2876b025a17942f3969d010e0d7c059878f1b6504de156812d000e04dc2e085ef11221f1c12c804f07235a7463096ee855b0964027908104b21d140da812d009e17942e0800702a65bcc22d8a6b14de4f4c442886327b25bba12cc12d01de001c5e8415382a604b40038a4714a609648254153a2ea04b407783bc80f711dc257816307521824073971d0aca01ec9f54137abbe57a2077c1ad01de04b40038a3f2ea62f82077c5c10af2001c027812d02a603bc08780e90bd6221c819958f203503a627d80bb203653ec09e80e881df03bc0968007026e2f0a133c40f082d054e09680ef000e53bc2e085792bce17ac444884f10de221c819804f02c6054c08785870ba2099c398833f055a563c0d090ab08850ab6003812d29de1a1c2f384810559099e096800717bd054e003812d0b8215e4af385eb110e3da48538bc281df013c0d68bb902a6099a074c8e709c602ec0748a6f01de3d6a133c04f025a099c2578477069a4bfca208391000e25a2074c4d309f6138c05d894314de00940748f5a817713ec05d43918eea00921b0c78f00090ab63c78e4884cf17042bc8007025a579c2f5888b1152099c02794ef02c60eb439195b9069a0cec15681e30b4e1b048fd873f0dde1aac3b3871129e5099e2f3812d0f1e001c34394ef1df50706390871d1e661cfc99d95b10ef2131a0a9c12302a505fe102913c82eb359c14341538b8207040a9952482631b6c75a412d809e0d3c245812d009e07941ca907102c604c4a1d8506825b013c0f28163072a07848389341069e5b84096943b01cd04b6027812d0b2e3cb4442906503ca058c1ca81e11fba03cc1b08bce825b013c0b181e5069e0e540f093412dc2039c0f28163072a07845a78141025904c60f28163072a07849a0834f2dc2039a096c34f24da5daa027c1750e7e04c42f38007009e))) (q (ReplayFast.packedGroup 6 0x48cba981c321f652cc5fb80a90e160e6a089c07d07b607bc59383930592431c14185971772044c59482458af257ac1228884822715e45098a1b144e044c50c8d1b070a16fca6a888514424b9c35e86e706210a0e8638b29163616f44518b068227284c50d88a3144d01f609383db03de059c164839300fa169cbb38cc50e8a347c0898587050606e499e860d0eae0f84b984283848254641648282822701f42d3812702ce0e4cbb3932f0482546416481131ae2183400896c528ed0bde38d85c1231e5a9417b93dc87fb4dac9a7828684b301f412c878d21090f7633c83fc87b7049ca3943bb96b230a21cdc6b70c610e5e6f38e610a4a39a21c8c31f023a0c6216dc2db0ace107445b42db9eba13442da82da871327fc5258a2928aa28f217ec1e5025a2ada12cc1271a3d08d62a985670345049e1a58259024e099c1cb8258824f09640938b1b057e0e5c594871b0f1a0bf4164823485fb50e4583425985fa049c1bd834b024e431c00e8259071241b4b244389978258645b1437b82e60cfc50a8b1b164e15ec27d90c706962ca458c95eb239a22e438d8739110a22242cb8b07231e419443785d1072a2c7c905872d0b0a2c8c37f93cd26b50bf609382bf05fa0d3c55b42fd85fa0964863834f157241bc54842fd869e2aaa174d0c700390afe1a78a86856f01ac00e42b3945651545014271809e0072133c5e7003907762bc8881111221bc959920d04cd06de2dd91788097012c0ee415396322c9c5909451163d049e1a582c90e8a0e34093834f218e0cfcb4e8f5904824cbc0db82b3064a0c8c1588283056e1e340a9847b1a621aec13842b781ae07bc99a83d9055a0bf40f781a70b4e459c9ad856d0b0a021415b81f905d20afc5b783bb1e890afead782be85d32adc4f382bf882235da15bcb07150e11d47a242ad8b2e090c0358b6f179a452c55b42838d7a2ea4ae242718dfe0e342cb814d0e2e0b7c1b882712ca62aa458c911916c1099e9768ab884872a1c5948b1919d62c9a0fcca4913fe28ecb0c8a2882a7177c28c85832a86130c0304133892e5f32093c01f0026002c00d80de824b138c27d8a2281df0bb476040e9a6ba3f1c9ad40dfaabe5182057c5c11102221c81981ad038602bc84f8125026613bc444886f110a218c2bc845d0736037c2ec924d1c0a1e6439d873d08261844383867d0e51036e8018fa108860682055c2b7111101f63a292f880d7054c1c7874506aa02ac07785970ade17042f688872066049c0d480b107f23da48538889109e216c44290c700d6001c03e8ad3135626944d4843318860d3c0b38c49016a4b8c07482670246303c6209409263a3dba03ec153071e03bc2cb856f0b8217b409383f9110e3da4853806b00fa0904164932f26b20b7c6b88aa9069e059c4ae860c80fb03bc2cb856f0b8217b44428f9110c6049c7868153071e1d1405583f9110e3da4853806b03f20d3c0b3824305064a0c091840f281201f406d428381665dc2121c11112fe03a44cb40db81de02ac06884fb0b2e15bc2e085ed110e40cc09381a901623da48538889109e216c03585e70a22036c4bd897d1812301c05a826681b702cc16180da83f32b3c56680e9157502ae0a981130b2e15bc2e085ed110e3da485390c700d602ac5e74113871e5f52055c0ef0b2e15bc2e085ed110a3e4443181271e1a1c6c0a98fd10e8a174c27d83f9110e3da4853888b115222443e3888910de01ac554834f02ce02ac09b8c0b022602ccade413789fe250c09b40ab82a60e3c2e085970ade03bc03585ed110e3da4853812707f21d1438d8aa9069e059c0b58fd10ba613ec44588a9111221bc055897f180e5a9437f8cf1082d02ae9dc80aa8227302c05982c30156044c33f875e82a7165c2b785c10bda221c7b490a7218e01ac5e785970ade17042f68127110e3da4853806b029f41bc5e0413782ce1202093c06b06f6165a074c5c10bda222c454888710b6179c161886d0afd01ae1c8806a81b736541e88db281571ca489c95c880d7165c2b785c10bda221c81980ab00d645f2036c28705060854808406ba18e090c03689bf138603bc27d8597024e048c2b785c10bda221c81980ab035202c444887c71112213c4428f91057e0d44003816701d2305c05982c3029e044c06d80d900d61e547b7882d18c60e242a1406d81de165c2b785c10bda22147c8886301563c3412182bf06a2221c7b482e923f6059c1c9816b03f20b24036896317ae2f4c799858d08ee04dc0a941f9857e059c1a880ef09f6090c09180ab0b2e15bc2e085ed11221f1c0368bd31ede021c03581f880db1c6c2b785c10bda13ec0938887206606a40588889109e21bc0b982e5000e19fcb5290dd0a4a0d2421b842f104201b42a483dd23aa03644af87908487165c2b785c101de17b405588872066377c83782bf010e03a616490c701de165c2b785c10bda221c81981a901620d447b482e91112213c42d839323f6059c0b580e912ee25d44bc8bf70c1a02d4ae18bfd04ce2fc423b815382ea08548b4843481d3059c27d8123035217042b785ed110e3da417488910f8e2224437888510c63e442e986bd12e225e40748465018e0ab45f8858d0486183c0a98bfd0dc65732156c167024615bc2f688871ed20ba4444884f10de22147c8867f02a60094116833b0aaa1c640d0806b250e) (q (ReplayFast.packedGroup 6 0x1b42e883150e260c7c09185c102a606b4884415387122aac5b180b30af64a0a06cc5e703de17cc0368b2b17825dfc06c41358726431c2f3806b177202e403681dd1656054c1eb96e10b0e17440b88167026a05ac5e0967f07be11f4837870f12f245a20eec15307ae5b84035806d02ce02e42f3816b010e5c645dc806d0ba205c4a49870f07be00b48b4818f004618020a9c39302a504d62dd81350e4a19aca37415382a601ac2e88167050601b405c808707a2161c5dc806d0ba205c428c83db06c618943a0870b07ee5e3412396d302ab32dcb68415380d62ee403685d102e2431c05c85e721ee0f4c1378123051217cc59581530af259fcb94928282a72dec52884fb2e525912075cb1b165220ac58340bd879e02f2074c3cf067e05ec705825f1102077444382f9271d02e6863838d0bce02e41a592d320f2412414f82a113764b1c1c6874505b247ec1a582d32be6557c408904920f2418c5dc81670b2e19cc2b785bd1e5a221c7b491352bb609348da82170c6102e6036808702aa02e42f380e903de2ef458c806d0e8a0e348428377051a03acba3938708560f3cbcc8345150d03ae3a2838d0bce02e4074908506ee07bc5de829f01ae0dd416f955f02aa03ac1e793b701522a1c50a82c3205903ae0b7806d0bce12cc19d8725142a245454382c3048640b42cb80a907ba4f2a074c06d010e055458c806d01d203acba393992b120f34b4040eb81d20af40bd81550172417c58c95cf2192048c37f8b29160e17ec54340e982aa02e482f838d0bce0f4c19f83d900da28545948a87055a1c6cb1780e90b0a2c7a05cc38d2abe1d140aa806d0bce0d3c0b39767081e02e431593992386086410d95890b2e3dbc0088613082e054a05cc0b902aa07e41e88a1516320d3c1c68fdd122a2ca458384fb25ce221444388891f22218c7b4886f1e1a2c8c0758597287e49cc88140eb82ce05acbb3955f0e8a161c80e85d105063e3407591f50c621074367964e83f302e41c6834f02ce5d9c0aa92c107b62c642cb8f2d110e3da42de806d287e1c240918ed30eae4f2c1b1803b1ede0b2205cc167069e0e34036816b0172055458c8087071a0f5caaf87452b9e388486481230dfe1d5c3ac88a12f2a165c1b6870f258641720aac40f07320e3417b833f076e01b40358745009e179c0f783d919be03a42b6804f0bce17042f6888910de17440f7851903f202cc6b996b701964e4402385390dfe4acc0ee8bce81d317443a28d8b01d2337c3ab815485ef0e6402785e703de0e341e9806b0e9a1744036835f0aaa155c8d584b302d6504416e8293052a26ec17b91a705f90bde2c2868705ee5e54b9493b904ca35e21afc06d009e179c0f7838d07ae01ac2e887451b1603a43ab8cdf06be0bd21ccc399081f01b404342838b0e0a0a1ccc39900d601b43158745071a0d3c0b397670bce0f6c1e883df8b0e01b40168d2f1daa39ac0c7835f1bfe36b417980b314750f6e2e8806d0c560d3cb70858702ce0f541ed81a102860d8c3ab973107c205ac1eec5d104ca3cdc04843db8ba218ac2c3818f1f3a43ec3ab8362873301ac2e8806d0c561d140b3806b0b0e0d3c1c690f702d604d403683d3024601ac2c3804f19be38bc1af82371ae60a3c0598e3314521b849ee4315862a0e648d5439b853e12ca05ec0bd02f50d8e9e5900d25890bf69cc82fc862b3e7c18a42fda6da23f217bd0c90a5a573a16dc28f051a26ea164cb292d4a2c7a0decf01037a39aa159d5030671035606a8a4a8507050ca74426f82ce5a34199425998062adc5ed945516dd08563ab831884271e2400e41758b9e5cc20afca29142a34244ff414f8b9a5bdc979850a824f1744a5740d985662972058c92d00d627e203eca21009e29f2036c127266e01f41ca812702de05ac1ed81e51a3e0364b7090c7029e057c8fd8b2702ea06b460189730e72183410982c900da02a42ed81270b2e02c428985c52df2085413787d70c6245a4832859f23e6116ca7542138e2612ec8b391d1042a084c16a926082eb0f6c0f2825917b5057e00e8b26829f079417e8a8e816315140588bed063104ce8b4935e81b301f406c83db03ca049c1ca82c904b2044c099812d1e522214832815f23f65b840b78b1b122a1ce42e1860d23e62c8c36080f305b64d4c0f18971029d057e832839502de04b40aec71b16362c6439c85c3068a47cc591918f0d8203cc58f93532b8e078c0a7c5b518d104ce863812d1651044e0968a8681b301f40968a148163151418f407d82260f6c0f781751772165c8fd82e500fa04cc0a78167024e0e4c164817307622f6c1418b6f0e7206b42b985c50a261c6c2ed8d1b28962eec1c288830fae232c0ae815f01b202c4414885306c60f7c3c8882112e60d2430683dd29210a0e1ed81ef00fa044c0998a4882eb0f6c0f7807d022604cc174414fa18e300a099c167024e0e4c0b596e11a3e0b24863806b0ba2161c09a8283177204cc0a78b6082672ee41cd871b1102221c819888520ca174418885870b8205d45b181ad0e72427c3b681232ea64604360853316d21d5c0998ef682eb13ec440888510c63e442e88bb90622059c8378f0d05ee258c5eb8bd32b0204dc9f4948302e90e6e51e906f14510a0e525828303522dc2188c5871f764daca2f97308507220444390330b0e17045ee8979213e) (ReplayFast.packedGroup 6 0xd3c19f804b0b0e064487d94b30e1618c40998f3304fe0a1415e80a927e606e4b05901b0d824c6c14c90b10d9e0a6c3c796210bce05c4003813101d6037cb2c933082e309dca778ede82bb18b430d95f882870d3c03940db97721744188834f0096059c2c387450e9a036c120827f024204d435d86b50b565064039863081b709043a281670b0e04842d581352832059c28c85870e8a04842d581350ad6036c0da85b50ba2012c15e874d17720c441a7833f01223ccc7e98767050a1c3c05486310d521b0420e8419028642c40aac153000e2f8c5b29659147d054e58f8b230f462ca20a1c131147e139c5f14131a1620af4003813101bd04d6194832506e104c615e90b109ce03ae00383a52e2e289a06fcb572e2e2c3a06dc39d2abd01ce4b280071225012e0b385870ba2146402580732322177c2f185a90b56036c06f80eb05960484136878f1a1504861bb83212f5103ae06d839d02a5037e06d8167069e0e340b540db8096059c5dc80db069e037c09e83932e99037e1a7816721ee0f140b540db8a32161c0b380732322197428c858702ce34bc8c840738b0e059c392861f1772050c03982cd0262037ca4282e321f6110c8ca80db064207cc2f391a3003a03aa06fc1210122059c2c38519203a0e743a287250c42037c20f8cc50ad504c609087250c4202440b385870a3217942b5841f02621d1480e839f01bd04c604881670a32161c39285e50ad6107c041807302862ee431186210c3e5214bdf910106c104860a182cb009501ce0b3872520b2050c02582cb00e60c9c0a18bb90ba20c4402585870a32059caa387250c461884309809105320ea414586870cee157c20f808302420554287850b026204d20aac15501da1af48ce874882ab00945dc85d10622161c28c82851e4e5a2c202958d2e6206443a888ea82431a1c1d485d10122059c2c3813d02424654ac681f30d7a4ce42fe8ef680e71c940b380728287012c392861f0122059c2c38bb9069e05541e281432eca0acc9404155869e054e0b3816a82870f14b589280826b5a2c14241318b0e03b435e850b2f1104b69dc8efa81db17443ab86bd080a5cc2030cb65000e2c1a025c7250c3e187404881670b0e2ee428c804b0c560184117833b067203b48c8856b010e107c09683652c0104b631186210b0e174428c931f258a091cb9885330eaa04f486c40ed8e4a059c11783390676021c65b8ce70d420d948044061869e4fdc025862b01da14dc076809100960d3c28c858702ce4644030862b0ba204b43a287512f2e044a096c0ed0122012c28c858702ce1c942b5841f0c56188c310861d0ba23c9c012901d049e044e962808681db0244025834f0a32161c0b391910e4a15ac20f80610c4618842e8875501da091c793912b0a6503b6048804b069e14642c38167232201843ab862b276e021a030c62b0c26174487d973103224004043836301da1294b6993b7026a575c3c7404b8e4a188c310861f0c26059c2c38bb90ba2146402580611e9643ecb988767027a52142d49793232219cc20f900106725a2ca47828680c3012c03685d100c216a46724073845e0ce2030c0910a32161c0b391910e4a15ac20f866f0ce6012caa386230c422ee42e88113050e09fc04d8025203a04f4299958d2202124c041911f025a0cf415c811f00c216e40f3875100e504b603683a903e6179c00e8b23142a2c1c59494dd1635044e5dc85d10621036606c81131d623adc36e8eb88227044c37386e11d79044e0988eb281b3036469986e50dd63c7a06cc6e90dc61bb478c404b9772174418886bd00da02440b385870ba21464025827301b25cc4089914e81b3012c35e809102ce161c2e885190eae1d546978f2723223c8cac6404b8d7a09f406c86bd00da059c2c385d10a3243ecb98804b022746442d4865d0ec5036604885d10eae1d5469785870a32059caa384710e4a188c31091910ad616e4ac6841f014a44aa048c5870ba2050c7ce90fb0122055406c83fd0eae5e2400240d98226059c28c858701b21c942b5866f2a8e05545dc800f002217449a7936b02860ffc87d870b012204b4a7d95811f3a00347c48d5b02a60a143ab8e951cde39fc78d95111b65054e12081528227161c00780110ba24d3c9b5814307fe43ec385811301210556048814321f61c2c1ff85d102ce50ecac094fb0022003c0aa92090265055628c858702ce1744ac094fb2a8e142a0a9c28b285504b633981138c623ccc0fe40e98af2102a048c5d102ce0a0c1a7858726d64d3ca7d80870596024206cc5d102ce0a0c1a793f6817b01b404380b900fa0d2c1a790c7017a0afc05c807d06960d3c86380bd0bce0dea05ec3b700d61744036974301b2044c07480bd074605ec7058757026a42748579322822701ac2e8806d2e860ad206cc06d07960f3c15a407d81b204b48638b290af203641ca96e102de04b405c816b02a6044c03e81250be222148328b1b0b862c8a03ec57902de0e5409680b90bce03cc0f185a702aa3cb49bb8f290aee165c03e88d7143e1614307415582de03cc0f185b70b6a1c6c2bc85e7110a2224832886f163624540ae873923e61b049a9944509fe3e1481494d082a70e54b70932b01e60444be240d981b2431c05c8b29048a285209ac5d10a321d4c804815481b30e4c03680870172431c035813501b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c54495a902ea5c0a066c3931fa2261c46f806d010e080c0ff8205122e4ef406680b31b3e4eca066c8df00da021c1018917277a02cc6c640b5ab8a021a058c5a5269502ae008820325b1008e80194850df61d9a00fc6870259004601180cd045e008c05e80b10046033400889bd003e2ee48318906803f0ba4011401180460334008894d0162431c4fc9455121a00665dc801c802302c401190c7019a01b404381110022007c00c80cb11de071416180b3003a04146d68d9301e62ee41e880810331008e05883e1004602ac003893b009e149c66e97b703ce33340a28270815702c42e880231222247c08885e107c2146c1f18161016a161c5dc973102c602ac48c86ff0ad6079c1a1871901d2149a05ac91f016217440b840ab82c202c42e8802312225e6c48e891f022217841f0851b07c6161c5dc973102c6246437f856b0686534c38c892d01d233342934023804602d400380b103c25eac05885d113da5edc0fc89c90156149a05ac0230162174448f80b502e327b4bdb81f9124257bc29340b5af5602c2011c91502e21c6c0e480b10022008c00381a903c207f405a85270f1e41bc4d7821720ee05240fc932d1321085e2e08579000e02c42e8811107c218bc2c397310a661bfc09192e30bd2273409b89c8816b001c05881110c4218643e183ef2a1a273434089c9016a19fc6bc41fd800e02c42e8811107c2008c0f681f317725cc466e87c32c561bfc09194cd08be2724aa587da82e32764003892c819f127c11b40cd91aa02c648a8007019e033410b80110c3202c4293893b13b227442e0888120de15e47b5888703fa26bc4c88f6905a60d3422c91348163245406780cd042e165c058806b129a06a4036808702220f941f188ef01665c044d1817109a20d2c036808707260b0c89989bd070a0eea0b8c34b129a035c68b839325a226f2067c11107c20044011801f0c42186400c81710a02140c34080cf124a248c49093c107d2090a067c245022205c428081e1019e23b2122c007022205c42818501048a272406789da848b001c30c8621022205c428186810a020fbc1f0867f048633ec03680870f1a02cc6da42439c8217f47894171819a14f426482a70536091c0b8893b000e24420b8c2170a7a132414d811107ca0f8c9868171000e090c49641718992033429e82a70536091c008802313a205c42b9814b0489091e008801f00da021c3c680cb2f4d091629e80d7123e07840f681f923b206a40978159084a37820b8c53d09920a6c1f086210c32448c4a181e10d02272433f84f91d623c3c0b88cfb010e1af469c42438762001c1c181e102c2231c75688f509f2250c4904241ad324b141e89794820b4b7c08840cd82220f8400883e5003e188430c80cd00da021c08280cb045e013c47780b3038a531427f89e10d0236920e2c06d010e02cc02786270c3227a435f81c4845f02f44954105819a01b404381110022189c011801f0c3200642e6878d03d25d143028ced0a021afc24440cd922a0414293824103c20044011800713a203340a5822f03f10906088801107ca008c31780e71ea108be0978007002200644e4808100de3512066c007022207841f08011003e162c0f395092a1a03344e6928f1391041610b80110046007c00c804f125a24942de804f0af2247c79691d311122474437810522ea246210bc73f29fa04420fec0070a4e013c49d857303f20fe40f041dd8b9a5322067c4730022189c00f861900da1afc067821d03b907e6482800711e9078646b800711d10776043814305b64f2a0dccd87249505c616182c111d1058648f82c511ad057624f978a82af3f947188e170806386a0a1c285272e021a098c39d20f1049e29083831e7102ae0559310820b1c6c88240ed873a05ac82e40eb8daa450206fc1ef07ad02be0fa81e0814720c441c8863214243aa04fc2571d1a3a443938e8680cb5eac0b3873f02ba0eac0328167202e5eac39f809f0e9a57e204fc73f23f21c8c2f180650832059c9f490170b0e5eac02580df218e02442e885191a0e44042188b6d0c165cc484e86fd0bf210ec04f96f30146029c057409f81221c8c2f1806508321cfcbd5804b02ce4fa4218901723f22db42fc85190b0e341c2e8973108761bf4880860b01be431c04f80a5015f02bc0f99278815f0c8c15880af059501961a0804b177214642c38d070e46178c0b381610842588c03280eb177a0eb462281e1275206447d090fa81d7161c02587232f56037c39f90c72202530409186c101d6001c0998b07164e130459140eb97be2c745b2928517cd037e39f85d10f0e1d94b8c8f8d2562421a06dc5d10e1e4e241fd865a815f2ee42e88311069e012c0488587028604c409380af28ee09fc35e865d037102be0a180df02ae012c0a18131024e04c406f814301b62ee42e88311069e012c057870b0cba03b40758f9681db42c43c740af857a04c406f814301b62ee42e88311069e012c048816721f61d9cad881950d56520c13c80ed0a824fa432e8323064203ac7278f970f1e1e14360810502e22f8c5f08bc316ca2f444b380af17cd05c65a480bb26d104160828133800e2852098c5d1296103ae025809102ce161c2e8851901d65cc43b39483087203b2075c5d10a321c2c3ab8631050a3c9c0dc960b093212c434f40df8286036c5dc85d10622) (q (ReplayFast.packedGroup 6 0x29e05e8a4880fb01b404380a900124eda03bc06d010e097c054800927961e343ab807d002601dc75f407d80120c6403bc3cf1c15004e05e8bcc801301b404383b1061e0024890865727321c4c7c5821d19963364172802700261e343ab80772f32029c06882631d8a37ec03e8d5e81a301b404397991f3e0ec46f68ea11aaa05dc06880e31089034675386351c3e5cd475240a7801201b432b8cd927321c4c7c58d9b061e0024009875700da195c66c808700ee5e643c6821d004e4e641728ccb22420ec46b78d3f00fb05dc1a488230f9204e4068838880ef0024009875700da195c66c93990e263e2c187808707a20f1c19a9720802701b40048657199600b403680090cae332c66c80772732004c3898f8b22420c3c7cf91230b9a01b403e92f31e9a0f141b88dad274e293203ecd610d0e3bec76a8dff2ca25c8a03bc01300da002432b821d0016336466593990e263e2c890830f1f3e0a2405385cd00fa342c34e828d071e1afc5ad83d7013e11cca6284d3021a3584a0e81291cee37a46e58e7d02ee01da086cd411b62362487c8db4814f01b40048657199600b203ed47f2ef1004e009806d0012195c10e800b19b2021c03e947f2f4d027e3438f4d282901f6009806d0012195c10e800b19b2332c0dc86a50eca17340164013861e4b02004c00900da3e7c0098653043a0124b99800b061e01f418d8ce3010e165c12a82d328fd00260368f9f0026338c329821d0092002c04f947f2e66165c60e83c500fa0c3c05381ff04b616bc1e885610012331c26c816708f9029e009865300da3e7c10e80492e66165c60e83d11996424c016409f80da3e7c0098653043a0124b9987450b2e027c60e83d1078a043204fc06d1f3e004c329821d00925ccc2cb830f00fa0c6c1b6828b2602174c85e83d11839004e0ff806d0ec2459c0098cd90c26185430b809f07a20f1c0538745069e4a541bb40a780da021cbb78178813f01b4043801319b218543098617014e5dbc66d830f0726578404f8ed10e4e3bd2053c76103fe01b404387451e960d3c94a817907924d62009d1670ec201f40368f9f010e086405383c900261d145db8cf50731004e10c806d1f3e021c009804902e1004e10c806d1f3e021c0098171ae660e62009c07d061201b410c81b9043a185412780131f363e7caca8761014e0f24187878d2632410c0dc806d043a185412780a10c9a3e6c7cf944518d205c42298eed017a4f12053c21903721d843c6830f00da3e7c1e981ab0092087430a96850142029caca82a503c908663b0878d22ce01f40368f9f07a20f1c0d580490612087497a806d010e5c847cf828f051a3e6caca81e5a88a31a40b88e2c83575ccc255407d80da021cba39387272a01f44b7972107a206e203ec06d0432562410d83ff0c2e184c9c397470f1a4e541878f9f03fe021c3a2834f0b2e01f41c283d103ca06ac1b98b32861f01b47cf830f2bb20e8c9c3939507690e8e036830f1f3e5764b9983a30b2e0c0c1c7911b217a0f3c60e43a380da0c3c7cf95d92e66021c1d1800b008a0ed4a3f859704aa0f2c60e4255ae26501426b82551bd6149474443b5ae6601b40438761079a0e621d1c06d061e3e7caec9733010e0874bbb86150ca60f341e781792ede0e661c28596872757841da8e9a871b448432b8ccb0349079603682e52e8e1e243c680bd0387076459341819492013c50a40d186a206049de80a901a2070c0f281631b0206920e1cbb900d6165c2e28b6f0352070c3eb90c71806346c16d8bda871302f455b4181810e2ee40358a4901660602062cfbd01890e16a0284d704c637ec77485251dfd0dee036835f010d0d867778e6304c23a8a1afce311c16098470d40ed8d4608ba008c01101d90d5e008968a869f004420b41c18022070203dc01100f50d1600884008473004411c42658022099211fc011047d0ce6008844886530044218432780221d1a18ac01109750bf6008860a85ef0044b8e42e980224262173c0110c0d0b7e008929085b700444a242d98022561a166c01124c10b2e0088fea8593004493a42c18022538a15fc01121650ad60088f2085670044b2f42b180225452142c0112bf10a0e008901484ff0044a5a427d802252da13cc0111ecd09ce008921084e300447e941df8022077a137c0110da1096e0089168848f004487f4233802208ca122c0111e6d090e0088f32845f004431840258022009210bc54d0a1107f605e81d883f302f459341e18a9e15740d140bf9cca02fc75241d985ca00720ebd5e718ee29c20e2c0bd166506661dc8e6a82e32a040b884e309ce29f20b8ca8114f613ec64b416783b240147ed86870576199cafe80f503ae10f20b0c57907065c52096c1670679044ea938086812b025403941118e46080410283ad02de0cf2082d339010d03a61a19026819b09fc089409581d2033408283c7012904160368087040607fc96294bb03fe08141e1812c812b01b4043820303fe08147358ec91d2652ec1738253077e0252074c0e9040608141b8896081d303340368087040607fc10280e9020a044472d825b1dc24e9c1e6812d8eae3afa088c105019a080c102837103fe0d5c77183cd1dc90416066820303fe08147428e5305ce3a1c1e693a681d301b4043820303fe4b14314820300da021c0ff931f258a12940668205274e) (ReplayFast.packedGroup 6 0x103c9e3828b07b2053c14684af051e07920a7c28d081e12bc871814f0aa60a3c268428b881e0a2c9db4359881e0a1c9e384c9004e0cda156c337081d0a1e2648287081e1324152c02700124e72143c0092da509ee39295f50ced08e6143823884b30fdc7fa4125824a1d5c013840f01a25b4c35081250976009cb69875b008608d212ac7531fe9094e1a5831e846f0d9c7fa4235ada65a0cb69840f0b2e1024a02857d04a60e5a092c027019902b6056812509ce2d5210dcce119a6149467440278f1a009c26984bf078e0f441e6840f00121e2412c9795043608d4359823704aa13ec5f74237af2a08dc25295fd04f6114c1c982bb0db219bc259844e84f75e5411b84a51fb64aec33482bb072612cc2284259804e1e243c6828f051a096413d84d3043613345fd84fb148909ee27384e30d8e2a1212cc28f07a238ca12aca41046b13d427c8a48843756bc5fa84f3149106960d284df09ea311a0d2cc3f09c630ea056c1251449009e01384bf07a20f3411a849d015a1a1c22581a5051e0a340048757219238d20d2c3d10986103a056c40f07a208d4261849d034a009c25f83c707a20f34207828f051a1a7405680091c5e1d6c3c687890eae1d4c86482590a320954b64851127721784b76831906da086a12cc1f9055a01ac18c825906da442a056c28d268e02b211ac3d1004e01d471641a5804e12fc1e383d1079a103c11a84831ef20ecc136953f00ea0aec23584a50eae05d4152938d034a59cc13d858d089e159c0cf42a58ac23a0425d4235854a0d64146828f079a0f447168e2f0f1a08d42c6844b24f10a961ac80270d3a103c1e683d106b61e343ab8753054a07e40358e2314921c9c4b6449d87a238b21adc35907a238b4146828f07a20f343c682358a1e12742888fbf0aa6159c11a835b033d0d661e8840f079a009c11b86ad06b20692013c00907a2103c17a84ab08e6131c146828f097e0f441e6840f01363de40c183ef004e011c26a84232b9e38c426b863f1c2638cc6568dbc89af351c7088e091c1a0aa431e963689ab131c1e883cd09561e34146828f1c5a143c7df85670aca5042255c3d10956103a25fc4bf05120f440bc840e898f0f4426344c9aa7e103a263d795081d130e0048236897f0f441e68e230eae4014b9244bbaa7e0ecc25387531e4d0d66329804906b112e655987a3155d12c69ce840e895f1a6c588864f2cf912aea9f82f4894717342a89788833306646c8449b88ea2cc2245c28b07ad11ee23d94ba8913127ca9f44838076010c0d2448188ea0074598447baf5a4c1cbd343df881e342c1ef81aa88eb001c58c44719e8e2ef2170c39105c10b3630a82cc88230e7489941218e8a04821c6c411071903a61c080e881b71ae406d412b8256103a237c0392a41018e100806281db080c076417190be05c21b9c373081d05fe0bf809488cb510404a4463840a1be411741cf881e073a1dbc51f076d0ca639f832885cf05bc173445f84b61d920d5d3cb035511669878ff28893052c18e443d821e2cea21cc439000e11d221dced31d7e053408e93608873148c556443782620d4a21accef1a46098468744339ef6110c23742e1a9260b8475f443185ae2c1a031c09700c600921bcc27106f103b633280ec885f0b4c1a683168857063c0fa4425881e0d4a210c49b2045075e391833c8177108405d81d6884313bc2798a708177108420e95c70175108663e95c7083b107464184e714e1107627d84e314dd10660158208882f31640038b3c882718f47f6439f873e0dda17bc04f16390b3630e846904e5094633b822e84730e24254416d82de172428c83a904720b3407382f70b6e11ec8b3822d0bfa05b410d8697246a1b6210dc2b905760ed410d40cb84a2032a04fc251013d104612895d8871b09441c6440b84a25dba202c25127290d8e12885a286af09441b1408786ae021a0e0c1c1010d100e12885468803094425143ff84a248c20c1c25103050ff612884be84cb094413243fb84a233621fbc2510b1104ae128812a87df09448ff427b84a209ea056c25101590fa612896fa839f073c0434315862a021a174c2e9010d0f968e8808687c74cec04343e184a2569a1efc2512f2d0f76128961487b7094466343c384a2466a1dfc25127210eee12892da87730944b2a43b784a217fa1dac2512da10ec612895b687470944a3f439984a22bda1c9c2512b3d0e2612891a686e70944b67434fae12021a1a4c25125690c6e12886a4861f094471d430984a24c5213ec27d010d0a961288f5e850f0944a32428184a2518a13ac251199d09b6128927e84d709448e1425f84a2448212ac25107ed093e1288f9a8487090c043422184a2088210ec275010d03260648086843709b4043421984d6021a063c0c7010d070e128821a81a7094406941b184a2093a0d5c287010d05c6140808682cf459c3b085fd245904e635e808682534eec3878d34821b42f418383d481c7546404340cb897e032c138809b06ed03466818d0f04a633ba05cc1b10136033203ec5cd0ecd01dea02857d04ae3244774406d80da021c00480a9276e002403b806d010e02a427593cb263e33543c687570eb61d4cb6890c7001202e40bd8b27003a0b4c18c407780da021c054800909d64c7c9e58cd500fa1e343ad875300ee5b441b68365218e442c05c81c30025))) (q (ReplayFast.packedGroup 6 0x7e207801f07d21e3407293b707960f14207878d012a007c09480c101ca0fa404f84b1051e0a2413d40c1803e1e34072840f07d2160c2e480c10eca050c1e283cb05dd039600f81eb081e0ee4261953e81830d5c9a781aa803f027420781c3003d01d62e68482803f1e3403a876100da3d3406083cb03d610ec00f407581820f2c1e2878d03d2027420780e52a7e086c3aa807502ba125425185570e2e5d9c1fb421b81ca1e34207953f0b961d94685874308d503963c6840f01ca3d3403681bc82bf173422f40e58f1a039404e840f0b9a12ea072c0c107960af43c681eb029a0274863840f0e2e4b5c37c83cd2772097414783ad17922f143d18bce81830394036878d1e9a030437f81eb029a165c0f4809d081e1c5c96b86f902be0b0cb2993b91d7503963c6840f03560334a9f85cb07bd03063c687610f1a103c03683d900da3d342e5840f297601b420790bd201203941d1409d881e03041f486530cae086c01380ed0bfa17d40f58597029a027210dc0c10cae4eba060c305081e0c6c01380ed0bfa00dc2fa83c9019a086c060431b881e06f430a840f2a7e172c685846a860b1ae403642ef85120f0c19941298b921e34b8c812904b61d94122806c857311d45e142b389ae3aaa026c46900990ab69f982cd1e45095675482631b5508e6385870f045d086e5ad824e82f30bbc76241259d4e3bd43718efc81db03b4092802702f202e43198ce307a6086c9a1834b0f1a004a10dc12501da103c109c09b07dd05e607681250136009c20783bb06bd04960768027081e05e4bcf8ce31c1503b6207802700120cda05fc615044102761c48385008a0eeca9f809d047102e60048037804e02e401b8757035500de05c8757006d01ae37386ed1d4d00de013837b081e54fc1e480b90df20814013840f08e604940668ce7086a026c109836f06da10045d58361059a00dc32480ed08c619a433591bf05720ff41f780f50d0e07a480d80ad00d606042738bfa806f103c0138361019a026c05f83ef0dda3a8431c80368427009c09280cd0136103c21a8ce701720814205831b059a069c08f81bb03a6404c99581e9017a1bfc5db8597164e230455b41258eae02e2085d00906de3fd205cc0b900da009c20781250a32173c10983c90216179410d96d3094a5a0c02183bf214609b42db91dc8437084c08583cf079202e403681250b9e103c277821b2146155c1cd81e28437103c277806d0b9e146401384a5092232dc3a985b88217042c3c681ef042702e403681250216009c207821b042632fa10dc4a5066d084e2e78539023a0c147f78336824b02e40368255094a125425382130b2e042c207812520120dbc2778cdf076e16e4aa8821a84ab084c01382ac8427042c3c680b9081e0f3c092821309ca0c7a109c14d1da602f41098b32821702e43ad80b90ea602e403684f104aa009cb69840f196e13ac3c68205084212841da912f09d205d415683cf09ee503c18f814105661a1c08544f78b2e009c20797b5017a009c20784f70e122ccc62382c30166139c6ca44f78e12296a12ac0b909e201b424a82552012026c1b7855109fe3fd42b184f689ff157427bc40f03060fbc0ce83cf0341095603684f1004e103c35080d104a913c6207812509df16dc2d585b10b4e0db41da44e981364782272cc1105a60e8a17cc2f91bd9137e17c8e668173009c0d5840f0172174ca9f42518ab2147412844d99b86371c36d8dc4885b06447f843ad8f1a07da163c3ad035a0b1a1d6c42d1615075e1d681d6874f1b642f083a70b71075e0b781d689af36b41318f00884f45fc3438e2f084e103ca774427884e386c8bf86871c5e0b0c9814427804e0b4203cc079147d107605680070839036661984e714a500de21380d90dce0a9c1508def1b9e39d401b80570cc258dc115417197d6139c52040a18142025c0b8432984f2075a0c4c4d70626025439f948d20fa0d4c3ab81890e460ca4a6083ab28260a3c0eb815b0285135e18980950e7e52341a9818920fa0ca4a6083ab0eae03340d582a102b6075a26ac70f0e16012c11744d184f20cf2263cbe7000e2c9a224c6c72cb1003e102800f00421122261cfef276112fe6eb8f632df112ee9a287172cfa4c4a259ce9b05d63a62257c1ff04060332255c5690aaa060c1f781a0818306ac1ab80c12a7d12762738b0e82db216ca72413f827e05b2191c78728b109de13b8cc300c10c8619083230575120e24187648917012c38b44838e8a0c6a236c599142911ae205969883b7058c0ed82972331114e20f806888a30a340a1444f83e60bde17b8be6825b04b41a940a389ca028c1a1943088973bd487c8ee888130a3c0a143fb81523d34b2b833f081e010c9d885970d0e02fc814879f177e2cda1ecc49f276d0f5eb4c840e86c70d8c068825887a30fec20743cd88da5292193c32716c90f1e351869701990e5e51e97bd17a50d9e52380dd17f10d6e5208b6701ba2faa1acc3d7004e0f4a012c05900490a961168086851753043c74287804e122a0ccc5192bb9053e23a8ac880db01b420784c9029e0a92036c06d0012053c264840f033213240a796d28333009c0cc41e5804e042a0a7c14f0d3a132420793c72cfa191c327810b0d3a103cb3e864f0c8e053c01383cb08f9042e20797b5276a1c9c9db83cf0215053e14383590992) (q (ReplayFast.packedGroup 6 0x475382c5005100be718804d09a650842274029809a11b2000c03100020bd421f40019d1e38c4177869100620b4410e8da7011a3c042fe823b100e20243cb87b50052357c000802f08e6030c003844e805f38c41778f010052357c348803105a208746d3808d0476202c41785fd2ea2143477a84b50cbe454c3644001800200bc01994011bf63ba473c84452a0500a6348803105a208746d3808d047620243da80391cf20a4c6e980f70b3200a201cc031043a34440468da6806300c401c8e67008203340d5805b1cf2198c0238d5f07325b8c774820d0fde3ef47d5404780b639e47188039008202840d580cd0062399c6918d2500560aa402c87fb008e0fbc3f88ee91bf659ac3228eff041e0b941768ec507fa01740e9953f07722eac1b78fa080bb06ac9ff804d038e1404a9f405b8072010414f80cc80b301040d580311cce0aa47fc80e0807b198c01e405189a650b2020ce670082357c01c82931cf20aa43fd87f100620a340a182f501c1011e24c804707fd010601c80590062010477a873708a1010617782d11cce18ec01c80411da2023c10587ef05260a3473c80c51d1d010617780310072399cb5482d11bf600d4149828d1cf23a3c06294890fde46ec77a403180721b0402e8d5f0062066c77b8e672d5237ec01a82ef05a2348c692829d1dd21914146814300764fd402d84231faa3bfc26f92a5031900f61498e78806300e402e8d5f1da2023c02c8e67006237ec01a803d1e5e014410786451dd2111c020808280a300e414f808b1cf100f673380311bf600d402e8d5f019a0bbc07e87ef05a201c2018ced1007201746af80591cce00f404e8ef5024a1fbc01880cd05de020c168844700a100c602e8d5f007a00e40478059053e02ac73c8115023a3b147e587fb0062205416741258072399c7de80fd053e089473c40fd9f523ef401c8e8f019a0bbc1498e7905a23c2204ec6e11ddd00c6733820b041e00c41c98da6811f016473382e5043e0bcc04a8dfb007a04740558025028501c67688e67041a46ec1048ee91dea3a2c17984470501017601c8e670056023c75380710526017473c8ed10cc65aac32286431dd23bfc045820905ca087c1798fd91bf5022e73387ef1f7a089202ec071011e3a9c77780391cce0a4c73c805d051a3a3a02ec40f0056031402e87ef02e655341044071811e0bd4753405d855220043d580552e7500e601c8ea7011e374c01c8ea700ba357c07e8e670056014c04580cd013604940b980710f4e1fc4070809d04323ba47688645041e0bcc12e41259ba600e4753805d1abe03f404580cd013627fc092817704323b420bbc17704bb0fbc6fd421980723a9c1d881c31e010496269840f1c6250b40fa40e1ae4e083477a91a91dd1017601c8ea700ba023e3728eee80bb022c01d8039019a026c6e98e6700ba39e402b94010ff61fc4047820d2f063ba2047c03906ad017604580390d82017409240398116374c733808f1abe00ec17a82191d1e201440387f30f2e038477787f71cf20174a238ef5088a18ec77480391e4903860478d5f01160bd410c8e8f1ba620143708ef5100e1e5c3f9803b1cce348c69280e10cd6511c220844d088e0cac7748fd51d1611ba070cdd30fee39e2047c08b1ba6399c17782d104323a3c0478805100e20243f987bd2e4e3bd41068ee923523bbc25b847e8117374c6d381ab028609741828d5f05de014c07b808b051239e43fb88010f561ef415180e102e607240f68e30860b52240a181ab0512399c77a8da7006206ac73c87f70ff61fc48dd82f585a20bbe0138f008503101c6fd425f8866291212ecdd31dde369c07d808b1dde374c6c782891cf1084617284df085a37ea0cdceef014f1b94753404d9e021e24026840f1e02009c75382c3014d013678080271d4e03b42078d231a4a17d40f485fd28421b940358efd1dea19940cd8211009a45dc2018f8e809b0ff42578f770db20fdc138804d078d084663782111eed066e780802701da50840358ef51d4e1b9477e840f058654fc6d381b903560a9c15084e104ea374c73c84231abe1a3433a819a84ab095477f421b8a1e107471641f784be07dc3ab93b683ef097c32780430eaa1d7410d83db2cfa07dc34e86a107c1086e3aa825f040e0fba10bc6a101a20efa103c09b01321a840688ff483ef147406882030d3a08ba0bdc1f32f4105c620782bd003a018458f8b1d16520b5c814918481ab081c05484c9218e3d3406a801f081e1a1c77d8d29166e4c0c2c082c31c6e05ec0f4879f02e251540fb8411072d05c610d821709f205c210dc21705860fc425c806f08922faa10bc71b0bb627fc5208a451452103410b4207881e595ca9f41c783e60d7a0e1c3cf01d905d6b38818282bf1b2c56e4149848e3dca094c14902ea0542012c03b012e0092072c2cd09a9030630f861704b607ea04fcd631ab61b746b2409d8932011c14040759da6120200fc09d081e070c03a809f003e03b40e3809d081e177c06081990e2e03942e690e92dee1d0425d86f9091a59d49ce83b506d20a244f540c1803e03b4060806d0b96181424b9657038e081a060c01f081e0bd403ac01f01da02742078349018201d41eb40e5803e03b40e3809d012a1c5c30f815e80eb007c060840f01da026c03a40c181da01b424f85cb0c09027e00f80ed1a19) (ReplayFast.packedGroup 6 0x8c02c81390286000c0158087081e008c0f980c9007a059402081512c7e161c06d870b00a6178c39f8b6d0312582c0a481a280a7103c01185ac808304e40a180c9000600f437f802b010e103c01181f306261c44386830d1eda101c04981390286000c0158087081e008c0f98123018e033423986870b5a1cfc0898b6d0382504cb25960b01e209445d58054805704e40a180230006014c01584d3081e14fc04a801702460324063805b028a017437f91b90081017609c840f00b1016e0648139081e00f402cc76123c607ea029c023081e14fc00b81390286000c06480c700a600f40a5909d0101014e04a8017024605140ca817f0dfe2284020c10f124900ae09c8023040a103c0f980cd00560a5caaf93ed12c100ae29f802b09ea107427d8f5b065900ae04a82e50402390c70c8e0f1b8235340158e148047000c09c81430192103c2e985df004602d401e858b008212647eb84072a0e0c340c2818f2f5216c422c8073018e3f541fa40418272050c0648003004602d401e8745069e174c02085fd095209a423497a904520c3426a8150808304e40a180c90006008c05a803d081e01049c2805300e6021a029c01705b5010609c81430ba6000c01f84d322fe45dc0648023016a00f43a2840f0062033415e80a91772025426a960b0d820552011c0030272050c06485d3004600fc24c8041007a34d40a540418272050c2e98003004600fc24c917f0d0e0324063858b0082061c0418195002e017c029812903f60c6432d80c10e865e4c197823280a7010409c81430192008c0ca81870ba6180c001803f018e592c2ef90030ea22eac2ad83448083008c2e986030b1604e40a18003007e123c063964b0bbe0324020805306261d44b79815080a704e40a180030bbe031cb2580230ba600fc247858b0c06010424c80c9069a04a2020c5d3034607840b285b9010e1d440bf4023827203340a180c72c96103c01885df0006048c15e80a903da06142c580230082081480180870ec207ec7be85fd0b5e02c41f3805307e6464412d405380c2054c0d48007021e22c42b88bde8083000c09c8143019a0af4063964b081e07b40119385031e06440188123019202a41f283190082014c8ae815280a7162c2ef85d30a0a3d347ef8751092616e42ad85591f4a3f54335949b047d010637f8007021e0b1c2e281bf0fb621d42b9852a8047162c0c78191030a103c09c80310bce177c06385d30a322ee415c809500463afc04382ad04723df498781cd00ad00fe7cb95072aa1000e09c80cd007e179c01880030a0245dc01c81190236103cafe84070082425c0799240808304740f6813b27261202001c11b0042147c01f85df059a103c09c80310bce0474bd48119002a033415e81430192031c0019319008207b42c5813b027a06440298291047e159438f8725090208bc17081b70caa115402bc01d02a5014e2f384810bce3b8c00e84308083079c1d4919305260a6c19989eb067a159438f872506a608bc16081672472115c21c8d5b013e1b9c3708d68805700acb374003800604e40a180cd007e046c08e97a90a3e177c08d8bab0932005402093ff0272103c8bf8119023a008406480c70ba6110c34380530ea2180c21c8d5280a700c42ef82bd0ec234d432d85f704b619cc392823f09a20cfc14c84d900c2054c1ad8367000e15c4a778be929222f42001c139028600fc8bf840f002a03242e984731f2e541c040814d05ca10e46a48d511a8e000c861403f8272033401f873f00a607ea02ac40f098e10744508e0f254638fa029c40f02320624add4051893611d40278c36808f06dc77b403f8272103c066878f0b5a131c027803f008305a414b9340807f1d8437f812303ea228409e8b24807b5ec40a540398a02119c9cf95090536564a019c4ef021500c62e68322800301340008a3f000204ca017c5cd064628fc0038a2707060e041d283bd036a1d14238402985360a9c13f80cd295206e2000c0291d4e01340008e31058a113a000c051005e000477e80291d4e3bbc0838da70202374c0848d5f1c620abc9b9806b1dea00c40e992f1039500c604b93f1054e45dc066844709c100be0148ea71dde04046e98e31009a07cc079841c80530bbc0008efd00620b440178da7005239e40008efd01f603dc7778e311abe00cc21f829900023bf41808ef50cc23a3c01f805704561fec7d992fb1dc20c2c77f87271da2065c1818352806700042048efc80630a6c6e9402f805e357c01882d1005239e47688055043a399c11187fb0fe2106410682e51d160bcc10f8ee91bf614bc0ad40319c62000477e828f1d1e00a473c80311cce00e433282d105363f540198dd2807300bc6af80311cce00a473c8ef5007254fc0178d5f005239e40008efd08e60a6c6e9844b01fe12647774039aeb65c9a018c2d1043900be71880291cf20b4410e8e6700023bf41478e8f0536374c0178197006100ce77f82271cce08440bc40318b1e0d4a017ce671da2089c7da8e8b05e6087c1aa90031bf500a600082951df900060008eef014e0bd40008eef006200a46d3802f0066041c753843f007a3a3c348808d04760a4c40385d51cf100ce207846c805f00a46d380011dde00c43608dd3096e03ec0178d5f00a659a4747843f014d00be0ff803f04bd00a60008eef006208740534001805e)))) (q (q (ReplayFast.packedGroup 6 0x1e1c39f81fb000607cc0fa80150e461cfc8fc809502c6103c01495bb052a3cf47d0812c802b1cfc0fd87110e1a044415840038272050c0668003002e008c015800f0f0e1cfc0fd80150e261c44386840f019200e428f8021005e178c063803d006a0c5c6c182cd048e56ac160403d8e7e0704a0940398192031c20780390402021c0338284807300d423282792e2100d637f830727da105c51c8329087a23fc693891a805f00bc622830703ad00be9a0820100c6077a00ac00f0e7e07ec01587870046005c001840f002a4d0401e8050802b0254007873f00561e1c01180170272050c06480c7019a103c2e98015056a56ec2f1828b052a1de436b812d083a4a646c18bab1c5900562078dbb2ac9003e00a840f02720334007802b057a00d43c7401582720334207802b001e00e43c7400f800600bc09c802b0046050c207800f03e6179c0208075081e04e40a180c70006005c011802b005e07ec3a0800f03e601042f3804f008e120417882e30642005407a404f8272050c2078003004600ac017800f03da062c0f9858b03f61d0c2d485af22ce174c02386d925365eba023c1390286103c0668003002e008c015802f001e0cfc0f980410bce57f40b84041808e07b2007c13922ce01047ff92f1009e003c04a404fa5e2179c20782e9236e013c18f843b0901013e16a83528083103c3c7402f805604e406682bd081e1e3c02b802f03da0102017c02f009e103c183802b0f1e1c4c09c8143019a000c15e91b700aa0104207878f027217f4039816f0192039c16c808704d208b4a01868880ab00bc027840f00ae05bc18387130272050c06686ff0046005c15e80c90152462c3c5833d05761c6402a4057809e0d34017404f881e00ac017878f0e22024c09c81430ea2008c00b8003018e119418b804f0aaa15a42ad833100ae1df40d08d832eea0b349f884630cda0aea02bc017000600bc02787190ad21194207802b0e2604e40a180cd0ea21bfc01182bd015205ac141960b00ab1b040298055000e2a1ca138b2880ab2c745f490c1155a17146eb812f2435014e5e880071635013e0178139028603241738003005e0c5c01581390286008c02784650ea2032420785d303da0ad419d82d50549013e207802b0f1e04e406682bd008300e401ad17f004900be207802b0f1e179c32e802f0272050c3a88023002e000c01a8ee3090100d60638095019209e42f3840f02720d4c2c580351faa37dc72f801d009e03bc24d402f812a103c09c8143019a00ac3a88023002e000c06480c70ba619743c785e704f2007424d82d700820cfc1a9858b006a3f5402780531dee541c1f5802f03ce065c24e905102e1014e15e840f0a021414012404f812a174c94c8fa1023e0c945d582cd074e3bda020c0c7012a032413c81390ba605ac1e68fd525323e8408f977517563ddc77b40358c26187c245402b8272000c2398e931bfe000473590c3006a121444e40238272008c01581430ec23d3400193b124d211cc06682991d263c0c02080012186226c7d48805095901067368e710826226c7d48805052e3722015c023081e0ea41c340238752103c09c80170046050c06380cd0056010439f877b02be07ec14b85d31f7e380c20d81bb00420b02020c78f0a020a5c14c84cc8057103c09c801706fa033415e8143015200ac1638a3f00c201045f14047869a0c7a015c0cd081e050c0548061000e0df415e840f005628540d78007057a2c8c020c4e72d8d00ae1de8b3909ce037407c94c680470df40018139019a0af40a180a9081e02541d48041052e07b40f9802b05325a6c01191c50ea2582c26a8046808302a4020840f057a45fc09c803100720092020c37d057a103c7d6878f0e7e07ec37f8041093611d40118b7d186e02ecae385791b6e1704617854b0bd10106a2795ce807b3e849a1402582a6001c5f48bdf0f462f8a00bc017004a000c207842f086d009600b800322e5005e3a281390286032404a8017002a0b741bc4023893611d45298b7d186603640d496c6802f02d437f8003081e005c011802503da1094ae7849b029e11d45298b7d208a30d2012c023016a005c09c8143012a021c1a780030192031c207802524ce00f42aa858b008209a428794750f1d01063a2837707421e3a01ec745299605942d885ab04d200ac0cf819d026a3dca015c5fd03e500960b292ff278616347f48121026a4fcca5140238272050c04a8087016a1c2c38780032036005c1a7840f004601943c785e71efa033415e80568047406c04a840f03da008c66e84991f2d008e3c794e704de086a00bc745036a0e7a001c1390286032400180230bca005c04a81511fde58fc01280b5036a0392012c017004604e40a180c90006054404a82fd1fdd005e01180030272050c06480c7019a005c02082bf010e00941899167018200ac027814a804b021c06380c9057e009401e814b0182013eb4392350629009609c8031081e021c2f28123057a162c0f382ab028a45fc01c80252d7216c48b38f730dfe1c64027800702a5013ea778b1d021e17147264041881e01ca015c1e703b5005e0118003027203340a1805d06260c3491287130dfe048c06480c7081e00ac00b853f009e2284492402b8ba604e4207878f0eca1d0c08280c9007a031c04382c1083e039c11881db085601a2011c139081e) (q (ReplayFast.packedGroup 6 0x171c5f48079147e13cc2e687872c1200c40ee864f0d562f8c0cc845d09b6121c5b2886122a253b43f08aad0f9e014a006c0030002001c0058be117d201cc2e687872c1200c4a6487110d562f8c51f84db064d002e0018001000e2fa400587871e99002e0018001000e2f7ca778687147e13e477d941d084d0026001847305a202dc0be400180062c748ad8b2900022c1c0b78009150e0d1c1d48a15022e10a48778b1f2ebe20c45688b1b1646040c8f8400980022c1c001901f00a62c7403982df022e03a458c400180062c741c18a15022e52fc58d908f073a5c7c74f84f30dba0b4459081390001000e0048003038603b400780370f1a002caaf837125ea4214008806d0d3a1ae43ab800d03ca1a0c165866b29310036001878d038603b40058009006e003c97a9085081e0dc4052800c8023000c076878d0016002401b800f25ea42141b880a50386009c20781ab001b0fbc0c18e508007000c00a83cb0012103c9db80110136004c006840e8027000c00a83c107960044101833f0012103c2ef801f03d607a400b80a9013654fc06a83ef0766060c2e58f4d27620fec2cb900902ba122424a854f0aa6356c019831d0dfe0ce400980eb034e53fc25f82fe802f005400183cb005100460048003081e0beca5d40038012103c00196990022000c004801b081d00460018011001200842074011acae3d3400880d5245500460118003a54e0044036800900060a1c1e286b9003e080c00b8f4d051e0a24343827a8023002c008838f06b100a600493b7081d0046005801100da002420787450d72000c2e990bd00524d2409581ef0056066401683d5196e0daa016c003078a0cd2015c06d0006080c3598745081e024c160831703ee063c0c2819302820f1414683750b6209c433984528053002c03685d3217a0024001836d06ca0f54885800b00da1ae435984630012000c14686f90e2e2ef402581ee802301b4004800300da0024207809b07de00442ef801f02ba0c5c2a780328023026c036863307aa0a248048203092a1ae420780111f6e037c2559498802315742d880108047103c00481bc804354fc0de40138eaa16e2005c0090046070c0058021006e00a418b80128053009c066840f042606aa011c023004200a420795ff009900a6010840f00465eb4159840b0c2a0f42011c0230042103c01497bb205e1014a38802d02ea0d4423e402980460084207828f009a00b478182750479008e010840f2d32006e0de809b001b060c016400b8042103c172804d001600b4006826b08c25a62006c47b1d560acc130840b007602fc735400b881e009c0e1800b019a06ac01b82130799002e0e18027009a0b942078389001608841848617001a521417183dd003606e4af080d300ee0c3c2cb400d85ca002c11086150612003420595e10966095c74382eb1d090036bcc825509660bac1318d9a80170b94005800d008a01240dc979903621894171970d04c61312010c06d081e174c01080270ea6002400190090746093c2758cb7200d0086004806d000640240fc840f017a09246d640178ba6096c00b870d0ec5005e12d82451765003e1e480ec8007003c001801581da38da001c00f00060054b6980272739005600780050ba600540108017217a008c1e097808047003c2e98005002a008400b90bd0e8a024c00180230052034411b810c8053005435c86b3001e174c0028021002e42f4001802308c6081437f90770b2e431c3a2849f01520af41e283770196069c01d802d22463d340ae855301d63bcca7f84bf02a5008e18b8371078a07da010c1c30172085200bc003001e0054002834b23f6008400b80931a560962010c39502de05ac1324017800a47ec007834b0006005400b84a50d72024c2e985af0b6e1d541c8817f063e0b2402180212aa2428c2ab826d03de0e540f140218e4a06140c9867329760f1419d4017892a174c89183730f1a07a40ae83b907ee1544aa8875504a50056010800f8006005400b8023001e1d4c00280030ba60b4410b924f22625e8200bc0170047000c16894ba802f003c00180230006005400185d3001e1d4c00b8757000a024c1dc802b00523fd416897a103aa074c887402b877e00fc0f38e54802f000c00a8003002e00a616880d0802f000c0028093001e12543a983b90ba616e479381310375005616896d2801f000c16880cc800b003c00b8015000a000c2e980290eae1d4c007802b0762395c17c97b2801f0014007402b842e5b4a014c003019a001416840238bfa033a00ac0050052008c00a878e804700140118029800a00542f38480804701441c34005804200bc3aa80290046005400f80030ba64e74697802b0a323c9c0c18004805f00a4001939d00522c440118021002a000c24f8ef3094a127c00f85d300565a0c84e978d008606942a9826d099500ae00f82b7038900a601080030ba61d5c01387532da6081c1f78234804700840118757038602e475f402380421ae400f809500064e7424f84951de6008c0168d2f1a56060c1c980ad01321334265866f04e5008e00a81fc804309040014015a18e005200bd4bb0005005600a800f2da6000c066873f040e178c1b18b1702f5005600796d3019a000c06885e30e7e3fd424f820722ae5b4c0c1815703a602240c0400f85a2000e2078139019a005c011802b001e) (ReplayFast.packedGroup 5 0x38c88d844f071a32ea002c00300020bdc5b284c7163a17045f488a317a21d14440888720660024556807317721d342e8804b01220c4465d8239073a09342ee800500062c7400082f716ca06a426385c100e628fcb62951d0486050a004c00300020bdc5b28b1d098e15ec0ac905721964b744438a3f178640cc1fc8be5001209dc07180b327f2048c389973300fe555a004c003147e06cc06e834117c500060018001000e28fc006800b00222f7c0048b7717c500260018001000e0044009800d02e6021451f84fd17be003c5b2800b0ed6177c2f380731ab614045f0800900a600749be8be50e2655c40a3813e8013444489685fd05860022009c00317be13e451f401180060004003800f16ca002c3b5801300060004003801100161dac0078b650bce01cc029801d0e72000c0038503082a28fc7a980f325be1b0436786d509962f8403c91f30582116c2d985c709e6232c0b6807c8023000c000800700161dac0078b65002206b40098bd08023000c0008007147e2f8c273800b0ed6003c5b2800d0bce00445f085050026014c00e85c3119640cc7b48015002e1bfc3898dd717c9005e0018139000e42740fd8be51a7a11e200ac00305860b4475140138006001c2f381d922ea2f0a008c003001600040038be30d8e003c5b28a3f0b8e117426e8df5225a2f42007c0030002001c51f800d02e6002c0e481a903da003c5ef950d17c61fa4a35400f800605cc51f842300de021434394ef1a9d00360018001000e2ab400680030002002c0038a3f002245fc0f38b65001e1dac039801317c6074416d82768027000c03981368023000c000800717c2004c007858b00222f8c00a8b6503ce058c1f6401580060004003800f17c200445f185c7001600540298bb917ca144ca6c401580060004003800f17c200445f1801300e6503c23b8131214a0a842674011800600042e3800b0ed6001c51f845d0d8e0042009c003001e002c3b58001000e28fc281850517c62f8422e86c70b8e00466fa801116ca074407182768023000c000800b0b8e079c0b190b706ba014a007c00b0ed6099c000400d800600040038a3f17be13e4006868729de3bb2006c0030002001c55680030002001c51f8bdf09f2162c005876b001a2f842808be3004a0e2c12582c30e6617f41f1400d80061a1c000800729de3bec000800b0ed6179c2fe80190006000400394ef00161c6c5ef858b17ca4a4c4398bc28017000c0008007001a2f7c0058be117d201e451f800f17ca582401886ff0d5613b2007c0030002001c5f4806500060004003800d0d0e53bc21c80851ab900360018001000e00345e1800b17c2))) (q (ReplayFast.packedGroup 4 0x41ac0018001098e15ec002800700122ca4005805307023cb485d85ed164a16fc590800d163e427437f871b2a810036001800109ea131a005c003000a001c0048b2900020e74005800d00c207c4be8400d80063b6a005c003073a0014003800916520004263807300160184093847505a60d3488591ab2bb609c40f981412071002e0018005000e002c00084c7177a4f5c8ba8a1501ae2c8c0518b1880170e740718003000a001c58c8009165244b403083830002002c0f983431c49002e001912d00c20014003800916520004263833f039e1bfc0b04009800600140038001098e0024543800b00c21c8c006927d28ea1b04591853b1429003600183ab0012000400581f100c20014029837f1c51002e0018001098e001400383af00122a1caf28b2309c64b9c448883b1c56169cadc816f0e460d1c0398a15015e50c413e90608013000c0008005000e131c0398579001212f450a8117164657ac44288891116218c42788a92b7201943608b2524b62c7c03d8b190686335a004c003000a001c39f8001098e0184a7e94c116461b042608a14800b000c002873f163a000417b84c70b822d9439194fd17c6344c51f400580060024556800105ee2d942638be9163a22044438f690af217044518bd10e8a00145f290a717860d341699135073a) (q (ReplayFast.packedGroup 1 0x2c029962900060014003800d0016014c0048b290002131c79694d3164a2ee423a400d800a001c5438347000600140038a8700122ca400580530702) (ReplayFast.packedGroup 0 0x6001400380091652)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38810 : (runProg 6 (evenMask 217) (s38810,get4 s38810 0) p38810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h72 h78 h84 h87 h91 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4736 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,(R (R Z5407 u20 20) u84 84),Z1778,Z1778⟩,⟨Z2483,Z7280,Z2483,Z2483⟩⟩,⟨⟨(R Z189 u72 72),Z3735,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1144,(R Z4884 u72 72),Z1144,Z1144⟩,⟨Z1964,Z5768,Z1964,Z1964⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7569 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z363,Z4080,Z363,Z363⟩,⟨(R Z1333 u30 30),Z5042,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2077,(R Z6400 u64 64),Z2077,Z2077⟩,⟨(R u60 Z2949 60),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4348,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1576,Z5239,Z1576,Z1576⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6933,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R (R Z4760 u72 72) u78 78),Z934,Z934⟩,⟨Z1833,Z5598,Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),Z4931,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1986,Z5964,Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R (R Z7653 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,(R Z4156 u78 78),Z455,Z455⟩,⟨(R u91 Z1387 91),(R (R (R Z5080 u20 20) u78 78) u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2155,(R (R Z6584 u30 30) u94 94),Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z7847 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z615,Z4451,Z615,Z615⟩,⟨(R u91 Z1611 91),Z5278,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2313 109),(R (R Z7002 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1070 87),(R (R (R Z4790 u20 20) u72 72) u84 84),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R Z7378 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R u56 Z1216 56),Z4960,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2022,(R Z6108 u16 16),Z2022,Z2022⟩,⟨Z2787,(R (R Z7697 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z499,Z4221,Z499,Z499⟩,⟨Z1425,(R Z5148 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2216 43),(R Z6730 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4550,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1657,(R (R Z5341 u20 20) u84 84),Z1657,Z1657⟩,⟨(R u45 Z2333 45),(R Z7062 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3679,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R Z4850 u72 72),Z1108,Z1108⟩,⟨(R u45 Z1899 45),Z5719,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),(R (R Z7454 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4000 u72 72),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u91 Z1296 91),Z5011,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2056,(R Z6266 u16 16),Z2056,Z2056⟩,⟨(R u56 Z2846 56),(R (R Z7772 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4270 u20 20) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1491 u30 30),(R (R Z5195 u20 20) u84 84),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2236 107),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z775,Z4604,Z775,Z775⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5374 u20 20) u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7182 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u20 20),(R Z4742 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨(R u49 Z2490 49),(R Z7293 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3760,Z194,Z194⟩,⟨(R u87 Z1175 87),(R Z4911 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1969,Z5782,Z1969,Z1969⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7598 u30 30) u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,⟨Z1341,(R Z5062 u78 78),Z1341,Z1341⟩,⟨(R Z2097 u72 72),Z6432,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u60 Z2962 60),Z7805,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z594,Z4428,Z594,Z594⟩,⟨(R (R Z1594 u23 23) u27 27),Z5258,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u107 Z2273 107),(R Z6958 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R (R Z4768 u20 20) u72 72) u84 84),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1850,Z5602,Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u87 Z1191 87),(R (R Z4939 u20 20) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1990,Z6016,Z1990,Z1990⟩,⟨Z2731,(R (R Z7658 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z469,(R Z4170 u78 78),Z469,Z469⟩,⟨(R u91 Z1393 91),(R (R (R Z5087 u20 20) u78 78) u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2177,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2177,Z2177⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4467,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5298,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2320 109),(R (R Z7006 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1077,Z1077⟩,⟨Z1880,Z5637,Z1880,Z1880⟩,⟨(R u113 Z2550 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u87 Z1229 87),Z4981,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2043,Z6140,Z2043,Z2043⟩,⟨(R Z2813 u23 23),(R (R (R Z7704 u30 30) u64 64) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z506 u78 78),Z4232,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1434 u20 20) u27 27),(R Z5152 u78 78),(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u43 Z2223 43),(R Z6766 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨Z1661,(R (R Z5345 u20 20) u84 84),Z1661,Z1661⟩,⟨(R u109 Z2356 109),(R Z7081 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3413⟩⟩,⟨⟨⟨Z139,Z3684,Z139,Z139⟩,⟨Z1122,(R Z4858 u72 72),Z1122,Z1122⟩,⟨(R u109 Z1924 109),Z5732,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,(R Z4012 u72 72),Z341,Z341⟩,⟨Z1310,Z5015,Z1310,Z1310⟩,⟨Z2060,(R Z6286 u16 16),Z2060,Z2060⟩,⟨(R u56 Z2853 56),(R (R Z7778 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4276 u20 20) u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1506,(R (R Z5200 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z6878,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z813,Z4632,Z813,Z813⟩,⟨Z1742,(R (R Z5381 u20 20) u84 84),Z1742,Z1742⟩,⟨(R Z2456 u64 64),(R Z7214 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z4750 u72 72),Z908,Z908⟩,⟨(R u43 Z1793 43),Z5456,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2505 49),(R Z7304 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3764,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1179 87),(R (R Z4921 u20 20) u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1975,Z5802,Z1975,Z1975⟩,⟨(R u49 Z2694 49),(R (R Z7603 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4124 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1348,(R Z5067 u78 78),Z1348,Z1348⟩,⟨(R (R Z2101 u72 72) u120 120),(R (R Z6460 u30 30) u94 94),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u126 Z2990 126),(R Z7822 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z603,Z4432,Z603,Z603⟩,⟨Z1601,Z5262,Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R Z6970 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z981 87),(R Z4775 u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1859,Z5609,Z1859,Z1859⟩,⟨(R u113 Z2521 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,⟨(R u87 Z1195 87),(R (R Z4944 u20 20) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1994,Z6048,Z1994,Z1994⟩,⟨(R Z2759 u62 62),Z7673,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z475,(R (R Z4190 u20 20) u84 84),Z475,Z475⟩,⟨(R u91 Z1401 91),(R Z5117 u78 78),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2202,Z6640,Z2202,Z2202⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u109 Z657 109),Z4518,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R (R Z5316 u20 20) u84 84),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z7021 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨Z1095,(R Z4827 u72 72),Z1095,Z1095⟩,⟨Z1885,Z5708,Z1885,Z1885⟩,⟨(R u113 Z2554 113),Z7411,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3885,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1280 u27 27),Z4985,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2048,(R Z6168 u64 64),Z2048,Z2048⟩,⟨Z2830,(R (R Z7737 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z510 u78 78),Z4250,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1451,(R Z5171 u78 78),Z1451,Z1451⟩,⟨(R u107 Z2227 107),(R Z6775 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z3185 126)⟩,⟨⟨(R Z749 u16 16),Z4568,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1671,(R (R Z5363 u20 20) u84 84),Z1671,Z1671⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7139 u30 30) u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3436⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3707,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1128,(R Z4863 u72 72),Z1128,Z1128⟩,⟨Z1939,Z5746,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z7485 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4046 u72 72),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1317,Z5023,Z1317,Z1317⟩,⟨Z2064,(R (R Z6316 u30 30) u94 94),Z2064,Z2064⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7784 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4292 u20 20) u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1513 u94 94),(R (R Z5207 u20 20) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2244 43),Z6911,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z826 u78 78),Z4675,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1768,(R (R Z5389 u20 20) u84 84),Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7239 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z930 u84 84),(R (R Z4755 u72 72) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1819 107),Z5476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z7326 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1183 87),Z4927,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1982,Z5831,Z1982,Z1982⟩,⟨(R u113 Z2712 113),(R (R Z7634 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4140 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u94 94),(R (R (R Z5075 u20 20) u78 78) u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6536 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7837,Z2999,Z2999⟩⟩,⟨⟨Z611,Z4442,Z611,Z611⟩,⟨(R u87 Z1606 87),Z5269,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2309 45),(R Z6981 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1064 u23 23),(R (R (R Z4784 u20 20) u72 72) u84 84),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1864,Z5616,Z1864,Z1864⟩,⟨(R u49 Z2525 49),(R Z7372 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨(R u87 Z1199 87),(R (R Z4951 u20 20) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2017,Z6076,Z2017,Z2017⟩,⟨(R u126 Z2777 126),Z7679,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z480,Z4210,Z480,Z480⟩,⟨(R u91 Z1410 91),(R Z5141 u78 78),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2206,Z6684,Z2206,Z2206⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z664 109),Z4530,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5320 u20 20) u84 84),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),(R Z7054 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z4831 u72 72),Z1101,Z1101⟩,⟨Z1889,Z5712,Z1889,Z1889⟩,⟨(R u113 Z2558 113),Z7430,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z302,(R Z3982 u72 72),Z302,Z302⟩,⟨Z1286,Z5004,Z1286,Z1286⟩,⟨(R u56 Z2052 56),(R Z6236 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2834 u120 120),Z7744,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4261 u20 20) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1480,(R Z5178 u78 78),Z1480,Z1480⟩,⟨(R u107 Z2232 107),(R (R Z6848 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3196 126)⟩,⟨⟨Z758,Z4588,Z758,Z758⟩,⟨(R Z1675 u94 94),(R (R Z5367 u20 20) u84 84),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7166 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3452⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3715,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1137,(R Z4875 u72 72),Z1137,Z1137⟩,⟨Z1955,Z5760,Z1955,Z1955⟩,⟨Z2628,(R (R Z7535 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z356,(R (R Z4060 u20 20) u84 84),Z356,Z356⟩,⟨Z1327,Z5035,Z1327,Z1327⟩,⟨(R u56 Z2068 56),(R (R Z6368 u30 30) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2928 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4312 u20 20) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1517 u94 94),Z5217,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6927 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R (R Z5397 u20 20) u84 84),Z1772,Z1772⟩,⟨Z2479,(R (R Z7259 u30 30) u94 94),Z2479,Z2479⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,(R (R Z5411 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2484,(R Z7282 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3756,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1145 u94 94),(R Z4888 u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1965,Z5769,Z1965,Z1965⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7574,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z365,Z4082,Z365,Z365⟩,⟨Z1335,Z5046,Z1335,Z1335⟩,⟨Z2080,(R (R Z6414 u30 30) u94 94),Z2080,Z2080⟩,⟨(R u60 Z2950 60),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4368,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1582,Z5241,Z1582,Z1582⟩,⟨(R u107 Z2269 107),Z6934,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z4761 u72 72) u78 78),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1837,Z5599,Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1188 87),Z4932,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1987,(R (R Z5996 u30 30) u94 94),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R (R Z7654 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,(R Z4160 u78 78),Z459,Z459⟩,⟨(R u91 Z1388 91),(R (R (R Z5081 u20 20) u78 78) u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2173,(R (R Z6586 u30 30) u94 94),Z2173,Z2173⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z616,Z4452,Z616,Z616⟩,⟨(R u87 Z1612 87),Z5279,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2315 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1071 87),(R (R (R Z4791 u20 20) u72 72) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1875,Z5631,Z1875,Z1875⟩,⟨(R u49 Z2531 49),(R Z7384 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3868,Z272,Z272⟩,⟨(R u56 Z1217 56),Z4961,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2032,Z6120,Z2032,Z2032⟩,⟨(R u56 Z2789 56),(R (R Z7699 u30 30) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z500,Z4224,Z500,Z500⟩,⟨(R u60 Z1426 60),(R Z5149 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2218 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4551,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1658,(R (R Z5342 u20 20) u84 84),Z1658,Z1658⟩,⟨(R u45 Z2334 45),(R Z7063 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,(R Z4851 u72 72),Z1111,Z1111⟩,⟨(R u45 Z1905 45),Z5724,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2588 49),(R (R Z7455 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4006 u72 72),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1305,Z5012,Z1305,Z1305⟩,⟨(R u56 Z2057 56),(R Z6268 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2847 56),(R (R Z7774 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4272 u20 20) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1492,(R (R Z5197 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u107 Z2237 107),Z6874,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z776,Z4618,Z776,Z776⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5375 u20 20) u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7185 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z905 u20 20),(R Z4743 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1784,Z5436,Z1784,Z1784⟩,⟨(R u49 Z2491 49),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1176 87),(R Z4913 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1970,Z5789,Z1970,Z1970⟩,⟨Z2681,(R (R Z7599 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z374 u16 16),Z4100,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1342,(R Z5063 u78 78),Z1342,Z1342⟩,⟨(R (R Z2098 u72 72) u120 120),Z6436,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u126 Z2978 126),(R Z7811 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z597,Z4429,Z597,Z597⟩,⟨(R (R Z1598 u23 23) u27 27),Z5259,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u107 Z2275 107),Z6959,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4771 u72 72),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1853,Z5603,Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z249,Z3830,Z249,Z249⟩,⟨(R u87 Z1192 87),(R (R Z4941 u20 20) u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1991,Z6024,Z1991,Z1991⟩,⟨Z2734,(R (R (R Z7659 u30 30) u64 64) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z470,(R Z4172 u78 78),Z470,Z470⟩,⟨(R u91 Z1394 91),(R Z5089 u78 78),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2178,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2178,Z2178⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u45 Z627 45),Z4468,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5302,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2321 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z4798 u20 20) u72 72) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1882,Z5638,Z1882,Z1882⟩,⟨(R u113 Z2551 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3882,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4982,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2044,Z6148,Z2044,Z2044⟩,⟨Z2827,(R (R Z7733 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z507 u78 78),Z4234,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1440 91),(R Z5156 u78 78),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u43 Z2224 43),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z746 u16 16),Z4558,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1668,(R (R Z5346 u20 20) u84 84),Z1668,Z1668⟩,⟨(R u109 Z2357 109),(R Z7094 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3432⟩⟩,⟨⟨⟨Z141,Z3686,Z141,Z141⟩,⟨Z1124,(R Z4859 u72 72),Z1124,Z1124⟩,⟨(R u109 Z1925 109),Z5737,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4016 u72 72),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1311,Z5020,Z1311,Z1311⟩,⟨(R u56 Z2061 56),(R (R Z6292 u16 16) u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2856 56),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4280 u20 20) u84 84),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1507,(R (R Z5201 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R Z6885 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3211⟩,⟨⟨Z822,Z4648,Z822,Z822⟩,⟨Z1754,(R (R Z5383 u20 20) u84 84),Z1754,Z1754⟩,⟨(R Z2457 u16 16),(R (R Z7218 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4751 u72 72) u78 78),Z926,Z926⟩,⟨(R u43 Z1801 43),Z5458,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2506 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3769,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1180 87),Z4922,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1976,Z5806,Z1976,Z1976⟩,⟨(R u49 Z2699 49),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4126 u20 20) u78 78) u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1349,(R Z5068 u78 78),Z1349,Z1349⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6464,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2991 126),(R Z7826 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z604,Z4436,Z604,Z604⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5263,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2301 45),(R (R Z6973 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z982 91),(R Z4776 u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1861,Z5610,Z1861,Z1861⟩,⟨Z2522,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z261,Z3858,Z261,Z261⟩,⟨(R u87 Z1196 87),(R (R Z4945 u20 20) u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1995,Z6052,Z1995,Z1995⟩,⟨(R u126 Z2768 126),Z7674,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z476,(R (R Z4191 u20 20) u84 84),Z476,Z476⟩,⟨(R u91 Z1407 91),(R Z5122 u78 78),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2203,Z6660,Z2203,Z2203⟩,Z3105⟩,⟨⟨(R u109 Z659 109),Z4520,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,(R (R Z5317 u20 20) u84 84),Z1630,Z1630⟩,⟨(R u109 Z2325 109),(R Z7026 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,(R Z4828 u72 72),Z1096,Z1096⟩,⟨Z1886,Z5709,Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1281 91),Z4990,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2049,(R Z6170 u16 16),Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R (R Z7739 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z511 u78 78),Z4252,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5172 u78 78),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2228 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3186 126)⟩,⟨⟨Z752,Z4570,Z752,Z752⟩,⟨(R Z1672 u94 94),(R (R Z5364 u20 20) u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7141 u30 30) u94 94),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3708,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1131,(R Z4867 u72 72),Z1131,Z1131⟩,⟨Z1943,Z5753,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4048 u72 72),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1321,Z5028,Z1321,Z1321⟩,⟨(R u56 Z2065 56),Z6320,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R Z7786 u30 30) u64 64) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z565,(R (R Z4296 u20 20) u84 84),Z565,Z565⟩,⟨(R Z1514 u94 94),Z5209,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4676,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1769,(R (R Z5391 u20 20) u84 84),Z1769,Z1769⟩,⟨Z2476,(R (R Z7248 u30 30) u94 94),Z2476,Z2476⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z931 u84 84),(R (R Z4757 u72 72) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1827 107),Z5489,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1184 87),Z4928,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1983,Z5838,Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R (R Z7643 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4146 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1356 u94 94),(R (R (R Z5077 u20 20) u78 78) u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6572 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7841 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z612,Z4448,Z612,Z612⟩,⟨Z1608,Z5270,Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R (R Z6983 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z4786 u20 20) u72 72) u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1867,Z5618,Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R Z7374 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨(R u87 Z1200 87),Z4953,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2018,Z6084,Z2018,Z2018⟩,⟨(R u126 Z2778 126),(R Z7681 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z488,Z4216,Z488,Z488⟩,⟨(R u91 Z1411 91),(R Z5142 u78 78),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2212 43),Z6696,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z665 u78 78),Z4532,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5321 u20 20) u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2329,(R Z7056 u16 16),Z2329,Z2329⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z4833 u72 72),Z1102,Z1102⟩,⟨Z1890,Z5716,Z1890,Z1890⟩,⟨Z2574,(R (R Z7435 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z305,(R (R (R Z3986 u20 20) u72 72) u84 84),Z305,Z305⟩,⟨Z1287,Z5005,Z1287,Z1287⟩,⟨Z2053,(R Z6240 u16 16),Z2053,Z2053⟩,⟨(R u56 Z2841 56),(R Z7747 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4263 u20 20) u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1481,(R Z5182 u78 78),Z1481,Z1481⟩,⟨(R u107 Z2233 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3198 126)⟩,⟨⟨Z772,Z4592,Z772,Z772⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5368 u20 20) u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7178 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3454⟩⟩,⟨⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z1140,(R Z4876 u72 72),Z1140,Z1140⟩,⟨Z1956,Z5761,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z357,Z4070,Z357,Z357⟩,⟨(R Z1328 u30 30),Z5036,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u56 Z2069 56),Z6380,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2937 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4317,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,Z5236,Z1518,Z1518⟩,⟨(R u43 Z2249 43),(R Z6929 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4733 u72 72) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R (R Z5398 u20 20) u84 84),Z1774,Z1774⟩,⟨Z2480,(R (R Z7261 u30 30) u94 94),Z2480,Z2480⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4740 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,Z5432,Z1780,Z1780⟩,⟨Z2485,(R Z7286 u64 64),Z2485,Z2485⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3758,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1146 u94 94),(R Z4897 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1966,Z5773,Z1966,Z1966⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7579 u30 30) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z366,Z4084,Z366,Z366⟩,⟨Z1336,Z5050,Z1336,Z1336⟩,⟨Z2086,(R (R Z6416 u30 30) u94 94),Z2086,Z2086⟩,⟨(R u60 Z2960 60),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z592,Z4425,Z592,Z592⟩,⟨Z1588,Z5242,Z1588,Z1588⟩,⟨(R u107 Z2270 107),(R (R Z6937 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z4763 u72 72) u78 78),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1841,Z5600,Z1841,Z1841⟩,⟨(R u113 Z2515 113),(R Z7354 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1189 87),Z4936,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1988,Z6000,Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R (R Z7655 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z465,(R Z4166 u78 78),Z465,Z465⟩,⟨(R u91 Z1390 91),(R (R (R Z5082 u20 20) u78 78) u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2175,(R (R Z6588 u30 30) u94 94),Z2175,Z2175⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z617,Z4465,Z617,Z617⟩,⟨(R u87 Z1613 87),Z5284,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2316 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1072 87),(R (R (R Z4792 u20 20) u72 72) u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1876,Z5632,Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z273,Z3875,Z273,Z273⟩,⟨(R u56 Z1221 56),Z4965,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2034,Z6124,Z2034,Z2034⟩,⟨(R u56 Z2792 56),(R (R Z7701 u30 30) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z501,Z4229,Z501,Z501⟩,⟨(R u60 Z1429 60),(R Z5150 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2221 43),(R (R Z6755 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z696 u30 30),Z4552,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1659,(R (R Z5343 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u45 Z2336 45),(R Z7064 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R Z4852 u72 72),Z1114,Z1114⟩,⟨Z1913,Z5725,Z1913,Z1913⟩,⟨(R u113 Z2602 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4008 u72 72),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1307,Z5013,Z1307,Z1307⟩,⟨Z2058,(R Z6280 u16 16),Z2058,Z2058⟩,⟨(R u56 Z2850 56),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4274 u20 20) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,(R (R Z5198 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u107 Z2238 107),Z6875,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z809,Z4620,Z809,Z809⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5376 u20 20) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7187 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u20 20),(R Z4744 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u43 Z1789 43),Z5438,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2492 49),(R Z7300 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1177 87),(R Z4915 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1972,Z5791,Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R (R Z7600 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4104,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,(R Z5065 u78 78),Z1343,Z1343⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6448 u64 64),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u126 Z2979 126),(R Z7816 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z599,Z4430,Z599,Z599⟩,⟨(R u91 Z1599 91),Z5260,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2277 107),(R (R Z6962 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4773 u72 72),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1856,Z5607,Z1856,Z1856⟩,⟨(R u113 Z2519 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3831,Z255,Z255⟩,⟨(R u87 Z1193 87),(R (R Z4942 u20 20) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1992,Z6032,Z1992,Z1992⟩,⟨(R u56 Z2738 56),Z7661,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z471,(R Z4188 u78 78),Z471,Z471⟩,⟨(R u91 Z1395 91),(R Z5091 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2197,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2197,Z2197⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u45 Z628 45),Z4514,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u91 Z1617 91),Z5306,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2322 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1083 87),(R Z4802 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1883,Z5642,Z1883,Z1883⟩,⟨(R u113 Z2552 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3883,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1254,Z4983,Z1254,Z1254⟩,⟨Z2046,Z6152,Z2046,Z2046⟩,⟨(R u87 Z2828 87),(R (R Z7735 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z508 u78 78),Z4236,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1442 91),(R Z5157 u78 78),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2225 43),(R Z6773 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z747 u16 16),Z4560,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1669,(R (R Z5347 u20 20) u84 84),Z1669,Z1669⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7109 u30 30) u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3433⟩⟩,⟨⟨⟨Z148,Z3688,Z148,Z148⟩,⟨Z1125,(R Z4860 u72 72),Z1125,Z1125⟩,⟨(R u109 Z1930 109),Z5738,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R Z7473 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4020 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1315,Z5021,Z1315,Z1315⟩,⟨Z2062,Z6304,Z2062,Z2062⟩,⟨(R u56 Z2859 56),(R (R Z7782 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4284 u20 20) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,(R (R Z5202 u20 20) u84 84),Z1509,Z1509⟩,⟨Z2242,(R Z6901 u16 16),Z2242,Z2242⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4656,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1755,(R (R Z5384 u20 20) u84 84),Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7229 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R (R (R (R Z4752 u20 20) u72 72) u78 78) u84 84),Z927,Z927⟩,⟨(R u107 Z1815 107),Z5459,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R Z7314 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1181 87),Z4924,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1979,Z5810,Z1979,Z1979⟩,⟨(R u49 Z2700 49),(R Z7622 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z406,(R (R (R Z4128 u20 20) u78 78) u84 84),Z406,Z406⟩,⟨Z1353,(R Z5072 u78 78),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6484,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2992,Z7833,Z2992,Z2992⟩⟩,⟨⟨Z605,Z4438,Z605,Z605⟩,⟨(R u91 Z1604 91),Z5267,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2306 45),Z6976,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R Z4777 u72 72),Z1042,Z1042⟩,⟨Z1862,Z5611,Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,Z3859,Z262,Z262⟩,⟨(R u87 Z1197 87),(R (R Z4946 u20 20) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1996,(R (R Z6066 u30 30) u94 94),Z1996,Z1996⟩,⟨(R u126 Z2769 126),Z7675,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z477,(R (R Z4192 u20 20) u84 84),Z477,Z477⟩,⟨(R u91 Z1408 91),(R Z5138 u78 78),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2204,Z6676,Z2204,Z2204⟩,(R u45 Z3117 45)⟩,⟨⟨(R u109 Z660 109),Z4522,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5318 u20 20) u84 84),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2326 109),(R Z7030 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,(R Z4829 u72 72),Z1098,Z1098⟩,⟨Z1887,Z5710,Z1887,Z1887⟩,⟨(R u113 Z2556 113),Z7419,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z3976 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u91 Z1283 91),Z5002,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2050,Z6216,Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z512,(R (R Z4254 u20 20) u84 84),Z512,Z512⟩,⟨Z1466,(R Z5173 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2229 107),(R (R Z6820 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 Z3189 126)⟩,⟨⟨Z753,Z4572,Z753,Z753⟩,⟨(R Z1673 u94 94),(R (R Z5365 u20 20) u84 84),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2382,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2382,Z2382⟩,Z3439⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3710,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1133,(R Z4868 u72 72),Z1133,Z1133⟩,⟨Z1947,Z5754,Z1947,Z1947⟩,⟨(R u113 Z2617 113),Z7508,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4052 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1322,Z5029,Z1322,Z1322⟩,⟨(R u56 Z2066 56),Z6352,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7787 u30 30) u94 94),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4309 u20 20) u84 84),Z573,Z573⟩,⟨(R Z1515 u94 94),Z5214,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2246 43),(R Z6925 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3237⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4692,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1770,(R (R Z5392 u20 20) u84 84),Z1770,Z1770⟩,⟨Z2477,Z7254,Z2477,Z2477⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3569,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z932 u84 84),(R (R Z4758 u72 72) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1828 107),Z5498,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R Z7335 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),Z4929,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1984,Z5856,Z1984,Z1984⟩,⟨(R u113 Z2714 113),Z7644,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4148 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1358 u94 94),(R (R (R Z5078 u20 20) u78 78) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6576 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7842 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z613,Z4449,Z613,Z613⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5271,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2311 45),(R (R Z6992 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1067,Z1067⟩,⟨Z1869,Z5619,Z1869,Z1869⟩,⟨(R u49 Z2528 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨Z1201,Z4955,Z1201,Z1201⟩,⟨Z2020,Z6092,Z2020,Z2020⟩,⟨(R u126 Z2780 126),Z7682,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z489,Z4218,Z489,Z489⟩,⟨(R u91 Z1412 91),(R Z5143 u78 78),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2213 43),(R Z6708 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4536,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5322 u20 20) u84 84),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R Z4837 u72 72),Z1105,Z1105⟩,⟨(R u45 Z1892 45),Z5717,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,(R (R Z7444 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z309,(R (R (R Z3988 u20 20) u72 72) u84 84),Z309,Z309⟩,⟨(R u91 Z1292 91),Z5006,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2054,(R Z6244 u16 16),Z2054,Z2054⟩,⟨(R u56 Z2843 56),(R (R Z7770 u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4264 u20 20) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1489 u30 30),(R Z5186 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z6851 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z773,Z4601,Z773,Z773⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5372 u20 20) u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3455⟩⟩,⟨⟨⟨Z182,Z3719,Z182,Z182⟩,⟨(R Z1142 u94 94),(R Z4878 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1959,Z5763,Z1959,Z1959⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7551 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z359,Z4072,Z359,Z359⟩,⟨(R Z1330 u30 30),Z5037,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2071,Z6384,Z2071,Z2071⟩,⟨Z2942,(R (R Z7791 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z588 u16 16),Z4319,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,Z5237,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6930 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4734 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,(R (R Z5402 u20 20) u84 84),Z1775,Z1775⟩,⟨Z2481,(R (R Z7263 u30 30) u94 94),Z2481,Z2481⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R Z4741 u72 72),Z883,Z883⟩,⟨Z1781,Z5434,Z1781,Z1781⟩,⟨Z2486,(R Z7291 u64 64),Z2486,Z2486⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3759,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1147 u94 94),(R (R (R Z4905 u20 20) u78 78) u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1967,Z5778,Z1967,Z1967⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7588 u30 30) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z369,Z4088,Z369,Z369⟩,⟨Z1337,(R (R (R Z5057 u20 20) u78 78) u84 84),Z1337,Z1337⟩,⟨(R Z2096 u120 120),Z6428,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 Z2961 60),Z7803,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z593,Z4426,Z593,Z593⟩,⟨(R (R Z1593 u23 23) u27 27),Z5246,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u107 Z2272 107),Z6942,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4767 u72 72) u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1849,Z5601,Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1190 87),(R (R Z4937 u20 20) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1989,Z6008,Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z466,(R Z4168 u78 78),Z466,Z466⟩,⟨(R u91 Z1391 91),(R (R (R Z5083 u20 20) u78 78) u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2176,(R (R Z6592 u30 30) u94 94),Z2176,Z2176⟩,(R u60 Z3067 60)⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨Z1614,Z5291,Z1614,Z1614⟩,⟨(R u109 Z2317 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1076,Z1076⟩,⟨Z1879,Z5633,Z1879,Z1879⟩,⟨(R u113 Z2549 113),(R Z7389 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨(R (R Z1222 u20 20) u23 23),Z4980,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2038,(R (R Z6136 u30 30) u94 94),Z2038,Z2038⟩,⟨(R u56 Z2795 56),(R (R Z7703 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z505,Z4231,Z505,Z505⟩,⟨(R u60 Z1432 60),(R Z5151 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2222 43),(R Z6764 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4554,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1660,(R (R Z5344 u20 20) u84 84),Z1660,Z1660⟩,⟨(R u45 Z2338 45),(R Z7065 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1116 u30 30),(R Z4854 u72 72),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u109 Z1918 109),Z5727,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4010 u72 72),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1309,Z5014,Z1309,Z1309⟩,⟨(R u56 Z2059 56),(R Z6284 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2852 56),(R (R Z7777 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4275 u20 20) u84 84),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1504,(R (R Z5199 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u107 Z2239 107),(R Z6877 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z810,Z4628,Z810,Z810⟩,⟨Z1731,(R (R Z5377 u20 20) u84 84),Z1731,Z1731⟩,⟨Z2435,(R (R Z7193 u30 30) u94 94),Z2435,Z2435⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),(R Z4746 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u43 Z1792 43),Z5442,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2495 49),(R Z7301 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1178 87),(R Z4916 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1973,Z5801,Z1973,Z1973⟩,⟨(R u49 Z2688 49),(R (R Z7601 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4120,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1347,(R Z5066 u78 78),Z1347,Z1347⟩,⟨(R (R Z2100 u72 72) u120 120),(R (R Z6458 u30 30) u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u126 Z2989 126),Z7818,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z602,Z4431,Z602,Z602⟩,⟨(R u87 Z1600 87),Z5261,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2299 45),Z6967,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4774 u72 72),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1858,Z5608,Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z256,Z3835,Z256,Z256⟩,⟨(R u87 Z1194 87),(R (R Z4943 u20 20) u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1993,Z6036,Z1993,Z1993⟩,⟨(R u56 Z2750 56),Z7663,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z472,(R (R Z4189 u20 20) u84 84),Z472,Z472⟩,⟨(R u91 Z1399 91),(R Z5094 u78 78),(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨Z2201,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2201,Z2201⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u45 Z634 45),Z4516,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1618 87),(R (R Z5314 u20 20) u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2323 109),Z7017,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372⟩⟩,⟨⟨⟨Z87,Z3654,Z87,Z87⟩,⟨Z1093,(R Z4806 u72 72),Z1093,Z1093⟩,⟨Z1884,Z5646,Z1884,Z1884⟩,⟨(R u113 Z2553 113),Z7398,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3884,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1278 u27 27),Z4984,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2047,Z6156,Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R (R Z7736 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z509,Z4249,Z509,Z509⟩,⟨(R u91 Z1445 91),(R Z5159 u78 78),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2226 107),(R Z6774 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z748 u16 16),Z4562,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1670,(R (R Z5351 u20 20) u84 84),Z1670,Z1670⟩,⟨(R u109 Z2360 109),Z7114,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3434⟩⟩,⟨⟨⟨Z159,Z3696,Z159,Z159⟩,⟨Z1127,(R Z4861 u72 72),Z1127,Z1127⟩,⟨(R u109 Z1931 109),Z5742,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z7478 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,(R Z4032 u72 72),Z344,Z344⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨(R u56 Z2063 56),(R (R Z6314 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7783 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4288 u20 20) u84 84),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1510,(R (R Z5203 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u43 Z2243 43),(R (R Z6908 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4673,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1756,(R (R Z5385 u20 20) u84 84),Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),Z7234,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,(R (R Z4753 u72 72) u78 78),Z929,Z929⟩,⟨(R u107 Z1818 107),Z5463,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1182 87),Z4926,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1981,Z5818,Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z7625,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4138 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u94 94),(R (R (R Z5073 u20 20) u78 78) u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6500 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2996 u124 124),Z7834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z608,Z4440,Z608,Z608⟩,⟨(R u91 Z1605 91),Z5268,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2307 45),Z6978,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1063 u23 23),(R Z4783 u72 72),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1863,Z5612,Z1863,Z1863⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨(R u87 Z1198 87),(R (R Z4947 u20 20) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2006,(R (R Z6068 u30 30) u94 94),Z2006,Z2006⟩,⟨Z2770,Z7678,Z2770,Z2770⟩⟩,⟨⟨Z478,Z4209,Z478,Z478⟩,⟨(R u91 Z1409 91),(R Z5140 u78 78),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2205,Z6677,Z2205,Z2205⟩,(R u45 Z3119 45)⟩,⟨⟨(R u109 Z663 109),Z4524,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5319 u20 20) u84 84),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2327 109),(R Z7035 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,(R Z4830 u72 72),Z1099,Z1099⟩,⟨Z1888,Z5711,Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,(R (R Z3980 u72 72) u78 78),Z300,Z300⟩,⟨(R u91 Z1284 91),Z5003,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2051,Z6220,Z2051,Z2051⟩,⟨(R u87 Z2833 87),Z7743,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4256 u20 20) u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1477,(R Z5177 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R (R Z6839 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 Z3195 126)⟩,⟨⟨Z755,Z4586,Z755,Z755⟩,⟨(R Z1674 u94 94),(R (R Z5366 u20 20) u84 84),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7158,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3451⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3712,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1134,(R Z4869 u72 72),Z1134,Z1134⟩,⟨Z1950,Z5756,Z1950,Z1950⟩,⟨Z2626,(R Z7530 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z354,Z4054,Z354,Z354⟩,⟨Z1323,Z5031,Z1323,Z1323⟩,⟨Z2067,Z6356,Z2067,Z2067⟩,⟨Z2916,(R (R Z7788 u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨Z579,(R (R Z4311 u20 20) u84 84),Z579,Z579⟩,⟨(R Z1516 u94 94),Z5216,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2247 43),(R Z6926 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3239⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4706,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,(R (R Z5396 u20 20) u84 84),Z1771,Z1771⟩,⟨Z2478,(R (R Z7257 u30 30) u94 94),Z2478,Z2478⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R (R Z4759 u72 72) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1830 107),Z5502,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),(R Z7337 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3817,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),Z4930,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1985,Z5956,Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R (R Z7652 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4152 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1359 u94 94),(R (R (R Z5079 u20 20) u78 78) u84 84),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6580 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7843,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z614,Z4450,Z614,Z614⟩,⟨(R u91 Z1610 91),Z5277,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2312 45),(R (R Z7001 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1068 u23 23),(R (R (R Z4789 u20 20) u72 72) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1870,Z5620,Z1870,Z1870⟩,⟨(R u49 Z2529 49),(R Z7377 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z3864,Z269,Z269⟩,⟨Z1215,Z4959,Z1215,Z1215⟩,⟨Z2021,Z6096,Z2021,Z2021⟩,⟨(R Z2783 u120 120),(R (R Z7688 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z495,Z4220,Z495,Z495⟩,⟨Z1413,(R Z5147 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z693 u16 16),Z4549,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1656,(R (R Z5326 u20 20) u84 84),Z1656,Z1656⟩,⟨(R u45 Z2331 45),(R Z7061 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R Z4849 u72 72),Z1107,Z1107⟩,⟨(R u45 Z1898 45),Z5718,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2576 49),(R (R Z7453 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z318,(R Z3998 u72 72),Z318,Z318⟩,⟨(R u91 Z1293 91),Z5007,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u56 Z2055 56),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2844 56),(R (R Z7771 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4269 u20 20) u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1490 u30 30),(R (R Z5193 u20 20) u84 84),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2235 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z774,Z4603,Z774,Z774⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5373 u20 20) u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3733,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z1143 u94 94),(R Z4882 u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,Z5767,Z1962,Z1962⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7556 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z360,Z4078,Z360,Z360⟩,⟨(R Z1332 u30 30),Z5041,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2076,Z6388,Z2076,Z2076⟩,⟨Z2946,(R (R Z7792 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z589,Z4320,Z589,Z589⟩,⟨Z1575,Z5238,Z1575,Z1575⟩,⟨(R u43 Z2251 43),(R (R Z6931 u16 16) u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4735 u20 20) u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1777,(R (R Z5403 u20 20) u84 84),Z1777,Z1777⟩,⟨Z2482,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2482,Z2482⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38810 ok38810)
