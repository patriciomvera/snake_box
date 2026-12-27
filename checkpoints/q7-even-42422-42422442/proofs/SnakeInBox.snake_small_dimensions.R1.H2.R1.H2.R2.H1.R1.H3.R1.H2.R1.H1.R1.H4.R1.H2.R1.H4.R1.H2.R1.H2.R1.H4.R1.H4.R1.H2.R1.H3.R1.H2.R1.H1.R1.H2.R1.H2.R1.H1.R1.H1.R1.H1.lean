import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29425 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 127554087092280) (lf 57349)) (node (lf 417827) (lf 810727104206766096) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 105564391079976) (lf 5302198343) (lf 5302198343)) (node (lf 15638012073) (lf 1044957718492545036) (lf 15638012073) (lf 15638012073))) (node (node (lf 79791760605864921497911300) (lf 1597468) (lf 1044938478783889446) (lf 79791760605864921497911300)) (node (lf 127554691563656) (lf 9371720692151699734552) (lf 127554691563656) (lf 127554691563656)) (node (lf 131405532684431) (lf 1116987273641410604) (lf 131405532684431) (lf 131405532684431)) (node (lf 134705544077493) (lf 14161510448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113810124972175) (lf 878301994438541356) (lf 134153036005432) (lf 113810124972175)) (node (lf 31339638464533) (lf 1116985074618007580) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 9150404814656219037748) (lf 8120901717) (lf 8120901717)) (node (lf 991297) (lf 74772159791112) (lf 991297) (lf 991297))) (node (node (lf 12282159251) (lf 900827140743299136) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 94568603549726) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925349) (lf 1117005965339246650) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 846767998940528654) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3228021) (lf 846770199440212004) (lf 1204363)) (node (lf 125906229502117) (lf 900799096754339856) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 9371756729744811786280) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 122606687879206) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454313395251101828) (lf 136350381572124) (lf 1044928579018096682) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 7822230218754297856024) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396576851988690042896) (lf 116560312827956) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 122608297689144) (lf 16712130743) (lf 16712130743))) (node (node (lf 44533509398541) (lf 1597498) (lf 1099008064067895404) (lf 44533509398541)) (node (lf 134702322458773) (lf 17046683676) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 9371846808334429126708) (lf 1007709) (lf 1007709)) (node (lf 3227913) (lf 1044909887320621064) (lf 3227913) (lf 3227913))) (node (node (lf 88520954912905) (lf 1117009266760155220) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 136350046027806) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258149) (lf 9371864829330008408128) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 6272631656766815633428) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 103365099323428) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 83569326391320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 7527172394363048755240) (lf 13758980235) (lf 13758980235)) (node (lf 16040943823) (lf 116011094540324) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 900809546275553310) (lf 127550328602672) (lf 11476885643)) (node (lf 846771849111306380) (lf 7822284261949826400280) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 16643981370) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437720) (lf 1099008066416705644) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10134659219) (lf 878307492533633076) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 113254932627484) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056395) (lf 927841584031416374) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 7010501415318493364236) (lf 3424537) (lf 3424537))) (node (node (lf 86871821664394) (lf 1116971880478375952) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362592313) (lf 954849988058759198) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 9372062992111659581512) (lf 15369543845) (lf 15369543845)) (node (lf 3424585) (lf 103364025581588) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134560903) (lf 10939990040) (lf 846770199574429734) (lf 10134560903)) (node (lf 31338833158153) (lf 756688304174596120) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 11543199788) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 122606955397162) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552868493) (lf 878300894658461736) (lf 97861904039986) (lf 112711552868493)) (node (lf 92487031319406406334308386) (lf 9372062965723380514840) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1777863) (lf 13690994764) (lf 1777863) (lf 1777863)) (node (lf 115457101795695841518534718) (lf 87970057682952) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117108257235077) (lf 100066497658934) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136297) (lf 1144026463994478620) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 9150539923744552026166) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 1062926485121597452) (lf 3227941) (lf 3227941))) (node (node (lf 8191075032088930599054) (lf 9371702673355143708688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1144001175227203614) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 1004392885984198664) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490135) (lf 103365100175396) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 130854501482606) (lf 155655)) (node (lf 1466531) (lf 819734303461523472) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 11275075624) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 1004392886386851854) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432583) (lf 100066497314844) (lf 8781505954281794551846) (lf 84122371432583)) (node (lf 10994736881380184383522) (lf 105563317338136) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1071978770998018190) (lf 9150503889449974857772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9150688575524852891828) (lf 122608700391472) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 927828394321764490) (lf 918841537910636588) (lf 130849266335800) (lf 927828394321764490)) (node (lf 11363716797751741530148) (lf 94561892663324) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510288921) (lf 927840484519788596) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 103363220275208) (lf 3187075) (lf 3187075))) (node (node (lf 6715326495144419672198) (lf 105564055797824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124557991190806554) (lf 7379472335485979164702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925351) (lf 1144030862041055290) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 855761998687109134) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3408249) (lf 801730896981262372) (lf 1597587)) (node (lf 8412526037914533249156) (lf 9150503874056812068880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906121) (lf 819747497601056808) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726093) (lf 14966587448) (lf 15906726093) (lf 15906726093))) (node (node (lf 1138699) (lf 878294296917508126) (lf 1044938479052324906) (lf 1138699)) (node (lf 59926672416781) (lf 7822239225953552613400) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 12214288438) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 122608701374532) (lf 17114783927) (lf 17114783927))) (node (node (lf 79724190736521) (lf 13423370312) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 927840484519739420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 7822347327737772490804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 720654015100207116) (lf 3195149) (lf 3195149))) (node (node (lf 972865490711134356) (lf 136352529055840) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216672799) (lf 7822230222052832739358) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 954868680561950784) (lf 7852564549) (lf 7852564549)) (node (lf 3522875) (lf 846766899831537684) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 878288798419763216) (lf 1062939679261130788) (lf 13221568645)) (node (lf 31338833174565) (lf 86871619387416) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 9371846801737359360040) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983758) (lf 1044957720103157796) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 24740957921293) (lf 954852741804097566) (lf 107764756545584) (lf 24740957921293)) (node (lf 1062952877763625100) (lf 900803494800850968) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9002984002601856041108) (lf 116561118134336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056315) (lf 630578719991365640) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 107214464090164) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 139646432919580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 7379562420672666271798) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 765688905688498188) (lf 3440925) (lf 3440925))) (node (node (lf 1279072873654468620) (lf 711647909854298128) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691421857) (lf 864777996316704798) (lf 106115691421857) (lf 106115691421857)) (node (lf 7986798631) (lf 1144026463994642508) (lf 7986798631) (lf 7986798631)) (node (lf 3359055) (lf 103364025778196) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 878301993096364056) (lf 91264834207782) (lf 11208351879)) (node (lf 57728186064937) (lf 756688306724732952) (lf 57728186064937) (lf 57728186064937)) (node (lf 990904631520952460) (lf 136350985551916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121131093) (lf 122608164356138) (lf 8121131093) (lf 8121131093))) (node (node (lf 918828891648401546) (lf 107213658472488) (lf 1062952878098710578) (lf 918828891648401546)) (node (lf 819754100241744018) (lf 810734797835190300) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2023635) (lf 13825212494) (lf 2023635) (lf 2023635)) (node (lf 1148555360443678942) (lf 846766899026231304) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 954862087250813074) (lf 1144014371850010678) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524816023605) (lf 139646433230876) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 900825483422728250) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 1044938477039058956) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140077751713934) (lf 9371720687753653223440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 774711498777133096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016103) (lf 122608164077576) (lf 16712016103) (lf 16712016103)) (node (lf 3490139) (lf 103365234393126) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 747687701855387684) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 79171280125968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 810740295796162600) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 116011094360078) (lf 16846266603) (lf 16846266603))) (node (node (lf 84122371432581) (lf 105564055535644) (lf 103365501911082) (lf 84122371432581)) (node (lf 1053936882281627786) (lf 116558433779736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523155985) (lf 1116987273641721900) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523817079) (lf 130856849883184) (lf 8523817079) (lf 8523817079))) (node (node (lf 9346855575561) (lf 1116987276527599660) (lf 107764756643908) (lf 9346855575561)) (node (lf 103915996995733) (lf 475164) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564368585) (lf 7379562419573154644020) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 1098953083654176776) (lf 3252619) (lf 3252619))) (node (node (lf 10330428896601853558792) (lf 1144021520621748288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685050028) (lf 774706003769131038) (lf 12685050028) (lf 12685050028)) (node (lf 1925315) (lf 7527172407557188288576) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 855761998687174670) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 90165322580004) (lf 1409359877)) (node (lf 10846928731713944436742) (lf 1143993478645809168) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262138234951729288) (lf 92365419659304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676909) (lf 122608701145156) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885804043) (lf 13087522846) (lf 8707718980185845383210) (lf 2885804043)) (node (lf 130303739125925) (lf 864774695634288664) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 12214599734) (lf 1744981) (lf 1744981)) (node (lf 8121131065) (lf 129757338894444) (lf 8121131065) (lf 8121131065))) (node (node (lf 720655664502898824) (lf 14228676692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 100059450884124) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 9150539922645040398388) (lf 2056413) (lf 2056413)) (node (lf 3293455) (lf 765699906978791436) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 684626314640162832) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 819741997492781086) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443580645) (lf 9372062987713613070400) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 765693303735009300) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 878301992559493136) (lf 103365099520036) (lf 11074183301)) (node (lf 26940786663433) (lf 7822131139562495524888) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 9371873823335123632168) (lf 59928820162629) (lf 59928820162629)) (node (lf 1949932) (lf 122606686961702) (lf 1949932) (lf 1949932))) (node (node (lf 80999653353768227677749252) (lf 1116982328389730334) (lf 130854501072944) (lf 80999653353768227677749252)) (node (lf 11215908654132547092496) (lf 9150503878454858579992) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 974937) (lf 112163608428616) (lf 974937) (lf 974937)) (node (lf 17114816755) (lf 666607514862911496) (lf 17114816755) (lf 17114816755))) (node (node (lf 46731190542357) (lf 1144021519816441908) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 105559559241756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 7822320307239519846454) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 8707628891700623392780) (lf 3359007) (lf 3359007))) (node (node (lf 10551960965571011592206) (lf 92368640737296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624304800) (lf 9371846796239801221150) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257831) (lf 1117009263874277460) (lf 15638257831) (lf 15638257831)) (node (lf 3375445) (lf 1098981673104474132) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7305658333200028598407) (lf 878307490654584856) (lf 801731998506172454) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 6641602569237720039448) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472097415308) (lf 7600869300864496861228) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852433461) (lf 116009885892650) (lf 7852433461) (lf 7852433461))) (node (node (lf 43431850270727) (lf 92369916264488) (lf 8781505960878864318514) (lf 43431850270727)) (node (lf 1089971177395601554) (lf 1116979577059786780) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826967) (lf 136353669906516) (lf 1826967) (lf 1826967)) (node (lf 9408965512754617893054) (lf 846767998537875464) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080579607) (lf 109962102112314) (lf 2080579607) (lf 2080579607)) (node (lf 35737953443865) (lf 6641584558137745408030) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 1116998268757737530) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 9003056020057410568204) (lf 3309863) (lf 3309863))) (node (node (lf 106113677861009) (lf 105562780467216) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 7600833269868454576168) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 1004384090159480844) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408225) (lf 10737877040) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 8560036937906308562980) (lf 1138823)) (node (lf 95119098552453) (lf 864770299735310352) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877828) (lf 7600869298665473605672) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 1004396185324437524) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261177481) (lf 116559171977244) (lf 846774597889441834) (lf 110512261177481)) (node (lf 26941055131685) (lf 6715425574329711493144) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 12080070708) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 1004407182454145074) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361898505) (lf 13087703092) (lf 127555966140496) (lf 44531361898505)) (node (lf 134702322573461) (lf 13825064988) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564270233) (lf 9150449850652492824628) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 1062952875280138248) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560988168) (lf 1117004868713644108) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244511) (lf 10603675678) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 9371846814931498893376) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 1044938477173276686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 801730897383931940) (lf 2483134469)) (node (lf 127005875314855) (lf 810731499300290584) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302231115) (lf 7822284270745919422504) (lf 5302231115) (lf 5302231115)) (node (lf 1648386740300103782) (lf 1004396186398179364) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 13624254603) (lf 89620801339422) (lf 1062947375842476080) (lf 13624254603)) (node (lf 103915460010125) (lf 1116976278525132824) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 13422362682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 1062972120760156228) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87970662170760) (lf 16644595832) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772698647) (lf 1116992771199516700) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 9372062981116543303732) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 6272631652368769122316) (lf 3178773) (lf 3178773))) (node (node (lf 3959676955) (lf 810727101253779472) (lf 3959676955) (lf 3959676955)) (node (lf 139650863194270) (lf 9371765731446508404766) (lf 139650863194270) (lf 139650863194270)) (node (lf 15906676933) (lf 927851480844189768) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 1062930883168043028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 1116999919636250640) (lf 1098981674178215972) (lf 1006706695)) (node (lf 57727112241161) (lf 6346436649659320827928) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 1144006672785342504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679219) (lf 103365233860646) (lf 7852679219) (lf 7852679219))) (node (node (lf 112709673787531) (lf 878296496611885096) (lf 1099005860212703280) (lf 112709673787531)) (node (lf 1369129474381381648) (lf 9150539907251877609496) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 974871) (lf 136352864600136) (lf 974871) (lf 974871)) (node (lf 958573) (lf 8781316786604770230280) (lf 958573) (lf 958573))) (node (node (lf 83418980840616371454885892) (lf 900827140072210486) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 109957605818396) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241755165) (lf 9371864823832450269238) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 1062926485121531916) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572064459407374) (lf 7527028265980833103888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 9371873817837565493278) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 116009886015530) (lf 15503777959) (lf 15503777959)) (node (lf 3539285) (lf 765702107344224292) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926016521) (lf 1144021517937393688) (lf 1044926379994841126) (lf 40134926016521)) (node (lf 127554691580068) (lf 7600833261072361553944) (lf 127554691580068) (lf 127554691580068)) (node (lf 100948774286038799349235726) (lf 819749696624312364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706483601589) (lf 1098994318964588586) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87420906365067) (lf 11544059948) (lf 12617121848) (lf 87420906365067)) (node (lf 64325255864371) (lf 810740295393411100) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002143725928598) (lf 139654620758136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817057) (lf 765686708812726280) (lf 8523817057) (lf 8523817057))) (node (node (lf 10671562903) (lf 10939531322) (lf 10671562903) (lf 10671562903)) (node (lf 94298575369917379513745432) (lf 7822176178857304195102) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 843843) (lf 1144024264971190330) (lf 843843) (lf 843843)) (node (lf 3244331) (lf 103364831592462) (lf 3244331) (lf 3244331))) (node (node (lf 105563922038928) (lf 9664462864) (lf 105563922038928) (lf 105563922038928)) (node (lf 8412634141899923931268) (lf 9371720700947792756776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 122604942131212) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539297) (lf 97867272749106) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 104466222415934) (lf 90117)) (node (lf 1351843) (lf 9150395787665754980368) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 109962437656616) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 1062972117002059788) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 79791760605869319544422404) (lf 98966985670684) (lf 1062952877293404198) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 1144008871808286764) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1117027414004498644) (lf 14966816816) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 711647915559436422) (lf 94568939208748) (lf 1062953972912341048) (lf 711647915559436422)) (node (lf 64325255864357) (lf 1144006672784883740) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385241) (lf 9371765743541136310324) (lf 5973385241) (lf 5973385241)) (node (lf 794689) (lf 1044909887320358920) (lf 794689) (lf 794689))) (node (node (lf 10671546503) (lf 918841539252813888) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957909018) (lf 6641602572536254922782) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 1144027563506122810) (lf 1990885) (lf 1990885)) (node (lf 3260721) (lf 7010510423617259749390) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335435) (lf 3277173) (lf 7010528450110397169700) (lf 1335435)) (node (lf 6641602578041397330052) (lf 9150485859658302554128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 819747495050919976) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 116009886548010) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793297612932) (lf 139648916504604) (lf 1062942977796014122) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 810731502253277208) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632368042000) (lf 12080382004) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114783987) (lf 127558314950712) (lf 17114783987) (lf 17114783987))) (node (node (lf 44533509398537) (lf 12886237248) (lf 44533509398537) (lf 44533509398537)) (node (lf 846776247694688404) (lf 98959939239964) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 761883) (lf 7822338320538517733428) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 1062924286098538504) (lf 3293449) (lf 3293449))) (node (node (lf 119307817394313) (lf 1144030864524427348) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148511) (lf 139648580960286) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 927847082797678656) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 738671705970737172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 855774093315080228) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1143997876691763224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 7600959370658021179432) (lf 15772278987) (lf 15772278987)) (node (lf 17114718439) (lf 122608164306980) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624500363) (lf 900827138461597726) (lf 129749620293680) (lf 13624500363)) (node (lf 1062952877763674276) (lf 864774697781821464) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 17046683706) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 720652915320127496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403094675) (lf 918841538447507508) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 116553870163996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 100062001053750) (lf 1663131) (lf 1663131)) (node (lf 3522841) (lf 8707601870102859120652) (lf 3522841) (lf 3522841))) (node (node (lf 1279038238836817932) (lf 1143993478645252112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592305) (lf 86867861520414) (lf 4362592305) (lf 4362592305)) (node (lf 7449944167) (lf 927853679867445324) (lf 7449944167) (lf 7449944167)) (node (lf 3457353) (lf 1098959680723943444) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 91263223595046) (lf 11208302727)) (node (lf 57728185999397) (lf 7084306412609045069848) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886822541) (lf 105564659515436) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 950357389318963242) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 819747502097350696) (lf 1098976173398360114) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 756691601501437980) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023641) (lf 136353133035596) (lf 2023641) (lf 2023641)) (node (lf 140204578889967) (lf 6125057697579801018376) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 117110136316053) (lf 107214598307894) (lf 117110136316053) (lf 117110136316053)) (node (lf 66524279136281) (lf 113256140750876) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 9371900852629469298742) (lf 778319) (lf 778319)) (node (lf 3260709) (lf 1098955282677432332) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627843104918) (lf 94567664025616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 9372062969021915398174) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 950352988990685192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539287) (lf 1044925284241702948) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3195245) (lf 134153036365940) (lf 155659)) (node (lf 1351717) (lf 9150404794865009737744) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 136350717116456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 950352989393338382) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454791) (lf 107214597963804) (lf 1044926379995037734) (lf 92918464454791)) (node (lf 10994736873683535806474) (lf 109961363914776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 927836087681400876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1103514964915290292) (lf 14965932080) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 927828394321764486) (lf 954870334929666092) (lf 1062977062656868408) (lf 927828394321764486)) (node (lf 11363716797751741530132) (lf 954857684640038940) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120901705) (lf 98962489425972) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 855758700152291336) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 107215269396544) (lf 1253401) (lf 1253401)) (node (lf 106115557138605) (lf 7527046288075924013086) (lf 106115557138605) (lf 106115557138605)) (node (lf 1990887) (lf 136347495694394) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 846774596010393614) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 90163711967268) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 9371864802941729341456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044953874296258756) (lf 9371765736944066543656) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726061) (lf 14161510560) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 774708756708950046) (lf 1062952877561839658) (lf 1006739467)) (node (lf 59926403915789) (lf 819738701508034584) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 14966816848) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417992845) (lf 13825761358) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098981675319459988) (lf 98962489376796) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1827037) (lf 9150512901047276126260) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 846754804666581004) (lf 3244301) (lf 3244301))) (node (node (lf 972861642219094152) (lf 139651063988320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372703) (lf 810734800788160542) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564517) (lf 9371900858127027437632) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 8707601874500905631764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 1098968476816965668) (lf 10000375941)) (node (lf 22542605918217) (lf 6641539518842936737816) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 918826689403387944) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960233) (lf 1071979317867429924) (lf 16040960233) (lf 16040960233))) (node (node (lf 42333143965709) (lf 954870333990141982) (lf 12617121840) (lf 42333143965709)) (node (lf 26941055115281) (lf 9150485864056349065240) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 12885688384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 720654014831771656) (lf 1040507) (lf 1040507))) (node (node (lf 46730922074131) (lf 1116991674574110772) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107989974220161174) (lf 900825483422728220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 7527136373262611120182) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 765688906225369100) (lf 3473693) (lf 3473693))) (node (node (lf 10478164980977407000588) (lf 711647912404434960) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304800) (lf 7822320294045380313118) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040927463) (lf 9372062994310682837068) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 1044938477575929876) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 89620398686232) (lf 1044926379994775590) (lf 13355835527)) (node (lf 57727649128457) (lf 9150341748868272947224) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 139649520484396) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121131061) (lf 950363986388828202) (lf 8121131061) (lf 8121131061))) (node (node (lf 918828891447050372) (lf 864783498371137576) (lf 1071960077353467954) (lf 918828891447050372)) (node (lf 1089971177462849698) (lf 819741997224149020) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728663) (lf 136353267253326) (lf 1728663) (lf 1728663)) (node (lf 1148555360443547838) (lf 8560027915313891016712) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 954862087049461892) (lf 1144021519950659638) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638497305) (lf 1144050653250650140) (lf 31339638497305) (lf 31339638497305)) (node (lf 2089183) (lf 918839882200645690) (lf 2089183) (lf 2089183)) (node (lf 3211559) (lf 1062952875548573708) (lf 3211559) (lf 3211559))) (node (node (lf 88521357598865) (lf 98965710602256) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115943859833552900) (lf 7084324435803647606824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257865) (lf 116007604191240) (lf 15638257865) (lf 15638257865)) (node (lf 3539291) (lf 93469226172458) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 846768000416923684) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1116971880478621712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 7084360464600666636328) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 122605076611086) (lf 15906726091) (lf 15906726091))) (node (node (lf 92918464454789) (lf 107215269134364) (lf 855777391849898026) (lf 92918464454789)) (node (lf 1053936882281627786) (lf 10201333784) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 1144008871808598060) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 134155384815664) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854093) (lf 1116999921515298860) (lf 1044942878306795588) (lf 26939175854093)) (node (lf 134702859460787) (lf 12885426204) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711885013) (lf 7527136372163099492404) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 882808890184990728) (lf 3285391) (lf 3285391))) (node (node (lf 10330573011789929414664) (lf 954873083104755784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565801316524) (lf 9150359766565317345310) (lf 105565801316524) (lf 105565801316524)) (node (lf 1990851) (lf 7600959383852160712768) (lf 1990851) (lf 1990851)) (node (lf 3506485) (lf 78070694739982) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 1044925280483147812) (lf 2483101701)) (node (lf 10847144912192706764834) (lf 9372062961325334003728) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1044953874296258696) (lf 1144006672785031208) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906480301) (lf 129757338665068) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597722763) (lf 810737553727979550) (lf 9003074050948594499626) (lf 9597722763)) (node (lf 103915460059277) (lf 918817891968040984) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135043605) (lf 136351656640566) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 122608297836606) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 1335392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424767508531) (lf 927841584031383580) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810587) (lf 9371900851529957670964) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 87970325856268) (lf 3375377) (lf 3375377))) (node (node (lf 2080612379) (lf 9150269686876188377104) (lf 2080612379) (lf 2080612379)) (node (lf 105565935550622) (lf 7822239229252087496734) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638241477) (lf 918844281589432392) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 846770198366470164) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 89619861815312) (lf 1044938478649671716) (lf 13221666949)) (node (lf 57727649128487) (lf 711652310450946072) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 954855486422417448) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949928) (lf 122606687027238) (lf 1949928) (lf 1949928))) (node (node (lf 81000834017446539126980612) (lf 1144003926154002462) (lf 134153036005424) (lf 81000834017446539126980612)) (node (lf 1369129474381414440) (lf 9371864807339775852568) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 729111) (lf 113263120072776) (lf 729111) (lf 729111)) (node (lf 17114816747) (lf 666607515399782408) (lf 17114816747) (lf 17114816747))) (node (node (lf 46732801155093) (lf 864791194952532022) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 1116998268757737500) (lf 35737953558581) (lf 35737953558581)) (node (lf 761941) (lf 9150485880549023481910) (lf 761941) (lf 761941)) (node (lf 3408159) (lf 76969572433932) (lf 3408159) (lf 3408159))) (node (node (lf 10551960982613777399830) (lf 6641584550441164013584) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953567392) (lf 9150503881753393463326) (lf 12953567392) (lf 12953567392)) (node (lf 16040911047) (lf 1144030862041153620) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 1071938082557263892) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 89620398997528) (lf 103365233541158) (lf 1122313)) (node (lf 128104447402121) (lf 6715389545532692463640) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523139599) (lf 7822230229749414133804) (lf 44535523139599) (lf 44535523139599)) (node (lf 112434528969722038816768052) (lf 1044951123436044330) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 43432789811215) (lf 107213658783784) (lf 9002866889763781591090) (lf 43432789811215)) (node (lf 1482805) (lf 1144001175226662940) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 139652204838996) (lf 2023623) (lf 2023623)) (node (lf 1040505) (lf 747672310303211528) (lf 1040505) (lf 1040505))) (node (node (lf 3691192343) (lf 113260637044794) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 6715371534432717832222) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 927851479636181050) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 846758103335731214) (lf 3326247) (lf 3326247))) (node (node (lf 88521290481808) (lf 109960827043856) (lf 88521290481808) (lf 88521290481808)) (node (lf 117111747289221) (lf 7822194198753371848744) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 122606285062156) (lf 16712016101) (lf 16712016101)) (node (lf 3440993) (lf 12617777200) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 765702099828031524) (lf 1204359)) (node (lf 125905692598437) (lf 9150449830861283524624) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135164195684672269221896) (lf 7822230227550390878248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 122605479002132) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261243017) (lf 116561319460892) (lf 8707664936990316838954) (lf 110512261243017)) (node (lf 26941055131661) (lf 810731499703140376) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388905489) (lf 105565196386356) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130803) (lf 97862910869554) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398543) (lf 12215148598) (lf 129754989428816) (lf 44533509398543)) (node (lf 103915996881045) (lf 14227767324) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711884953) (lf 9371810779537410097204) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 1071960074534895624) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560971784) (lf 1117004870861127756) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956091) (lf 105563719991326) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315726437) (lf 7600977398250670227520) (lf 7315726437) (lf 7315726437)) (node (lf 3178809) (lf 87970862727188) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 846774597486788644) (lf 4630618117)) (node (lf 819747502366670982) (lf 819738698689249304) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7181295691) (lf 864783493874843688) (lf 7181295691) (lf 7181295691)) (node (lf 1648386740300103758) (lf 122606552743972) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10403045515) (lf 107212987383838) (lf 12616925232) (lf 10403045515)) (node (lf 130304812884133) (lf 1143997876692008984) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007239381) (lf 13825065018) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641238745) (lf 127558314950736) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87970662154376) (lf 17046986878) (lf 87970662154376) (lf 87970662154376)) (node (lf 65424767508519) (lf 1144014369366392860) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 864791188308705334) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 738667307924226060) (lf 3277077) (lf 3277077))) (node (node (lf 3959644179) (lf 819734300642738192) (lf 3959644179) (lf 3959644179)) (node (lf 139650796011678) (lf 864777994169171998) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906676901) (lf 9371900862525073948744) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 801722101290909716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 734173610880778264) (lf 8707718976887310499876) (lf 2617319431)) (node (lf 31339370061861) (lf 92369177608216) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871749) (lf 9372062974519473537064) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 122608164323366) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 11275624488) (lf 1099008059235991600) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 9371900836136794882072) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038938879508502) (lf 139651399532616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1711434936395595868) (lf 87970057420808) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 99516071190675) (lf 918834390481076278) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558569) (lf 1117002666804314140) (lf 35737953558569) (lf 35737953558569)) (node (lf 761885) (lf 9150512902146787754038) (lf 761885) (lf 761885)) (node (lf 3522847) (lf 103363488710668) (lf 3522847) (lf 3522847))) (node (node (lf 105014166282391) (lf 7600815242275805528080) (lf 105014166282391) (lf 105014166282391)) (node (lf 1614019) (lf 9150539910550412492830) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1004379691844468744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359063) (lf 90170691289124) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 89620801110044) (lf 1098969576328593446) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 7822194189957278826520) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 9371765739143089799212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641205973) (lf 1099000916034355242) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 113809185431691) (lf 13087637548) (lf 127555966140472) (lf 113809185431691)) (node (lf 29140480991253) (lf 819747494782369820) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 7084369478396991160372) (lf 1777753) (lf 1777753)) (node (lf 8523817025) (lf 74770549178376) (lf 8523817025) (lf 8523817025))) (node (node (lf 10268893319) (lf 13087014970) (lf 10268893319) (lf 10268893319)) (node (lf 94300641436780481776877608) (lf 756691605259616286) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 942187) (lf 1117004865827602490) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 882793497424855054) (lf 3309867) (lf 3309867))) (node (node (lf 303139) (lf 136349106503696) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 98967321215016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 122608164110348) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162467) (lf 103366039699506) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 107764757299268) (lf 155653)) (node (lf 1368227) (lf 9371756716550672252944) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 113260972589096) (lf 13490512007) (lf 13490512007)) (node (lf 9150634525732254580904) (lf 1099000914021089292) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79791760605869320014209030) (lf 98960543219740) (lf 1071960076548161574) (lf 79791760605869320014209030)) (node (lf 58827831861259) (lf 100065759117336) (lf 58827831861259) (lf 58827831861259)) (node (lf 999912930287337614) (lf 900814489917128748) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117027414004498612) (lf 122608297689136) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7600770206283894702214) (lf 107213926907948) (lf 1071961172301299768) (lf 7600770206283894702214)) (node (lf 64325255864341) (lf 11543085084) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288969) (lf 864790088797077556) (lf 6510288969) (lf 6510288969)) (node (lf 8120967233) (lf 846774595607740424) (lf 8120967233) (lf 8120967233))) (node (node (lf 12282224791) (lf 954868685058244672) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957843482) (lf 6715389548831227346974) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 116554675683386) (lf 1876163) (lf 1876163)) (node (lf 3309873) (lf 846770197963816974) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3252619) (lf 8707628904894762926116) (lf 1597579)) (node (lf 8412526040113757855906) (lf 9371846788543219826704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906181) (lf 7084369471799921393704) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315497005) (lf 122606956314666) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454317793767399558) (lf 139651063988252) (lf 882808892466692138) (lf 7379454317793767399558)) (node (lf 26941055082509) (lf 9150395792063801491480) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 136351522422836) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 129757338239032) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389073414974177288) (lf 13087801408) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098981675319574692) (lf 864790088797028380) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 680011) (lf 9150503893848021368884) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 1071931485487497224) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 1144030866671910996) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705591) (lf 6715425577628246376478) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693637) (lf 9150512907644345892928) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 6567779561946705330196) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 90165322645540) (lf 10000343173)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 900812290893873192) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 1004407181514620964) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 918841536971112478) (lf 134148203675696) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 9150449835259330035736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 109964048269376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708339416) (lf 630578717843881992) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013707411) (lf 954862087988478004) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 6442926108) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056347) (lf 1116992771199549494) (lf 2056347) (lf 2056347)) (node (lf 3375389) (lf 747674507178983436) (lf 3375389) (lf 3375389))) (node (node (lf 10478164980977407000588) (lf 86871082516496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362543153) (lf 1116979577060016158) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 9150512914241415659596) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 855787293226024980) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 810737553325326360) (lf 103365233475622) (lf 13355786375)) (node (lf 57727112224777) (lf 7527028270378879615000) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 116559775957036) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 116009885696042) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918813498284261508) (lf 878301994170105896) (lf 855787295239290930) (lf 918813498284261508)) (node (lf 92487031319405306755432466) (lf 774706000279355420) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777815) (lf 139651667968076) (lf 1777815) (lf 1777815)) (node (lf 140204578824383) (lf 738665108900970504) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 810731505810817156) (lf 1116992774085738550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542185) (lf 1144030862041055260) (lf 35737953542185) (lf 35737953542185)) (node (lf 1040479) (lf 1116992771199860790) (lf 1040479) (lf 1040479)) (node (lf 3309861) (lf 882808890453426188) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140627843104910) (lf 6715389541134645952528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55531042054213) (lf 6641602578033813061672) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757367775272) (lf 122604673695752) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359067) (lf 91270202916902) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 6272640672762163413028) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 9371765723749927010320) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 139649252048936) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 122605076348942) (lf 7449960491) (lf 7449960491))) (node (node (lf 110510650499207) (lf 10939219996) (lf 801734195516145706) (lf 110510650499207)) (node (lf 94569476931722) (lf 112160387203096) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535523156041) (lf 9150512896649229615148) (lf 44535523156041) (lf 44535523156041)) (node (lf 1117027413064843444) (lf 127558314950704) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 927828394254614662) (lf 94568939520044) (lf 1099005860212703288) (lf 927828394254614662)) (node (lf 11363716797751741415444) (lf 12080021532) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973286937) (lf 1116991671687921716) (lf 5973286937) (lf 5973286937)) (node (lf 3219847) (lf 74772159856648) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 1116998271643877440) (lf 31337759301641) (lf 31337759301641)) (node (lf 12886450356) (lf 7600833264370896437278) (lf 12886450356) (lf 12886450356)) (node (lf 1892547) (lf 139646433230906) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 7010564466812788293646) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3449251) (lf 103365099257892) (lf 1089541)) (node (lf 1368103) (lf 9150512881256066826256) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 864783491727310888) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307900154029) (lf 14966816928) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 878296495940796446) (lf 1071960076816597034) (lf 2885787659)) (node (lf 103915460059301) (lf 9150404799263056248856) (lf 103915460059301) (lf 103915460059301)) (node (lf 1990867) (lf 113261912113206) (lf 1990867) (lf 1990867)) (node (lf 2039929) (lf 127558315638888) (lf 2039929) (lf 2039929))) (node (node (lf 88520417992841) (lf 13826023502) (lf 88520417992841) (lf 88520417992841)) (node (lf 1499191) (lf 1116991671687872540) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 9371873829932193398836) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 846758103201513484) (lf 3293453) (lf 3293453))) (node (node (lf 972865490711134344) (lf 684626310076760080) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140200686117047) (lf 9150395795362336374814) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778560549) (lf 1116998268757999680) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 9002749779680795328532) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 810737552788455440) (lf 855787294299766820) (lf 11074117765)) (node (lf 57727112241189) (lf 6715326495137909162008) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 9150503887250951602216) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973843176) (lf 1099000915631702052) (lf 15973843176) (lf 15973843176))) (node (node (lf 42334217707533) (lf 89620801650718) (lf 127555966140464) (lf 42334217707533)) (node (lf 35737416605713) (lf 9371846792941266337816) (lf 35737416605713) (lf 35737416605713)) (node (lf 729171) (lf 136352327729216) (lf 729171) (lf 729171)) (node (lf 1007675) (lf 846754804398145544) (lf 1007675) (lf 1007675))) (node (node (lf 46731190509587) (lf 1116999922052169780) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 918839882200645660) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794717) (lf 7822284278442500816950) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 846770197829599244) (lf 3490077) (lf 3490077))) (node (node (lf 1279072873654419468) (lf 9150296708473952649232) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953567420) (lf 900806793335734302) (lf 12953567420) (lf 12953567420)) (node (lf 16577798375) (lf 1117005965339394126) (lf 16577798375) (lf 16577798375)) (node (lf 3539279) (lf 1062952876085444628) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 107212584730648) (lf 801731996895559718) (lf 11208417415)) (node (lf 57728185999369) (lf 9371702677753190219800) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097464460) (lf 7379508371979579588652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 66528305913909) (lf 950367284923760682) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828891648401540) (lf 878307491728326696) (lf 1098981675117740082) (lf 918828891648401540)) (node (lf 8929043885775664726162) (lf 954849988058529820) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827015) (lf 139651802185806) (lf 1827015) (lf 1827015)) (node (lf 1148555359906676926) (lf 747672308155727880) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 954862087250813060) (lf 105564055535674) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279119913) (lf 6346436652957855711262) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 954868679756480570) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 1071960074803331084) (lf 3227943) (lf 3227943))) (node (node (lf 106113677910169) (lf 100065222246416) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 7379472340983537303592) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257833) (lf 1044957718224109576) (lf 15638257833) (lf 15638257833)) (node (lf 3318163) (lf 103365502828586) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 7010510435711887654948) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 1143993478645497872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 7379508369780556333096) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 1004392886789505044) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001391241) (lf 109962102112284) (lf 1062942977795948586) (lf 92919001391241)) (node (lf 128654337392778) (lf 136349643374616) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535523123217) (lf 9372062976718496792620) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986896951) (lf 122608164421682) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361898509) (lf 1144008874291871788) (lf 1062957276816310340) (lf 44531361898509)) (node (lf 99517816152213) (lf 13422362652) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 7822284277342989189172) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 103363220471816) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560988180) (lf 954873085252239432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 9371720695450234617886) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 7822320312737077985344) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 882808890587643918) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 1062939679261065252) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 711652306021744664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874296242312) (lf 7379562412976084877352) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1067481769849749676) (lf 1004393987374891044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403029131) (lf 819744752982736926) (lf 97860293378096) (lf 10403029131)) (node (lf 130304812884139) (lf 954846689523875864) (lf 130304812884139) (lf 130304812884139)) (node (lf 102762974726248130400632900) (lf 139650191573046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121032761) (lf 1062972120357503038) (lf 8121032761) (lf 8121032761))) (node (node (lf 79724123619464) (lf 1597536) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638441930791) (lf 954863182198259740) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827019) (lf 1116991671688233012) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 87970325921804) (lf 3457297) (lf 3457297))) (node (node (lf 1946378251) (lf 9371630615761105649680) (lf 1946378251) (lf 1946378251)) (node (lf 139650863194294) (lf 819742000042917918) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638241445) (lf 9150503904843137646664) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 8707628896098669903892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 878307490117713936) (lf 1062952877159186468) (lf 13221798021)) (node (lf 31338833174537) (lf 9150296712871999160344) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 9371900844932887904296) (lf 59928820162573) (lf 59928820162573)) (node (lf 1933544) (lf 103365233762342) (lf 1933544) (lf 1933544))) (node (node (lf 81000834017453136196747268) (lf 1144021518340046878) (lf 1062953972912341040) (lf 81000834017453136196747268)) (node (lf 1369121227708629008) (lf 9150512885654113337368) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 680007) (lf 116561655005256) (lf 680007) (lf 680007)) (node (lf 139654823035114) (lf 846758102933078024) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 46732801187861) (lf 878307492667850806) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 1144019866924613660) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 9371846809433940754486) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 103363488645132) (lf 3440927) (lf 3440927))) (node (node (lf 10551960982613777399822) (lf 7084306408210998558736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953551008) (lf 9371864810638310735902) (lf 12953551008) (lf 12953551008)) (node (lf 16040911015) (lf 9372062998708729348180) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 9003056024455457079316) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 107212585041944) (lf 855775192826708006) (lf 22541666230281)) (node (lf 128104447385737) (lf 774702702684110872) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 810742497369554988) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641320661) (lf 1062965521945559082) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9961376916589078724614) (lf 1144006675268616232) (lf 104466221613112) (lf 9961376916589078724614)) (node (lf 31339638579237) (lf 774711497837576220) (lf 31339638579237) (lf 31339638579237)) (node (lf 1630359) (lf 16643981408) (lf 1630359) (lf 1630359)) (node (lf 1040481) (lf 8560036922513145774088) (lf 1040481) (lf 1040481))) (node (node (lf 3691241495) (lf 116559171977274) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023577) (lf 756691602709479454) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 954873077803057210) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 765699907113009166) (lf 3162411) (lf 3162411))) (node (node (lf 105563922088088) (lf 112159850332176) (lf 105563922088088) (lf 105563922088088)) (node (lf 8412670172896167502018) (lf 774711501327269928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241481) (lf 1004392886252634124) (lf 15638241481) (lf 15638241481)) (node (lf 3473761) (lf 127554087092272) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 6567806592340562624548) (lf 1335431)) (node (lf 99517145063557) (lf 9371810759746200797200) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 810740298346299432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 1062972117538930708) (lf 16846250155) (lf 16846250155))) (node (node (lf 6198790635083801870468) (lf 10939531292) (lf 103365501976618) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 7084360455804573614104) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395921) (lf 109963242962996) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114800375) (lf 14161510456) (lf 17114800375) (lf 17114800375))) (node (node (lf 26939175837705) (lf 13087719478) (lf 130854501072976) (lf 26939175837705)) (node (lf 134702859460773) (lf 786460) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117012018828214424) (lf 7822320306140008218676) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3178761) (lf 855758701360300040) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929301) (lf 116559172075604) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211743) (lf 116558836432926) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852597349) (lf 918839883542921280) (lf 7852597349) (lf 7852597349)) (node (lf 3227961) (lf 87970862792724) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 8707664933691781955620) (lf 2483200005)) (node (lf 1035927981128999074) (lf 83566776254488) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893214411) (lf 9150449844055423057960) (lf 13893214411) (lf 13893214411)) (node (lf 1648386740300070990) (lf 1004400584444756004) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 104457765847088) (lf 11476787339)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771093) (lf 14227767354) (lf 134704738771093) (lf 134704738771093)) (node (lf 1121531563521933528) (lf 130856849883216) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 105557411708956) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056403) (lf 900819985864540214) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 738667308461096972) (lf 3375385) (lf 3375385))) (node (node (lf 10671579283) (lf 79168729743376) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 918821190502924318) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1117002666804510792) (lf 16443547845) (lf 16443547845)) (node (lf 3375433) (lf 846774596413046804) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617368583) (lf 774708756306296856) (lf 9003056033251550101540) (lf 2617368583)) (node (lf 26940786647049) (lf 6641584554839210524696) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886871693) (lf 98967589650476) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 1004407181648838694) (lf 16846332147) (lf 16846332147))) (node (node (lf 95117487743109) (lf 810740302842593320) (lf 103366038847538) (lf 95117487743109)) (node (lf 1466419) (lf 1116976278525444120) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 113263388508236) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 87970057486344) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235091) (lf 927841589735833654) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 1144024264971190300) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832804045) (lf 9371873831031705026614) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 855760899175546892) (lf 3178789) (lf 3178789))) (node (node (lf 105014166282383) (lf 756683908678221840) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 9371900839435329765406) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1004380791356112904) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 801730904363253796) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79790579942186610048679940) (lf 107212987154460) (lf 882808892198256678) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 774702705234247704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 954857684640153644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641205941) (lf 122607492284464) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 87420906365063) (lf 810742501865848876) (lf 129754989428792) (lf 87420906365063)) (node (lf 64324987412517) (lf 864783491727163420) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 7527091336166825705524) (lf 6510288981) (lf 6510288981)) (node (lf 8523620417) (lf 103363220209672) (lf 8523620417) (lf 8523620417))) (node (node (lf 12282175639) (lf 139648916504634) (lf 12282175639) (lf 12282175639)) (node (lf 94300641405253634983526424) (lf 9150341752166807830558) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 106994141370981130044981282) (lf 1144026463994478650) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 1062937482520002574) (lf 3178801) (lf 3178801))) (node (node (lf 319523) (lf 139647641436176) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 100066832859176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016073) (lf 1004410478438940684) (lf 16712016073) (lf 16712016073)) (node (lf 3195235) (lf 12617777208) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 127555966599272) (lf 90119)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 116559507521576) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 122606285078542) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869320014209028) (lf 107214463729692) (lf 1098981674312433702) (lf 79791760605869320014209028)) (node (lf 10994520700901422022666) (lf 10201022488) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1071978770998050958) (lf 9371846803936382615596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1117027414004367540) (lf 116011630624816) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 927820697673220230) (lf 918828892922937388) (lf 127550328799288) (lf 927820697673220230)) (node (lf 64324987297813) (lf 810742494416699420) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967257) (lf 918833285130829876) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 801715505831755784) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 11585104749883086422042) (lf 774706001218994206) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876131) (lf 1117009263874179130) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 103363622862862) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3375481) (lf 9002776810074652622884) (lf 1335443)) (node (lf 8412490009117514285188) (lf 918813495263854608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 7822239234749645635624) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 14966587440) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7379454317793767399556) (lf 756694358199435294) (lf 103365502173226) (lf 7379454317793767399556)) (node (lf 59926672416805) (lf 9371756720948718764056) (lf 59926672416805) (lf 59926672416805)) (node (lf 696403) (lf 139650057355316) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 122608298721342) (lf 17114783975) (lf 17114783975))) (node (node (lf 10035389090457605750792) (lf 13423108168) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098981675319574676) (lf 900818886352863260) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 614427) (lf 9371864822732938641460) (lf 614427) (lf 614427)) (node (lf 3178765) (lf 1098953083654373384) (lf 3178765) (lf 3178765))) (node (node (lf 7969714099905612644488) (lf 136350381572192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705567) (lf 810734798238023710) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693605) (lf 9371873836529263165504) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 738671706507608084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 734173610343907344) (lf 1044925280483213348) (lf 11074084997)) (node (lf 26940786663461) (lf 6346391613663047041048) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 9150485872852442087464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718415) (lf 122606553006116) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 927831144039825438) (lf 104466221613104) (lf 1155085)) (node (lf 1062952877763674252) (lf 9371810764144247308312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 112163071557696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905574121688) (lf 846753704886501384) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 7748434236364146507923) (lf 98966986031156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 136347495383068) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956932425629850) (lf 1144014369366425654) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 846767998806310924) (lf 3391773) (lf 3391773))) (node (node (lf 1279072873654468628) (lf 6641539514444890226704) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1441187619047669808) (lf 1144001175226892318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449927719) (lf 1117004865827766348) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 882808890990297108) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 819744752580083736) (lf 855775192826642470) (lf 10134610055)) (node (lf 31339370061833) (lf 7822176175558769311768) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062970472097464516) (lf 11543511084) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 116011094589482) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 92369915953192) (lf 103366039044146) (lf 7527046280383705464964)) (node (lf 133602945179827) (lf 10603446300) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 116562057658446) (lf 1728711) (lf 1728711)) (node (lf 140204310388927) (lf 738665109437841416) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954846693886673028) (lf 1116999922186387510) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542169) (lf 136347495694364) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 1144014369366736950) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 103363488907276) (lf 3326245) (lf 3326245))) (node (node (lf 8191210140627843072142) (lf 774698307187736592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 6715389554328785485864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757233557544) (lf 122604673761288) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391835) (lf 91270202982438) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 747687701318516772) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 864770297587777552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 6715425583125804515368) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 122605076414478) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370119) (lf 13086703644) (lf 93462246850602) (lf 110511187370119)) (node (lf 128654404575394) (lf 113259898847256) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750412365) (lf 954857685445673004) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 129757338239024) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 107213927219244) (lf 1098982775300456510) (lf 1187857)) (node (lf 103915996995749) (lf 12214255644) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901657) (lf 1144013269854797876) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 1044909887320424456) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 1116999922857476160) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886450348) (lf 7822194193255813709854) (lf 12886450348) (lf 12886450348)) (node (lf 1990891) (lf 1144050653250650170) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 103363622928398) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3187075) (lf 855774093315014692) (lf 872488965)) (node (lf 56628540137479) (lf 1116971880478933008) (lf 56628540137479) (lf 56628540137479)) (node (lf 1044945627757707400) (lf 954855485616898088) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 122608298491966) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033271307) (lf 10940039198) (lf 1098981674580869162) (lf 5033271307)) (node (lf 95119232770189) (lf 9371765728147973521432) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 116560447045686) (lf 1728659) (lf 1728659)) (node (lf 8121131113) (lf 129756533588076) (lf 8121131113) (lf 8121131113))) (node (node (lf 88520417976457) (lf 14228414548) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638441930803) (lf 1144013269854748700) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810635) (lf 954862083492184116) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 738678309214519308) (lf 3162383) (lf 3162383))) (node (node (lf 972865490711117960) (lf 83572547584016) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200686117023) (lf 9371756724247253647390) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 1144019866924875840) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 846767999343181844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 819744752043212816) (lf 882808892064038948) (lf 13221601413)) (node (lf 31339370061863) (lf 711652307900809240) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710733) (lf 9371864816135868874792) (lf 59928551710733) (lf 59928551710733)) (node (lf 15973843176) (lf 950352991003951142) (lf 15973843176) (lf 15973843176))) (node (node (lf 42334217805837) (lf 107212987695134) (lf 129754989428784) (lf 42334217805837)) (node (lf 35737416572945) (lf 918817893310365720) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 139650862661696) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 639585919246123016) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 1144013272338382900) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220062870) (lf 954868679756480540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321693) (lf 864791190456238134) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 7010528436916257636364) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 9371657637358869921808) (lf 1302559) (lf 1302559)) (node (lf 106115624304800) (lf 9150485867354883948574) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257863) (lf 9372062995410194464846) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 1071960075340202004) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 864780748853870616) (lf 846774597621006374) (lf 13356032135)) (node (lf 92919941079177) (lf 94568200896536) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 7527082324569524437036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564565) (lf 1004410480452206634) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 918841537642201128) (lf 855781791104483378) (lf 1171471)) (node (lf 1089970077883973778) (lf 86867861291036) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023647) (lf 14227865684) (lf 2023647) (lf 2023647)) (node (lf 1148553160883421374) (lf 747672308692598792) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1237015) (lf 107215269134394) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 92369580261406) (lf 66524279119897) (lf 66524279119897)) (node (lf 12986944728738600517712) (lf 105559559241786) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260711) (lf 1098981672567603212) (lf 3260711) (lf 3260711))) (node (node (lf 106113677910161) (lf 9664151568) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 7527046293573482151976) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 1062972116733624328) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375457) (lf 1062942981286101034) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 747687703466000420) (lf 1597573)) (node (lf 99517413531813) (lf 7379562399781945344016) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 7527082322370501181480) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 950352989795991572) (lf 16846282987) (lf 16846282987))) (node (node (lf 110511187435657) (lf 112161125400604) (lf 1098971775351783466) (lf 110511187435657)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 53331750412305) (lf 100067638165556) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800631) (lf 855781791305809970) (lf 8523800631) (lf 8523800631))) (node (node (lf 26939175854089) (lf 12080930868) (lf 1071964476071067716) (lf 26939175854089)) (node (lf 134702322573477) (lf 13690830876) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885001) (lf 864790090944610356) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 1044938476770623496) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252196339615170568) (lf 1144024269602144328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244535) (lf 98966650126366) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 900825485033406528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 103363623125006) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1098968476816900132) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 10200776728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 7527136365566029725736) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 950352990869733412) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 878301993499017246) (lf 103366038798384) (lf 11476770955)) (node (lf 130303739125901) (lf 83569326637080) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762089264516544363790356) (lf 12885426234) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643491687329514818043960) (lf 122608700489796) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87970662170764) (lf 16644333688) (lf 87970662170764) (lf 87970662170764)) (node (lf 65425170178103) (lf 100062001020956) (lf 65425170178103) (lf 65425170178103)) (node (lf 2056415) (lf 1144013269855109172) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 87970326118412) (lf 3522833) (lf 3522833))) (node (node (lf 3959660571) (lf 9663905808) (lf 3959660571) (lf 3959660571)) (node (lf 1144019871287656606) (lf 9150404802561591132190) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443613413) (lf 7822347338732888768584) (lf 16443613413) (lf 16443613413)) (node (lf 3260741) (lf 103364025516052) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 1116982327450206224) (lf 1071960076413943844) (lf 1105927)) (node (lf 57728185999399) (lf 9371657641756916432920) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 1116985074618466344) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 116011094556710) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743115) (lf 774711505823563816) (lf 127550328799280) (lf 95117487743115)) (node (lf 1369129474381414416) (lf 954846690329395224) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 581655) (lf 13422559304) (lf 581655) (lf 581655)) (node (lf 1007725) (lf 666607517010395144) (lf 1007725) (lf 1007725))) (node (node (lf 83418980840614172431630340) (lf 900819991971561526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 927851479636181020) (lf 31339772813337) (lf 31339772813337)) (node (lf 761933) (lf 9150503894947532996662) (lf 761933) (lf 761933)) (node (lf 3473695) (lf 855760899175481356) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613777367054) (lf 7379454313390888255504) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1597507) (lf 9150512888952648220702) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1144050653250650208) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 747687708834709540) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133852274697) (lf 1144003925751349272) (lf 91264834273318) (lf 40133852274697)) (node (lf 92919873962120) (lf 7379472332187444281368) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929465414) (lf 819749694074175532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641320629) (lf 1071972721200316458) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9961593089371192508422) (lf 1144021519011135528) (lf 107764756545592) (lf 9961593089371192508422)) (node (lf 31339638579221) (lf 11274616860) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023575) (lf 17046683744) (lf 2023575) (lf 2023575)) (node (lf 1040449) (lf 846770197561163784) (lf 1040449) (lf 1040449))) (node (node (lf 10268893331) (lf 116561319460922) (lf 10268893331) (lf 10268893331)) (node (lf 66524279021593) (lf 7379454321087469649950) (lf 66524279021593) (lf 66524279021593)) (node (lf 942183) (lf 109957605818426) (lf 942183) (lf 942183)) (node (lf 3195179) (lf 87970460073998) (lf 3195179) (lf 3195179))) (node (node (lf 105563922088080) (lf 116557896908816) (lf 105563922088080) (lf 105563922088080)) (node (lf 7822338331541218279556) (lf 9150359772062875484200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241449) (lf 950352989259120652) (lf 15638241449) (lf 15638241449)) (node (lf 3514795) (lf 129753110380592) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 765702100364902436) (lf 1597575)) (node (lf 99517413499013) (lf 7527172381168909221904) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 9150395800859894513704) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 122606553661476) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379382255801213173892) (lf 13087014940) (lf 855777391849963562) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 7379508360984463310872) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 113261777895476) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 14966816824) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361882121) (lf 1335354) (lf 1071984267280367720) (lf 44531361882121)) (node (lf 134702859460757) (lf 16643981340) (lf 134702859460757) (lf 134702859460757)) (node (lf 761931) (lf 9150485879449511854132) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 882780299124572168) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929289) (lf 116561319559252) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956087) (lf 10603986974) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258181) (lf 9150503900445091135552) (lf 7047258181) (lf 7047258181)) (node (lf 3277113) (lf 103364831641620) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 9002812838871671652388) (lf 4630683653)) (node (lf 1035920284480454790) (lf 864774695634042904) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 9371810772940340330536) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 122606552809508) (lf 17114718443) (lf 17114718443))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 5369167920) (lf 13624270987)) (node (lf 130304812884109) (lf 7527136356769936703512) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206549) (lf 786490) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905708437736) (lf 1062977070374420584) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3422724115) (lf 864790095440904244) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 109955995090972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 918834384642457654) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 846766899294666764) (lf 3408153) (lf 3408153))) (node (node (lf 10671579275) (lf 79171279880208) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 927828389891883038) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547813) (lf 1144024264971386952) (lf 16443547813) (lf 16443547813)) (node (lf 3408201) (lf 9002812830075578630164) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 9003074047650059616292) (lf 9597689991)) (node (lf 57727649128485) (lf 6715371531134182948888) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629957) (lf 100067101294636) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662515) (lf 116009885630506) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787525) (lf 810740296400142376) (lf 855781789896474674) (lf 112709673787525)) (node (lf 32439284441139) (lf 1143997876692320280) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827033) (lf 116561923440716) (lf 1827033) (lf 1827033)) (node (lf 8523735103) (lf 855771899257929736) (lf 8523735103) (lf 8523735103))) (node (node (lf 99516071190661) (lf 954863187500105782) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 112156629106716) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832795852) (lf 954863183003811894) (lf 14832795852) (lf 14832795852)) (node (lf 3195173) (lf 1044912086343680012) (lf 3195173) (lf 3195173))) (node (node (lf 105014032031887) (lf 9150341744470226436112) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 1116979577060327454) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 122606285029384) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473751) (lf 90170691354660) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79791760533807327459983364) (lf 1335324) (lf 103365233737766) (lf 79791760533807327459983364)) (node (lf 127554691580040) (lf 9150359763266782461976) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405532717199) (lf 94564442914860) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641074869) (lf 14965735472) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113809185431687) (lf 819749701120606252) (lf 130854501072952) (lf 113809185431687)) (node (lf 64324987412501) (lf 92365419511836) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 819754094670823476) (lf 5973385289) (lf 5973385289)) (node (lf 991329) (lf 855758700152225800) (lf 991329) (lf 991329))) (node (node (lf 10671546515) (lf 139651063988282) (lf 10671546515) (lf 10671546515)) (node (lf 94300641436780481642561560) (lf 9371702681051725103134) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1892581) (lf 954876376337989690) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 846766899428884494) (lf 3211569) (lf 3211569))) (node (node (lf 352291) (lf 810727101656629264) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 11274764328) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 122604942393356) (lf 16712016041) (lf 16712016041)) (node (lf 3178857) (lf 10738073656) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p29425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fc2ce86b30ce6454c40f88311001208e7808157048a09c477985c7078a454440ed18b05b11e1e101829708be3b24026822b1e1a0c3c783831d1e4e1d0c76b810f0f0e11240764787809a37ac09f86590402055c06a881d10461c24790878704e20b8c1988ef29bd712c42598f1f18df0f6c23183fc90471acc2ce865902ae091406a87130ce61edc40f8f1f0e1a118c4009180903b1ec43db8f1f08c603b23dbc3d90b5212cc1f547438406014418d822a88bf0a5c780829b0e863be222dc45f08b6151a3a1c61504060a3a0abcf010406055c14b8743044e0134764829b230e3be23a1c157052e456c78f83d901aa3c042cc85bb0b7e3c8c79382a9053a3b2477c8f15009a456405b831b061e3b5c7838f0d01d612cc01f84490e260faa39dc82f0f0d1c6e38d87428e731504236415782ae3c52396c3db07f9174e03784f88b471edc40b882282af174c7938f01040637ac396831b1dae3c340ab804d0572089c8ad85b51e3e3c8425982690d662fcc8b68bf682af1cb4786830f1e0e0c6c76b85d31e4e035476480370b46456c78f83d90b5212cc38983eb0892055c22b8f230b76056630a863482af3b242d1915b1e3e174c79385a90e5a0c6c76b803707b212cc06a830f1e0e3c3438983eb027e196478082031df231bc2dd8227001e1cec38487390efa20740ab81590ce6032c1bb837505a11cee056872d06363b5c1878f07027e174c793865904023c3406a82030eea1e1c14582e30c1a0cc47928ef30baa08fa389c13f0cb208043d887b70e121c4c3c3873b104646541714c6f9e3e3b244088f228b471cb418d8ed7006e0c3c783813f0ba63c9c32c82011e1a035415682bb043e088477c8f230c1602b42d1828b0eea1de438487110e72202440e878b05c631bc22484571e3e0f6c1fe84b1232b19cc1b1815698df189c791472d8ba63c9c06a91851e3e16a439685bb1e464564764846b08ae31bc15688111df14566101804d0572088a408c60b03fe4652396c5d31e4e461478f85a907b2080c1128229055a0ae415d802d00a23be47648f231dae07fc056860b08ae12cc14583eb0eea20bc3d845d3840616fc2e98f15063a0ab4112472780d208fa38bc8310efd174e2df82030ba6089418e8f148ba73c5477c919b1e46182c0ff831d057246147648f1f015a115c2d2881081ab174c39682970e2e3c9c8cd80d48e2f0bcc2e98203233a08a40288ed7009a3b24016872d052e461478f83d922b216a478a82ad05763be47918717015a115c145916b0e4d467639691990e5a0a5c2e985bb233e3be479187170b320bcc8c28f1f22b2465605684571023189c40487090eea0a2a396c5d305e63c041018225044616ec0268f23233a1cb22e9c2f30406204478685d31e0e455c79383052329468e8cd8f229023456414b91891df23c5415c8ec9015a0aec79188111e1945fe138865490233be4305828b0eea1c243be917e8e331c6440851a1905e1da28acc1ff1df246241008f0705e6080c8ac91959dae01440a29194a33f4624396519d85523b228cdc2bb1e29466676482b91e29461610180550b8208a2396c0d51e4e0bcc101822300a2461476b47179e460bcc10186070c163be48c4822300220a4206acf2305e6080c2df8225045200b4026805500a23b2478f8ed701aa182c8cc40d59e46169422b83d90c4e203440787110e2e1ed439683eb02aa03540569199a3123be23b6c7110ed9465e026822a8ba70bcc10182f705f23b5c79380510b7e08aa035c3dd00d612042e9840aa32b08ac2c182ee8513182c14451938eea1c248c8c77d05a50a1e14b82871e01463e8be8f1ca31b0b4c8c5c769105e1df28c4c2ad1e29456610182f322b1461e0268ec900223c0410182a922de3c8a8c2c3051e19460e10185bf0cbe08ac00982ec850f0a1c1448ec90c160af47915181a2e610342f2517f848a3c041e282d2850f02b414d8286a2af080c8ab517d877e0b4a8bdc76b22f320c43bb5177870245d6783830f1e2945ce1ed80550b820fe28b8c3db00aa17041fd516f8c2a0a4a8b6c513099145ae4178774a2d31dac4188788a2cf45443ffc7690e121ffc2f0516580120b8a238c019052111ae238852f08d51106220846ca2c71fb439651618e56457e41287b4a2bb197c177515b840601542e082268ec320943b051599e1a0bdc1828f071e4e455e2df865f05de004c11547278e4e1ec406a815507d5455630d8290a2a709c418e8f211e4e16742e185e0a2a307fc02e8234a29f20fc3a8410982120064085514d80b6171411a513b817a185414a500d8baa183c32447c390361f0a744c569227510960fe81fb03fe4032210c425084213e2743ce891d0e13e28a5d12d03d210d60df802a885f10d4270842e8c33186430b8546a29314640d551478a3206b28a2c7f10bcf20d43e945e58bce15c42f25143838a1f544168748a283153c0e2856f227f1d1c41a87f084fb080c102827ca27b058c0d5513b8806122289cc66305dd44de7768efb04ae3c0a89ac61b052944ce0cc873d8ea220fc39e51318a3606b2421c7590fee210a897c6ab0b2d06be0db8382834b06bc27281a48947104c1f384a30f9f1ecc41887cea25b05fc0de81e8a24b159c0d99124a2570b7c19f5129813610c2893c2df061544961ce80b982ea074a05ac0b50172151a891c1fb0421) (q (ReplayFast.packedGroup 6 0x2f9e25391808eb3466c5fc8be90d9a1a742b5918911ae23645f287590dd614c432e91b117ce466436285b10d1546c619683a323611d660dc8567072a0eb45f380b905be1d640d787f70f4d2fae5f58bf4a36719dc33e91aca3630bcc17591af85be43925f5c70317d646241ea51ad8c7e46ae3218596a353146c0d451a786ae0cfa8d2c83f0fdd455628d9154837f06fc07c81e0a323140c2539190a3471a848cfc5170bfa1b1241ec83f107946762fe8654a31346245f9867f0721466e37a8bf4a3331a8433a8513075a1b1437586ef0b9615148a9519783721b342b3817505be0e8c1c187a3106a1d4c0e94833906a20ca3e9c567073206e40e947bf8fa620d43df516d8a3645b23eac82d0fa946265fa91890dea2fe28cac8351081464625c8195231f1f4c41a873ea3132bd45f481b70aaa129c33383910cee19f48ba8a590a0605448c0c4b922ef1f544168749038d45d634e88d711b2146c8b286c4a2db07b40bc81a8a2d3172c37451658d3a15ac2f485970da618fc374515582fa06a28a9c4a90cf618642cb51258e062faa793c7f70eb13c9689f81c69e4720d43a34f2182fa1aa41a54f1f8366449478ec1c71e1b1d4441f87449e0f1a74780c67f1df3144c3604ef38a1215ba108c04104213b862ae83ed09893b5e05b91548bb317642eb84f89d9f1aa4375410b840a17640854815840e2052764c5af0c69326e1e182d28eef1ddc418877f05ad278e2de84c10d1910862d984210c09250e3af88310efe0b52149c207016e0acc149428983f60e0415082889047145c36048158c2a02dc15b82928e2f0b4438b875e8e1f0cd42e3870e845f174411748038182151a240c313050d03b6104848081d303a400880ec8f73146c0d544718baa186c23882428eeb08243ba47898b7a1a123bcc60d0ed1019e081806709f11dd60a2831922b91da6058828a8e5307741d947118d42145c30186c28e1f07ec124823287d70f6422b83ea8e1b45ac3ae47098fda1ee2363d1a10eb91176075845d08ca151a202c40500551afe1ec84b307d1120600c80210486162c178445f8156044c06843fd8a2213e210ec053098205aa0abc62b0b2d042e037824081ab3c540ab89e3042e086410d821d04e23c8478688231df207fc22f824501aa3c0415d82b91e463b244a1860b0b3602b4408828b1e3e1dd4384877d10120b4c16a8627077e043c08984491e3a3b84767917307fa07740348511021610cc240864e850f1afc27186c6850b2094401422f80d2090a10ec8231de63be40ff8157048a3c3413f85b5043a08bc783833104661dac38687770f123c5414288231df207fc22f80d504061d0c76b813f05c615ec32c828b1e4e02b418e91971d910a164118ef922a64622117c157048a3c34779822f1e3a0cd478083bf10463be40ff821d04661da4384845f232108be22f80d5045e3c541878c5c845f08744118ef31df207fc22f8157048a08bc792860d050a08cc11a9151065a001c767828b0eea1ddc384870d0efa20548b683bd1dc207741db86dd0c710a164118ef91e4a18340ff845f0ed61c343bb9164845f208c77c81ff045e0a1c387828522d11c3e0ab88231df207fc117827f08be0a2c305864b1e4515e64188728845f45d4786421d9e1a208c7798ef903fe15d42bc821d19360cb4198822f1e0e45a43bc87110e1e3c5415c91811d9204f40a280ad001a00dc76b516990463be40ff845f22cb454c1454c9b843a208c77c8c9b22a702b48cc4c9b82ae087410b8ef30aea3c344118ef903fe117c1228f0105161dd43bb87090e1a1df43b5823100ae0174767918f22ee117c0ab824501aa3c0464b83c505a2326c08783ab020508760ab845f01aa454c10e8c5ca2a715dc0ab827f0b6a208c7798ef903fe091406a82030456454c78a830f0e863c1c76b9165027e001c8b451539e1a080c0ab827f0b6a08ac8a98ef2a2cb208c7798ef903fe117c0ab824501aa15d42bb828b0eee1de438687111e1a1dac3c5833122ca08c28c4c8231df207fc22f828b0c16468a8c3c7790eda45428c0c157042e080c17451779e1a055c4f180a910463bcc77c81ff08be091406a91771e0e0cc478a82bb1e46182c14587770ef21c34388876b0f1608cc118857722c945de4f191771e2a055c10b80a90042208c7798ef903fe117c122820305763c8c305828b0eee1c343b58233065a0ba28bbc0a910463be40ff845f0aea0a2c8bac7750e121df478083c522db117c0ab824505a63c028b4c2e322d208c2383c7070019278e78688231df2117c06a8c5d18c245dc78e8f01078a318c78a83c91dc1208e8c4845f1e02208c05b80bd1d9204d4767811313c5454e1989174904746244114deb82260b424a1cec91e460f6c78f846b08ae250a40fc1fd06620b82385c70b0019117e780845f0b763c8c14e8ef90b020a5c10182a91d9202dc149445f9e2a0a5c78087431dae117c0168037007e3b2478f881f1e460a746f5481f88c603b4087881e88bf0a5c780845f1e460aa414e8ec91bd73be405b882384060a323c3c8251019117e14b87431dae0354101845f1d920134115831d061e3c9c7838f0d1bd61e1c40f844908c63c7c2d487130f6d207e3a18ed7009a080c115831d1e4e37ac07580b701663be4767831d1e4e0c3c78386591e1a055c12280d50c6a183c79288231e42) (ReplayFast.packedGroup 6 0x158c23c44b9894e12e225ac4a7096907662b381d883a3159c0e841d78ace075a370c5650dc111f62b1847c88ef158c23b447b8ac611ea109c1fb042508360fd820c8f531ebc3d447958f5e1e523f3c7f70fcd1f863fb87e08e9b1fdc3a64721904a1c823cec8250f391fa641887e88e1720c438547b390621eca3afc8310ebd1ff6418880a8e6b206c39a47dd905a1f723fdc82d10551e4641687908fbf20d43ef47c7906a1f1a3c7c8350f1d1f9641f87e48f4320fc3d047ab8f5620623f6c7ab100d1eee3d587ba8e631fb439847238fda1c8a3cfc8170f3d15f6417857c8e0f20bc38347eb905e204a397c82f0e5d15f63fd857c8fd31ff42be45298fd614a23f3c7e90a511f963f285288fbf1f9c29444db8fbe136a3f1c7e309b51f763ee84da8fc31f8426d52418b8a08de0fe8236a47f05d40e9c56703a548f6284856f8ac215ba261c5110aba130a91dc17903c545a62b59168a473146c9025175841245d23dbc03f0f6d08be102822e8ef307fc3bc4727840a1c9a76bc2071dad44ee103913aa2bb08248ae5157862e455a8c1c317230544e61049138a26b081c89a422b840608aa114c20304510fd61ed83f487f70f6c1fd4665895a19920a3c4af028d08961018224844f080c11342238406088a120c2050481090e1028242851b081c146423f840a08fa11ec205047908ee102823a899712a426544c589521312264c4a90991111e1ef844687ef0f6c1fb43f987b60fe2242c5690909102e1ee840a852b081c14a428f840e0a3a148c2070521121e2b48486890715a424144898ad21222245c56909151bc62b586f08dd315ac37446ed8ad61bb2177c20905dd0bc610482f085db082417642e984120ba2175c20905d5079e2b681e683c315b40f041e38ada078a0f2c56d03c91bae2b586ea8ddf15ac37751bb8d4646ea896c56d225948de0bb81a6a46b1b4c368864324672db4918c8d7050d07a62b681e8a45f0e54907522d83a2149c23c4ef382e614242b0819910463bca915c43d08d945a63539168a4530c141839040a44f1a7436086c5244b19d45b65223a38a1d4a910c1a9035a05748e641bf8ada06fa90fc1850695487634e86c48f6b189c3c3c7870f69486e2ad9164a43319c48fa48398fae20e290bc667050d48560be81aaa4271a7436086c50cee2db2414c8290d6d03e607c80fd0055474e287855b23a547d62ad91f4a42344940c8520f8ace05c40e9520d8aaa05448b251fb892647ea5f6c20317d9482e286807b22651f0641687c08e9f1ebc3a7520983222fac8b25207863e06a23c5c8250f1546563a4874103211e8e8ca87a2a40b1a8436252038d9e0e948cd4f3781963cda767c56d07623b3a900c56d0c8e040437484f3091147fe06f802a896f129c25b51fd819607228fdc40108392f9e2aa8be6a3f3146c36051f78d8a173c27c51f582aa2f9a8f9c69d0d811c560aa81c6801b00343f68714a3e316bc2cb51ef812e04e28f6c075033102e62b383a9017147ae04b81a4a373100c8dc51e98a32025c09d8139016603ac027804b085a45be27a81a68faf1fdc3eb47378f5e1cda3e4c83f0f91066e103916e8323066c2698190a3cf1af48dd8b6ca3cb129c28081550cda155425c44c38952130a770c4a91dc1478e27284f70d8146de28191b6a3c3420c22a8f46a3bf05e42b681eb03c206b40d480f923bd44de835826d226d477e0ad91cca3bb05440e344c78952131a8edc55b029e2fc48eccbeb0329474e253815123a5475e0db8bf0869305542aa866d17cd0d1e1a384f706912fd60b891908e8f1d1c5fa51d5894e474e33484b8a3a3156c28786692301473e04b91469053179c41451cd8122022401551cb8372472619f8383238f1e5c8e2c8350f45470e25383e30969470620087db907e1f6c26d51bf8d461a9c2cb47cb90361f2a8dbc151032944ae349835922552fde33491908e8f1d1c37f8bf6a3370b7c0d744c782c6131a5fcc0b500552fce35086c097e3053c0e34bef89ae064a5f6c5b504491d1e3a3919b17f12fa6282849f0add2bd616e834a8eb71ebc3ad4a599ffa402c1818fe090471fcc3a0c82d0e81208634f869b0b2d1d6641288208e8f2bd43ac869d0d822fd42b0851b14b2208c5f784e10a2e2fb45f8851317e615245f48ef30fe220d43a381b7236e071a5f8c56b09262fc421e91b98c8e120a8d2c56b075e078c2a286ea9047208c57a4751a34a1d42411c69d0eb246e44118beca37b1b4c3688596a3731a743ac86c1236e156427d851317e6129c1f184b70bce46e28ddc4ad0da219928dcc5590d3a1d643f886c109f6145c5fa8bed0ac212642b751b78d3a1d64360851b0a2629640a88bf2a36b12a42ae84c6a36312a426344c387da130a8ccc0c70391462625484c2a2eb05141745165836e071a892c1c717d73c8c39f4be5836605c478e81d2814f1cf40ca40a5814a003c0534b6d8be645923acc75917e923661d8834a91af19dc33e85968eb344948cd8bf90d3a15ac46b86ef075e1d645b648d7a3362fe45f48beb0d3a15ac33388d711b21d645b683af03da2bd45fa86eb14b2156c0db865d0a1246045f9867b23591d6657a8be9037246245f28bf30cfe1d625f2d19b17f22fa42ad81b90cce2fd427e8be702aa05445f28a590cee19f48ba51898ab6199c27d851b0a2629645f9918182a2))) (q (q (ReplayFast.packedGroup 6 0x27a67948ecb023a3dda20ec41d18c910ae2fe919f050e13cc33e8433259e10aa4f3c35723b527961c883cc9227053c969468d8c8e1a32488c7531e460722487c6370c9924268928192920f06cc8e847df8e9a1e9a0c8c751258905b603a819082d305b40098168883b2c1463187df083a1bd453e49058a2e17f4215441d94f6107448289072591107636581510aca29ec2aa84a712121a848cf86f5121e24346428c7f036e486c90c88190e8a1d2463a8667229e1f943e08741050e1b0464784370bba17fc2f485f309c213945c8874703de0eac03d89e70696107417384950b2e494c645490982a2155437a8c7918fe0e9496b881b13ce07bc5c848ff82e619c48c847df94f62c1463188ff14fa2a0453f885f10ba1554253869d14ea06dc366921914e2484c8cf84e114ee240c1d78a470fbe0eb495f8a728fbf15843a9914f0fbe1fbc21b856f09264b0c53c49038d3a1bac91a86ee91ff29ec5828c6311fe240c0a889071922474c96c87d8920f054437f8c951222244c2b08555094e1aa41d686eb0dde14c436485410da2191c6408c8d235a06dc90d87450e921f943ea8439096e32241f0862f08cd240e53d86a102a2240c487890d19260eb43758c8318fd240e350919f02a215544818c8725aa1d2479187410faa1fc425b856f100e104c4f4819303de05c45ca49038d420eb437586ef0a621b242a085450da61b44321890303e606140f4834b069e1c9c2ff83cd050e0c4c1c849038c8615840a88555094e07bc1e68391120606dc90d8be70e8a1d2479186670fca1f543f88287096e15bc32583e10896119c5c58907121249aa47fcb0511fe24160a88555120231e4648817306c62fda480c6ff18d123fe6318b0514f605442aa88ff121e243463c8c9318fe24140db8b9124d62f9a47fcc63160a29ec4f281f302a22fa447f890118f61a741d78c770dd6320e0db86d117ce2db490b4be982a215540b9890513d24b5464187491e4606dc3a087d50fe22f9c8db8193096e201c333835f00e60f846438be90e8d241634e83af0dde1bac321863f0da20f340b981510722240c0db921b17ce1d243338741050e46dc2ff92da920724144819232a5c72db414352e18ba2090a4f2c1510aaa043c0f789e525c22e5434e8b8724361d2479187410faa1fc40c984b70ade467c2098b88a5c305442aa92e311fe240463d926b25c14b8e0a8855525c2199c143929b0bfe1d243a3874106be46da970c1b3103148be91783cca4d71a743338287103617a42f9926aa5bf004404f52bda57a1d1296ec04d01c54b6e1af8746a5b31d3c90d8c7ea5af05cc0a88555036e486c40c87490cce1d043ea91b7032612dc1af807300ee0f843a38be919094b5690d8c82a4b3496423e519186ae4642969c357032947b61bb91eca5a346b437452cf80921cb2966c3df0a8d4b2e2df8682a5931bcc6484c958dfe1bd464a4a7f8dfe29fa963c69d233d4b162a4856ea587191c24152c1a29e1fbc40352bfa4de29d295ed14f24dd4aee35091f3075a1b1437586ef0cfa4ae62e591bca56f1bac37791f30d8a1b4c36892b58b9616c42cb52b3a37a1ba2958c04d04554abe2db860f0b2d49b6079926d08f54ab630186c4a4c70eb48de86ea991f06e493149e582e605c44f281ef170929ee9568a7b0a12323a956c50309fa29f2955c7bb0ecd4aa62dc83f88f9b1ba43758637072a1f3423e40b9836602e2953c1b303a54a9620584f88f9b1f343ad81d4a547162c34252a182f6028294fc0b301c54a762018482a53706cc0e352998c8e1ba294bc4f703514a562a1846ca52716f41fd514b8802452a948c51b251f17fc362528d87f616e4236528b80d2090a944c7510add4a1e04a81a4a50b1a743745283812a06b2940c5fb0b2d49fe300842f0502014c93ec5c10e59452604d9148a4f713dc0d652798f961fd293bc179035949ce93984b8a4eb12dc939c5e724e31fc42b7526f874606e491f526d8a4e0742935d1bd072a1baa934c06304f1499e79181c49047208c8a052658762078a931c3a7241d498602783f8a2a717fc1434befa2a612e220fc15322a6497a20dc7c10835107620f841d09662fba92fc55302a619c425c48d9830a1aa446c46ab84721aac2ed525d80be027a92dc6eb0dd20e5431b81d708f649663e58756a4af463c0c852558d4a0b9c33244db89b61f0c20e52538c82120a928c02102c91efe20f87bf0969493e8df86e8a49b0f84235447f8c3211fc223524b88061212924c17306c60662923c17103660742922c17f0055490e333922d8c461b6a346c43d09051a1e34685830d0d1c5e38b9122a443149c23c51818d521baa8a9d18f0325453602a85c10455452e21c8476a283153c91e4ef389e61b125f8c67f050d2fa628b8603086213cc3614be5880610aa41fc35f1de520d603284f890630fc48c4482f8cea454a416c563245920ae28a922089470f6425148258a36484a40dc56717c920662aa91808e270be438948178ada452a409c561228120462ad8bf090170a8c40848078ac22fa2108c5ad04211da60fe876887d716941f54471840e11c23fbc25922991ebe28a913c83ab159c0ea423183fa08c2171c20105c50b8610082e085cb0804172423583fa08d2119c1fd04650a2e0ff828a87cf0f641f343e987b20fa2107c1fb041d08560fd821488f3) (ReplayFast.packedGroup 6 0x141c6fa82b31c8537fe2b4856b0c3617543244c5b8ad215ac30d85cb0c9131462478e46984704bc13b45078a0e0ab41578dfa94ef02f489a45398752308a283c5070a7237ea477cc5b0dea315a29cca770a0e4cbc10b8221043e080c29c853509e215b429584df07160aec187831d063607d40fb8e03028e46c404b8089025a0fec0628dff08da37f4015845111dd29de99784f10ada137c53b838b06361fe253bc5071bf51fe60d581f48a0f0ae4741932f1d52141c3fc82170dea15a42b58c5113c203840958c4f091e384a3fcc2171811141e75493330572085c8c9933b0372141c1d381d50ea63c8c37a87f88e6f1cdc36247f994ee2bfa39bc6c10bd2235a283c1b90ad215ac27884df18b2314424b913d1856141c3f787f9229e1cdc0ea81d1024a0e040b880731d2a29b418a81aa8a0f15ac62c92c518aa4cfc283850918b629b433f92f8a27b15ac62c856918a2125c27884df24de1d5c8a787350fde049403992c518aa4d04284913d14d94d062b58c590ad2314424b933f8a9a15ba962c4fd25894cee10b856b1866085c37a8c30a327085c99f4ea9a6664cbc10b8ea9025e4cec8c9533f8ada2dec2b5933d8dea2dfa99dc5690ada2dbc0798c04a6732dfc37a8b7aa3270ae415e856b13c2277499c86fd13a93aa699793331d520ef405882b9057a0a5c99c81171bde182c8c9828aa6730ef405882972632182c7584eab93c21bd44ee4ea98ada07dc15c82bd042e08842b680e103ea13b427884df0356058c2e7842d1d6237a47558ea908261144620533780be041299ac48f13b14cce15c8e68a66302c498cd31905a14cbe6f982b91c591c9e2ea8726a65b00e41064ea38ad215b405e806902193a367468ea31cfe097c71f532b8a361b12994c30120b13a369948e8d04c638ea994c25b04d23922993c25f04ca3bea992c5170a36028a991c0bd05214c86037806909094c7e2e1931ea63702b498d531f8b42491498ec03922454c6e30682d5263329ec145518b80ba171416a918b04694c5e2b885750c4d4c5604093138f761c9219fc357067d4c4636683a30ab606cc91f87531e46471441981c9070a4c3e15186daa61b197c17652e5808604a4972530b8c8a101c24153098aba10f4317930787e2119a982c4270b6601241fd52f98a36058c8da92f909914c0e0a180bb00551d4626784d70ade1d440e95301830a0eac0f781e6a5ff1a4c2ef86b6834f14540488161034d4bf67aa902d0556433a97dc28f052a02dc164481f8cb2207a97cc6a102fa4bde36181ab25eb01242d9842707f14bce241810d0269426e157804d01d53bb61b6835906de297a775ceed208e406412a8eea9ddb3bb412482611de93bb6787824b20f13b9600a802301c53b8e772825f04a609ac7714ee59dca09941268eec9dcb426c77252f1a0a63da415290cca5df003c00d8166a5db0934129902ca4e716ec113527189fa49ca0f1c1ed03c5064627e8190a42f16fc11247958cda1e528c8c29f2055438e85a90bd0702423a82fd13f039140de79192708f2b47940aa87d90f2a0c32813d02720be0a7481b50b98c360a3a84dc259201d42365d69217176d40f60b990298a12464280ed01d205242e414c903ca0530a741509028a03b426c84682a7203940fe81f836306b22a0a81fca8506de325a7d2d0e325da40fc1828fa4a5db0c0c1808fbea1c7438c7dd830720710d262808348905319b441452eb8b760892945c04b02d531fe2ea928a839b31fc0648a108387070c29181cca5d311ec28fc51f0add4b9e37686ef0d4e46f207cc3af01f14b9605980e4a5b702dc07247dd8b0e00542ca81650d0a46c2292c7570f961d542b380f308021f742928478a5af143c0ca4663a3124b5c8d8466185d6198c33086eaa5b346c48c4814525af014c0b252d58de634da896c5d90485205e896818303d2205c2a184090909060e27a8183090a4b4e222802aa59f122424384f50a8607a2770c5111dc14b26288843281f348cc07c44358b5e09ea07cc0f92466079c0f2818308694afe8df86ee8117024c045802a971701345c5526b8166041a92cc6f51a71494e323843d0ca6120c2f685f709e64aca924c6470ca549162f187ed0ecd03fe20480ff090948d61539022a46706f40bf81e295c31bd4570521785be2f128ecd2ab07cd1f8e3798b688f330e8c0ba87e303721e6479381d8a38f1e4c25c51c1a3ca05543c95191829e153c8ec91d6991b1f8c646926ea2f305cc0b88ba4a257060c922512582e605c45754f7789c613948d24ecb875e1baa64ac4e30dd5324e2b191c089b7158c20084da9053140441484b8992306cc9074c858a1e01dc92447e382ea32123d4c7a90fc51f5e0a987d6991b3c9c3cc4c8ba4b20762643c6ff176932161d1912a8e571d8439547938f26449a641c6f30dfe363263ccc79190a320c8484c8585320a947a64c83853e3d5263cd02d18f24082640c299054e42aa63dc2a1219d31e614d8f3e98ef05040c44c7580a231a62df822a97eb15245fa40a782e2029c90745cf80a61cb22e6c5cf0b9a13e25fbc54909712fa627e850309fe2b225c5c5bb057a08aa540c56d0ad60eea53fc173032929f61f184b691ff37443798dd28faf154c47f478d907a1e323c9c7d70f250cfe0b982df074a1a5c90191c7067d29ee8bc877e94f306dc53bc55b0391)) (q (ReplayFast.packedGroup 6 0xc8c19281490cce19fc46b8dab0be249c41408493013236621cfc0051c590b965aa86f516a10a2600282e505123a9c2b684ed07420e7c1cd8bb089db15ac2b684ed1a8e0e645dc44ed8ad615b41cb839d178d0ede0028ea685cb13bc2788df506950b862b681f6851315ac2b683b6843f08fc00f8596800b13bc2b584f10ada0e2c002821f042e0c3c18d82b31bea0d2c144853907320e6c5bf42898ad215ac278856d09be0ee40848e2f03ea04b40d5421f85120e2c2b5856d1c720e2c1448e3b1d2a00de2b5856d196e2e6c1d38cce800b083c14482e11c1202ac1c5829705e615ac2b68e3b043e16640008005006e385474a831f06220b447268e3d0f021df432c878b0e5e0b8c17280f5065a0e8c75442e187160ad610b82b3056a15ac37b8c58856b1c0c159c56b044330fc37a8c3a843f087c144838b041e0a5c2b68e091c76378405585991d2a0b443bf85791c3e07d40fb8097012a391c61a8c3b0932034a10fc289041e0a5c03982b501560444159871f0e4615e43c280d3043e38ec74a82d0843f11241c5820f09e215b429584df043e088415d831d063606ac8d881f50e5a38cc22b8e30856b0a241c584f10ada137c704831b035607d470342b380e60a241c5820f018e15ac2b68059022201f40c581f50262387c10b89d513ba1bf44f04289856a0acc14b820f07160a2403982f3265a1d7439d84f10ada137c730857305c21fe471342b585660bcc14b820f265a1d94391875d234200e4105838b05120ad474883c31ca213b47518e0c89db15b402c811100fa062c0fa8e268787016c62842b58ad615b415a83b91d090ad60398b6f18b637fc13d42b385e60a5c107932d0ebe1dfc1c585690ada0f0c15982b50152141c16a42b3856615b408781f71bbd0ad610780c704160ad4311838b00720bcc14b932d0eca458c16283c30ebe1dfc2b5856d09da02f41dc870d08aa16647028eb28b3315b42cc470d8ada034c2ccc10f022607dc70344ed85e64cb43b29163007215a42b684ed01a6141e087811303ee4cdc70344ed8892115422b8eb725ea012475d84ed081a0fe42c0829489db4c7c89a8ebc8787083c1c5803905e60a5c996876522c60ad46f284ed0786115474543c38ada0f0c06944ed815202ac6ed8e0c865f031c14182c4856b0a24747820f05120ad405682f3052e4cb43b2916300720e2c27684ef09e215b426f8de50a0e034c2248e2703ea07dc04880971d16114c9548e8685c30bcc18f83111cfe3a4c73e8381065e196417045078ada0f0e08781f71c4d0ad674782b51cc10ace3af877f052e0b52144c2f3052e083c996875f0efe0e2c1448c9b052e4cb43af877f1c310a261c58df4841f0a5c179856b0ada141c2cc838b05121e0c15f82b3078615cc10783b91d6915ce6fa8e84841f0a5c15f820f0ebe1dfc3b387190eba45ac15985730c160a2c05880a90b4e0b54313810f089203940078043128637722b9c56d0ae50f0e179820f0ebe1dfc2b6870d078615ce16a810f03ee38921e1c2f3041e1d7c3bf875d22d60f0c6f8917d1bcd0f0e1e1917d1c1d083e0fd8211041a083c01e85a10b5631021e1c2f3078615cc305820f0ebe1dfc8be8ea48e1b37947478e611be2169c3058e0d041e1c341e14783852e37e43c1875f0efe37ca4a1c5690ada02a40018105041a043c4a143c381620a2a144c3c31bf20f0c28382970b320e2c15f82b31d1e39846fa8e850c16169c1798033041a1d9c38c87650e461d748b5828b000e189c1448e7d0622386c73f818f010601f42068db91d150f0e1798507052e00cc106875f0efe16641c5856b0ada37cc1e183b91c3315b416a810f03ee38ba1e1c2f3006608343af877f0eba46841e185690ada043c08b81f71c0e02cc082805700d2388411883351c51381614b83c387860b426f9c29705aa15b408781f71be537ee02d82369be315a42b680b31be1376e2b4856d00be04322ccc2970a0e3a0c6fd82f30b32376c7024c418b4e3102702c2970a0e3a0c6fd82f30b320b4c1de856d03ee38b2700c3bf1d3d37f6306828a9b7315a4248c49d0922126c6dc4df182524cda6edc10f05a9173e2d085c3248a083a2ccc1fb052e1e043be876122d60844106820f000600cc01e85990ae616842d585a718820adc1458e6f1c3239ec23184c10b9d31066208ebe8f07083410785ab1c0a168470085ad1bfa00cc01e8ddb0f0637c2701c05d18a137d62b5856d077137be6ff82788a7315ac2b68b750a7230ca5b7c56b0ada2ffc60683a716dd31066f78e1d1d823ae43c1c4c12609141e2838df51c0631043c14e3987723912620ce3b1c7215ac2b683b91c8a0f0c62086f5199538e61de838b1c720a5c2b4856d1c760b0c3258e4b0c1a39240848e0901624c6408d8e469c93183414b85690ada043c06b931905a2001c05887811c121db408680691c6a31462e38234988315a42b58c4101c233dc6768c5119c931062b4856d021238242b4856b0ada2e8c67680f313f91e0e2838e491bea0a5c1798c41031644f41de8e3f0f0638ea89ece4909da15b426f8e1f03ee04bc6f082811c8e10cc20b8c029883387c2b68c4103e6310e09782808f071ad43c1837e988339242b484ed0ada137c70f81f301c204bc72384331bc2105c6228c43091e3102754c3b71c891e0e169879f0f053a561e28e3e9c07) (ReplayFast.packedGroup 6 0x1ba28a5c48d22953af62a98ebca4cb323459b525f81c204ea20dc41b0fe51e2626287892361493e1f185010aa212d2924c601050149163238ce8a29305f48a444478c3e111a91bd11108ae3d9a399c4e90dd110161ee8404824f1ccc09351fd8d521ba2038c40900e147b614182c0a3ab191c24351b98b0e165434251938b0218c414a82c4a31701ec0cc517d8c6216fc162516f809a3a5289ec57f254544a682090dd05f63f0286dc5850b261a1286bc277045e0a02861c36119fd42ce059810301cf003c07350a38166426e02f8102a12f025c09d405580aa49f21c4c3f707ea45cc02485b305010806028822883ff07fc1008388a11702cc0815027828a0bba7d6c23b047a01b42ec4eeb81860a52771c203040e0b02760cec1074e0e8c6b34ec19b1a0ea46a14ebf842e0b2275ec50123a93aee2dd82289d73138c272834a9d6f197436a4eb580be0272759c3ad230106061a3834f03020bba756c5bd009e1cb2754c6a90ddd3a9e2db85b909953a9630a828e9d47026493f4ea18b7608aa74ac5bf04513a4e67b83a7197d3a4633382dd064d3a3e3238e1b2492150422185f5249d3a2e74582808d4b1a942ca858b24c53a361d683cc9d1749a404f43cf875a0f3a743c06301413a162df86849cff080c1914e7d801e00440814e7b8bda17dc8de4e5d87ba12ac27c4b579cba123c5ab4e6f81ae03740154e618a2a057491b4e5d891a12645b14e53a04e394c15382992165394e86d82a1212d39462c085890c09393627192969c970824102834c9c9313a425682ef0699381e0be8e070359391e86490d309663eda722d0c9219611448674e4389c245ba702c0971c0a37c271fc05f0086028244cc899113600aa71ec88b111200aa043c163250d02160428001010d22de0be928286570cac191865f05e110be45a88b700550236046842e9c77150c0f04a7d8aa229f210fc205043d173e12f85ce9c730d8497f4e3584a6462a719c55923f9107e281841e922705cc4894e318a1e47b223fc52f08fd38be1c583cc9c5b098c993481f85f2207a714c54924e1389e182932898f70a6463d4e258a9e4a6a706c56b1c1913062de84c083c705e40f14e21816e426a70fc18524c93876281925e9c3715ac8dc421183f608421f5c03b07d5386627e854924e931d61908c749c2b1224243840925a51a9e35386a3237a46b437643fd89520ff223bc493080211da709c54708ff02fc23f4e0f83d605e40d681bf2399263e38186ff131d383625583dd0a361a7427c4e09a1fa3d6c22b90f6923b0e8c48e4e0789c60d32702c58d0b0a37843024e0187160f526ffc69d265537e688390d7049e422a6facfa51f860bd47d64df39dc63baa6f8c3db07ba14642184def8bfe09fa6f6cde921460a9c8474de985320a848614de7a5f60b0a6f2c51907b60f743009128996f15ac25583dd0d5232da6f0c3db07ba025c28c842c9bbf3d4c7b0829d1e9537761ef83dd258524161ed83dd1209376e2a4905f258936e60db88189b57144c2624da78a3612ac1ee86a1196f05f427c4c9b82f246a263bd141227e475a0c8c19103a531be0c2834e98b70eb47904c51842e0a02620c5172559111628d91f281f703ec2228484898313041fd4c3598ee05040078164973717c494048198a06206230bc5cb0c2e165a5b7c0bd16d7186c1484b55809e16e46374a1d801e004408647f78bb6165a0fec1fd0fed278600a80ea93ab013493949438b6a013411349258ba208f2421c5b10c09202e0dc920e8ff316d413a878b808e089a1cdc27307351e163b2872300f91e0e14d931a8e5f2d9c37a8b6a8e3f1bd46d6471993221c3637a898a8a7303cc70343b98b4a202a1cfc13f05c50e6e2e8806304810b46305828a800b15b42b582d107160ee40028539073613bc27884ed073e0c3c1a546c78baa08f2168c2d100091666034823a8ae704b41ea43a1943a1bd450c439b8ad615b41cd8cc307422e621cdc56b0ada0e641cd8ba2873f09147428ea1049e099c134839f1cb915a638186f719ed14e62b5852b99961bd466745079c863a0c1238e5a843f174410f44ed9d1a14ac28384ed1cfd14ae74682451c7638fc12782671c6a083c6f04507848a091c12d825d1ca6083c6f344ed849209841228e8d1ca2083c6f243b780c608fa1cfc23d047617440318dec85c3018c11d42d19d3e3a0c168824f1cb50b461228e831d3e099c1348de91d5a083e03180378ba208fa002c005006e1bd460440378ad63032002c037077a001410780c7052e0bcc10b82c905820e7c1db82e1265a1d7c3bf84ed1c1a0b440908e1289db0b84996875f0efe0ef46f582e1265a1d94391875d234200e4063856d1d22380c72882b51bca044402c807d0316389c09a81f285c30b8470443b79d4602f46ed827685c3392c71d83bd015637ac08987810efa1dfc3b687210e5e15e47018e35056a378401780590102034c07b848d1c8d0ad613986528567210c370428996061bd457f40ed8d8e380a01bc0051bea00dc1db8e011d0500de002820f018e0ad416082c905660a242b5856d124a03b401b83b91c5d03b630a82090ada0b840fa809504ee0a042d785d10b2e0b9c0768294873f192c6f7428985120acc1448ccb051215ac2b486f51b4e001410780c7056a0e7c17082c1040e0b2430a854d09da1bfc6d844ed9322)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee653c8385018e0a0c163538b875e07b40bc81e32716079a9c6d38d03cd4ede2ad936e835f1b340d75279a4f215ba9dac06f047d4ece5b686d1250906560b983630329106e28284010926106c2b753b18b5e0a1a9d7c2d30f021db47015187a30e1da29d6c69d0ddd4eae75384cb2362118c2889260a7533e7c80583051ff94e9e2d983fa8d7f114420983e68b4712cc35f85a30ce534e6319846a935334e468d87051a6d263e4c7898b0e0226a2202c42708094e969d28cf50e02332a9d2c7030dfe33329d1cc0b0dfe3022076c0ed04254e8600c8011014143b615887f8860f3fcc1238fe885ff0c1c7d4905905fe40ea183c3071f7a0bf47e84307860e0bec876539f97be1bcc5f0539d95be1bcc56e539b8dfe1bcc518536d8032004404e42158b4e08543ae916b0c161da2950d0c9209e091c83e52578cb20b8a3bdc5ab060e00f410940f781621de407b87310ef547be2d082129bf70cc46fd51e98492084a8a3c235000e0a2a378c1850de2425e2a281e894ff0d7453f451983e21cb48f444058b661812047c519080a00ac047842c9d47152c24e923c9cc304048e64e0780be49aa702c1bd03c12f8e0a992571c39269e0d492a10349259615c894291a3006c01081068f3307c41e9472d8e5a07c404b925f0f323a8c0d2472d8e5a07c470288d102ee05ec737909691a307c48e748a18dea2f8a396c79903e2025c92f8587002a1cb404b8519228e13d4216479983e2025c7308209040a425c8f780c701de1e649b68e070dfe259446888a1036605d42a7891103a11e660f891ef01de025c73089a7040a08240d2936d1c0e058c4668961128e1e644bc53998406081413b4e619bc239829cac97b12c626a44a48c8d119d39860f880971cc24e54737817b239d34ae6ad8d81232e34aa9cbc0bd05294e560f89096a72732fc6468ca2a7231bfc5cf51eb83e247aa7fac28104f2018c1214fe39fea3f8a6fdd1a10e7637ec2bb82e2a627167c20a808526260f9a9c7cebb058e088a8d2c1ed02f21a748d2538ba34a138c9c5538d8a364e2e0d681a900be0114981527d840649f41145389808e4e1e2da8228a70b07b41e95383895e12a40b553818cbe0baa9bfc3ab07a547360bc81bf03c204e40de91cca06f155c065903714f108061908200a6fb0164017811101014bf63ec874f0385400697e9000898f1454263537ba1da416417a9100a0db0b7c1aa906ca6f3154c3ab52b7875a1aa428992b6a6ef1a2c6d58684a63b097c98e53758156034a9b9c05d04694d4e815904704a640427f1cfdb1fbe09a47f14fa79f4e0bfc82552fda6a64bf41528f6aa6a70aac1538f54a00341549a992fc9feb3fd412f825b20013fd67fa82631fe14dc62ec92a48c3b1874147536f829e206a9b6c17903da451a9b5c4a9095a1a2a378c6a90de14da627a81e083ab1fbc0ea5367882a0f9a9b2c34118fd4d8e1588ea0a6c306dc8fa51dfa3be06f470753498d3a4a4230fc61f05214ba60f888b686470c8c1934d99a2721baa3e5c18706951d5e0a8881a8bf3254c2f7c17d0d42392a291c5f90bde46f20ebc6f50e0636620eac1d703aa134c9a444cf8f92453c291447d8eae4ba43e584cf08f94d36381934c906319ec418535f841208141a3891a9063144c4184e398a1638e223fc54308fd2fde27e8bf6896b13f425a4a7d89fe29f271fc1291c7d3bae30f8eea8fbb009c3ee442b8a2e10aa292c4950a49060e0bf818293cf05cc4f347bf89fe1efa931c6a924c52fbe2818bee894700d425151b3a366194a310c68f0dc111e6282849f01e611e221fc43f0c414d7618b925b8cbe1a2a779c4e11de511ee375839501e6125c23d84d3099e496c2938c8a88f3100423c535b8be61b0a26bc49709ad4d660a98e28a6af18bc32a482d892e03cc282880708021fbc23c87c910594d561638ebb05814d4e1548f3ea6a30f7c1ed846ea69f12bc25682eca69b1bd46d8534b97360a020ccc07503314b3628991b4a49301ec41f419986be0662910c01f004a0f74081848489af1f248a780f303ae075426b92208bd717d42f585968137085c04d9248a597189422c512189564b32191d2cb064542be89090af053a434a73fc2091cfd4a7613a8654896b152425a4801887a121a1f9c3f309891ece3d988008a4703cc291526d875a2a12291d26d09ae11f228fc43d253911e63ab914f0f961fbc28f847888f71ba43758637072a4ba40ea85230a4e15bc93c847aa693148c2b753478d520eb437752e98eae453c3e587ef25d14d1621e8e1aa687101c2444bf582a62fd25fcc4eb02f62fe29a0d1bb235949ee271927aa67f054425c533b802a009c0b246a78d4e1baa662c49919890dde1bb8a6306da2a721bbc36f06ee304a99bc0330b4e084a999ce6f0261130602984c0873b0e74654532f84fe09dc2fb822a8f5717041fd47738f561dca1b9c49303210da61b4837306ea2972994c23f06994c9e104820506a11fd612883c28fa7453c3e947c38f861fd298fc14924354c6e2dc85b723114c660258166a5ff0ecc37552f992e2124c4b952d3875a0f4a951c0950275366e3238d9aa53712646ca4ddf8c46377c15182a9211d488e9118384a52f017c015528da51a11a2940c559019e072293fc0891cde04da93ec585005549d634083f1099549ce33c8664a4e303240e4526989e6) (ReplayFast.packedGroup 6 0x502c3d5892b19a620ac24c8cdd0c660fec23547ab827602448e78cd10926249c41583fb8f56464c1fd4ced99b633b42498cf699a3123c2498d3919a1502e49484931259502666c849319d5501e54994059946500e19f8b1ca8033ba41289012a6e31bcc49b5367a7aa0e42970c27725c20a02898c17922614d5e2ff8654a51f09248605283875a1aa429186eaa34f05cc16f91a6a42f058c26447c582c64f5a22cc7c508b13cde24d8f36a41b1a8494751c187623aa28dbc205040609e28d9c55523b942d60ee8108a0d3174c9b8503d8366206281cc35505be41b4818d039048e42d280bc1b31c4a3c340e947a38d2e1b3c90187a30dc1083e139820e9dcf0eec1e94c7d82fa1dd41a6447982fa0edc0d641d581e611e426b81d498eb1a7c2f486c498e30c7490b4c6d98da42fc83b8247208931b66369031049e405a636c24904b641a2635c69f0d36319632a92af0ca5318694891530bfe1a7c63a8ff489a7134c63386f518d5317e5f58192960f0d5c5834b819df63bbc1238ee696130eac1e64ae586ae40f253ac2ef069529be0f783d2948f07c41ea49018cda0d648e048fb86ae3fe247cc173115748345f591b690bf00d49b3475783e24a0a269cc6709a62402352c3ad1d52190c93145f58bea4d5a269cc670e06318c34e84d30d4a0a1c36286670a2610747bb83d3072a0eb4455875714ea29cc42e885f232e46cc53847578a9a23e463e8757161123e62a686cd10161d4c41986db0c461952455ca4711562b92352cc670e06318c2698a6f18be1a9447d88f90b6244cc1d78b8098bf16c435d8c630d3a0eb49e886eb22660f4c2988029002e0f6c20e8c5d898a19fc0b246a589a629bc0e786bb0d3a15ac3528675160a23e45b64b05803e00a40c48e5c8d4b134c6338a6f0d4a1c0c631841d07a60e5458246a58b621aec3818c630d3a217c42e8b6d22664ecc8cf85ff2426197c35283af0c8e1d1c62e8a4694df134c5378c670e06318c269869d1df210741e991f31eee0e545c08b058a9a31943ab8b048f2719c40a98e1d06ae1e4a5c6c5130d89148e34e85170a461b125c4c513170f2db43624b83a0f2097c83144d398ce2e0c48041d183a21fbc269856e970b07c49694b8391f623e434e91f90e06318c9de91a51bfe44cc1d69349104a323c8cf8b6d0e8e191c32f8c5d170a2e1c5c68b831712124c95c4c5d98be318462e919718e2124c6364c5d98ba4ae616f835521c144ce34e93ad25721baa647c69d27664caa639d133191d2c1e1d4869702e61b3c8e5477198e61dc458353ff8a12244a9fec50902e60662934c23d0d8e175c37751d5a3aa12242a09268a7f73c9c93753f983ce079427b85451d954fde0128029038244829fac1b324311c5690181b70f4e1d3438a482982aa20a29f9c075242120a62aa882898e7053c63952098a9e053c904518fa31e065a9f8c1ef1c3d31ce0a88c72a35f0e5c8d751cb85be472a8edc1b302e2476a893c149224d029e0d980a689a313448e44b0b8cea46b23b8c153029e2c2a2a5c54b0add1cc617c925681eb01748a880f50e621dc29f7cc010e06302268dcd1b1a2d4fb62428648a7d71ad42f253e98b6649828b3c5c504ae459a03fc059006a169420986bf023201fa6fdc13f1bf53fde00c80e29fdf02d407147ff8b8a1ffa1f5c4b300761c4c1f54fd980924aa2798c02f08a64d9a50fc453023e287a797cfd91e620a647974fd9854a0a6c7ec47b38f661792634c31d18d13fae7f782a905463faa7f7cfef05363fda898c09522614f9e8ad84c8a55b05447e052ab8a2e1a849564fe58b5a0fa495582109db73f947ed824b1db54f9670f85451d9d4f8e2aa81510732206a895d12b09f14f86354834ea3cf1a748f34d1b8dea1c0c68d53df8dea253a37dc6fd0df634d29eec6f91a314f6e0a884b6a67f155499f53d98cfe46c28cac14f232a070a9ebc67f25990f2e1c583ca838b15540a881c4a7a7180c9e953d58a36477a917c1b3245d4f4e28b8432a0eb410c83a8247217908062df8200a7a308241028346a6cf167c9b3400b8016001c19882e30aee08da8a3c5c70c1a451a9e7d1a122d645442ba87688fff1ffc11a525b8aba0fb42334f3389324b12519ca330dea28ba5cac6f513852e4e350851b24721b042d8925a972305dc0ad91a8971f31e41608c62915b38344c848ab97223ccc45688ab0dea1bfc5ca8b930d3a2e1c9098903036e144c1ca8b8f02a2206490d86670e8a0a1c3d093b316da06bc37282dd0cc93cce799870318c53cce5c189e50a121bd45ca83ad170e2e140db89e68a4b04440c94215a0863e4484f9075042a440a285c01d0046041a0ecc69302ea0e8c28580f3037214940ec47bb8cd619c45ed47259e66044476d407f8f761c9403f483582f620d21cec39907394f369e68fdaa0370a8c80d53cd9fd60a7c79953cb82fa05e41d94bf982ee2fe29e4c64725094f1e3509290a0ab1a847804c818c3a42e43744c7ba0aa320463d9090a0ab40b482a829d20414c060809300a78b0ebc9e1c6f319ed4f060528edca4533f049149100a0774f0417c830320754f0682082fd21b936661d686a91b323c829dfc56b075a1aa427c853d0dd5322e200849501e6322a9ded32b0b6211123e9c1b324321c5426987d30e891c562aa8714a7771a841a551ed836e29e41c280c723d9)) (q (ReplayFast.packedGroup 6 0x37d633f8df49bf30e2c75f4df58a2a485a17dcfa51bea0bdc17d904a9bbf09d49c44daf8fe23c8c90d4cf983de4dfa676c07b1da53376350856d030a397229bc53d0a6e13e2669c50523f524460d9854f07a60e54488920e997732ec152829f212532ee7ab82991e9d32e630a9322995b410c85e82a505320a9c7ae909f102a440a31ec38b09a518ee31d85750c7932ae2a78c7698cf319c9a68dd69953143c1b791da98cf1c0437f8dae9807300c35786b12182411c1528f5e9807300c63386b520960a947b14c67a0ba0a947b84c03a1b21ad486241578c62055a111c0510636088a5ffc5bf26b92ff632f938122ba0604014912e927b0f341ea812d1257077484d49279e4647b222cc56308721f9422c48db89fe463c53e484182263b0a1fdcf531e7a0a647a540e78166039c93541bd863a3a520ccc19914b601dc601419980ea01e454540df81be0eac1d7819703da0f240de8cb1197e33dc4fc8a93163a24ac3798cf5033233bc33f9153050e24f46044199836e05cc0a8850324362f9c3a486670e82454c0cc8c08837b065c1d788db0d2207b41d7882907560ebc1fd83af12760f240f680df075e06f442086f5124e19fc8a98287181a24f62fe807506be029478441bd81be0ebc42083af0dea06dc2848cf302a2486c5f387490cce1d048a993fd1819065e0cb81bc925732c4a038cf6837b06f41d786908f531a4407e8cf6832f065c1ea87a9075e236e37a8cc28f530ebc49d83ab075e1ea464d8829036e24ac1c583fb0dea236a495c92b07f51ea61ca83af0756037c3d488418dea27f23d4c6cd0292153c90d87451e461e843f888070f52134c1c586f5196a466c65347a9852e0e4418f86f5050e1cfe2fe8cda832f037c1d583af072a32c465f8cf713f21b3c34b873f1c020f546338b1d0ab6032453c87450e921d3c41e874110761b8431b85df0bfe17f4492819718122a4c16581790a3646a40d6815f06364e840718f451ea6092479d473f875e33dc65f86cf075632c41ca8ca30e7e2a4c0bc91a902922c748cd87a70e9a32fc90d8b1c8e7f32fc1d58cb119460ebca018cf68bbf0a1c921864c81bf0eac1d7839503de177c06f8cb1197e33dc3d48cf5280a32fc34b86cf1c020f5458e8bfd19521cfc42086e10c6e194c0cbc1b702e617fc2fe8c0919ae0d7c03d850d23922ffc0cb82dd0292054449e8328995306dc2ad8c671e46471441981af070a1b6c16e8667050e454c2fe8c0919ae0d7c03d8bff065205240e5829b23212ffe3fc8edc97fb319c34b8cbf0d9e188c36c86550ca24d5c2fe86372172302466b86e106be14344208ddf0bce259499f8e53127b19fc67747a9875e177c9e140df81be2a4c2efc3af01be177c3d4892b12771bd4590492b90521bd4493c1731986329c1ab90288f53177c06f81ef07560ebc3d4838b10521a4437a8cc3164206dc46dc8db0cce19fc40c8cf291b70a1c8a985fd181a249466d835f1fce01ec7f882471dba1fe47ef48298dea2a5a3d4c1ef07a9177e1d583af07f71bd465a40df87f61bd41d780df0bbe0fee1d78cf701be03f63798cf481bf0ebc06f893b0dea05e40f791cf01be249c1d5891b01fa0fea06fc0df075e4f5438ac93d06771bd449a40df87f612c40bc81ef07560ebc38a88292262146c8d491cf01be06b48ba809105c2236c49591cd02020cec3d48bfc86770cec5fd87a998da4e1c74a82868677129c16f92b920e23a6c8708c03180a2bdc606833b067213fc20087a9240524ae014816a91b705e40d682e1012232a464c8bff06aa31b485f9077270e094c6fc4829875e20a466186f3198120a61d583af105232d43798cb290530ebc4148cf90dea33d2414c3af10521bcc653482987f60ebc48087ab8de62c8238ac3af12764dc4013801507f612c40bc81ef02d646a2348c6f50bbf1bfc67c43fb87f60ebc2ef8cf30d22146c37c8cf08d230fec2ef892f126232f41d58caf01be05e40f787570352477c6039175257232822efc1ef02f206fc1d583af0ada12a40d385150eae06a40d68fad02c605748ba808924fa177c415891b123e236c81c89168cdb0d5481845df8dea24f21fdc1ef02f206fc4998935105633ba07ecb1d09fe0e5465f80fd194624d449993d5037b4f1467a40fd85be15540aa81af0ce21e943ea84b881bf05e40f791cf037e0eac0de85df07f632c44998935197e335c67491cd1056123407e812919de33840d281ad09fe037c0a4851b163a00ac67a855502b6328c1ac866d238d177e0f78179037e473c0de940b0bbe20ac1d78ced07561eac2498cad1976339c58c87150d22327a3d5c5df28160eac6558cb919aa2c5438a8c9d0d234f5437c94088bbf249c249892a837b05e40f783ab075e0e5408081e10362150c0de8485090e13841ee86370352383c0a4893b1236247c499887f0d2e1b3c2a786e1026e2104063926687f707bc1fd8101126624d48e643fb87f605e40f791cf075e33b4499893507aa1bcc9b38cf487f705e40f781bf026e04041fd8933126a07bc0bc81bf026e04041fd813b012a473c1d583af10561eac28d8cf519da32c466b8cef163a302434883610bbe20a47008ca28f5707bc09b8179037e04041fd87ab239e0eac1d7839523be33b46588cbf19ae2c74651848d0f46338431b8cd18c6619423d5c10119d10fee09d8091239e) (ReplayFast.packedGroup 6 0x9648604591849e095c12a8f02849b16441269353049e095c81945918b222e0c12d826320d51646808900f04d24062126c247049a4a3a2c6cc1d0afb1bd4610452196561bd459744d18a3607b493b40a785be0e8c0dc817506ae4dbc053852109a10ea686d816509950ace1d48697056602e204bc0971241135e0a78e2487cb14148a587c907c9133e2ae8daa88fb1c0c37a899083a3153c0d9849701e611f426781d0812f025c26b89388ac7153c8ee446987b60f7c2ae84688a730ebc71744db875e0f4a26bc6ff1269078e1d781e2898b037c0f3443b81c234e2217c63324b50cee1d886f083ab0ec47678185212d04160db854f2282032482f4097812e24b419d8f4b020a21e44d588a503aa450463b87f112a23c8c90d83db0292054470789a483ab124c4828996820b22040828097042a06dc7a5890510c624d4a0581d51261085600b8029042a3c1c0b242fd875e29ba17dc35705be3eea10ac69d0ad60f6c28984c50a621bac76583ad160907de17d8fa505f20bf47d34105812e3974438898b125a224c7a581f707b6124c10a914118ee144c3f889411e4619fc08243e58fde152a10ac98702a236bc8a041d582a23c94962419783de049e06f83d2820b4c7c264409783aa04140f68097032e0f92082c127042a041421781d4837b06f444f442f865a0cf61dd83cc842b025c0828f451e96075428d892d1bfe1a74706816f0bfa0f341ea8395033a22c449a884b07b6125c079882d03221d443e684d71329041604b8017067a10bc6ff843b020a0e4418f851b269217f44d34105802e0cf421d8c69012e0094071842f1c1a07546ff801f020a049c1e4819f275a192c1c882f30b22009414880290b260cb4178801f25c208541d188b089af14c4262443b83aa049c1c588b1232e2462217c33d1e960754093832d012e24b42178ee6887317f4050442f8b26164436a86cd085e009401481c11e8a0cb417885630b0a0f2421d838b0d16135c16f8e9907063a5c89087a70fce1574793843924de231221dc0170b22009414880e318d2134c65d902f20460a6c7a0433d83aa478c143809708760f2419e443b83aa11143668127085e3d147a580290b260cb4178843b0716135c16f838321be43cc3d383050e9a3c9c0e3926f10f9135e4a886f5129110ee222802500520a1c093842f003e025c0828593065a0bc449680170b2216342c2829101c617fc2fe8241044e028432485390876135c26d8f0b1eba427c83a811d0f0514e68788f8d08ea43ba10ac32d0b1a007c12080170b0a089c10a84d309b6407210acf0b195a0854019904289b7005c2c28227065a163400f82410662134c65d901489af419c19890e2887742241989104885f0e8c1d288d4867b146c00b801f0bfe17f405081ac83ab39744968127012e21540ea88bf02f21c3445641d59316125c1d181d503ef24144c04127812e146c72e892d004a007c093885512aa369c66e88bf020a07dc29c4127812e049c19e93c712c621444968497072a005c2c88029004a163400f85ff269237944ac81d5085e07b464d83d51fea192463082bb0c990cf60938097125a005c0148025003e4f1c4b18851092e4d246f283e512d6256421783a703a9049e04b851b002e164c014801f067a0f94093817d0d42468c5f9834b01420bbc18c81aa824f163400f88e50482049a1f2c025003e07b40bc810703cd049e4288963125a005c0148025003e0414217891d01e6125c7c88f8309ae09541278126867b025c49680170052009400f8395067a258c428849707ca13dc0bc919f085e07544ac43e5812e0cf44288963072a24b400b801f07ca241405043e5892e146c00b8029004a007c0d681ed085e07544ac85fd1be10cf628d80170b1a007c0be86a123462fcc050823f18fa06aa04bce5d125a3cf47a58935012e1d5c3cc839503e2005c01480250b1a007c6f0847912b238f42828493067a05bc0bc842f07af4a24953433d9c1a07fe37a896a812f24b472e8f3d03e20f4c49a892d1cba3cf40f883db002e00a4012801f012e0cec3ab81ff1c0237d448589a5113211148d286672622232a0ffc0170b0a08a448c832d0b1a007c12080290b260bc416f81ff11ee19b483641ff85be0e540148593065a0bc48d28e0d02de22c444090171fba0c047fc4097926a24b472e8f3d012e06dc7a291a5037b1bd44524097926a1bd41ca8935125a397479e81f10a36025c93b81ad034a05bc0a481bd114a405c46a41bd8962005c01481f1034a05ac222831f07a9025e4968e5d1e7a24d47a58097125212c40ff85dd072a06f40b781751c1a037c46a41ff83e2005c014932b050e0f54726831f02d506f6249832d0b1a007c04a824100e613f425381f1021e0f5c00b8cd309b61ef434791f90cce0f543df81bd07ca1b343d086990d2a158c3f281ff070a0e0c21d857d06660cf43be906320220a6416b44798a361a848aa847918fa2fca3abc51b252213dc3ab4f4b8a9a156c44f4f45837206dc43e4f3d931637844c085050926224c7a288bf0a9a3cf4944854d0ade49bc3f889551e464c7c8aa4f3d8a9a07ac2b788bf0fde453c937895502fa3cf27a2c1791e7b1bd44564ed38d3a4bfa761c1eb22613afe0bc8e0c9d370b7c7de4e5d8e0624d262ec3db002e00a4289855d18ba46222a5c48f0a95383e289867f0991))) (q (q (ReplayFast.packedGroup 6 0x39cc8f787630f3e397c18cce73045b1ad41e2837e829b04fc70b803d1cbe096c0418e7323de1d740008e4f0016378c0318205041607ec29d84ab095212bc46f8c1b06322e0473a82a70e8e0b14737804318ce274c01580a11c162be4054924b029a08b460c43199ce613a426e8e790d861acc60f422d81e21c1a005c13f1c2e020c0008e4f040a12b425584a909d613740398261031e06ac52e8aa1001639e43bd84b30eca39b4391822d0ba216cc72f83030b2e0c646fb811d054a0214538840d0c5a0e2218cce5f041639d415382c514e10c0e254804f274e1034176ce7102460212116ce7909d2137473986c30d662a92005c083027e385c0c78261007a00047278b811cea4cdc3b287090e4608b46fb82ed1c160164005807c85db39d410284ab095e01a4059802b009e39b435f8e70845b2e0473a820b018e0aac10ec2c509a504fe04184a902d2062c257816b008a378c13080531cda16b41718df70072084c3b287231cbe04740c6808481070bcc180830305ea385c73c8e63010639cc13182e31bee12bc10e813f1cda08b46f142e380964e0a116cb811cea020c739841505560f0a041c5b126d50006116800105e621e43874001849212a417687650e4600042d685a70b5616847368e751cf239cc5aa93051bee378c01c805b07ee020403e840d031e130470b400180020cc473184ad065a12bc178400b822e397a000c0011bee0bb40418e6d00821d94391875d0e764684124822d0416002c6f1805b1bc639b41718e5f04ee378c73684e709ba39c421684130246275a171c10f010206362098e70801708cc1188577001201741718e0b1cc60824633400185da020c73680410eca1d7439d91a1000209240fd800b031904fe25484af008a0c640b5400b9cce002c711400d8d5a0df2005c3d90e120f240dd8e170016103c11b8e78801708b427484eb069a398c005813f001a01743948e0a881f12b4257831305dd08de3db84531ce106ee25484af008a2e5a0c6c2ed010639b402087650e461d7439d91a100020e541248dd9094a12a46f1805b07ee1e1403e80811c2e062c286818d081e399c0b4831f062239e473183310e62207c11b81bb0b921f843d386cd07090fde08e8e5e8107020c6fb8039049239c41fb804900a6378c70b805b023e1e121fbce711bee1d9c3f687650e4614ec254852d0f7a39cc2e285e3081a4a341fb47bd89524c149d38de3081a016c49c40838ece1fb43b28723049212a40278c611ce64c149d38de3081a00cc02d80830f7a062c3e78e1698c312a402785c50bc6178420686b3252639e2176c2ed049212a46384001849208b425484e909d60d3c38780010ed61d7c6308c718b5a169c7368e7516aa37dc99682a51cbd3186000876b0ebe13a4275822d069e1c3c176d1e9005a00cc01e8de31c2e3184711400189d213ac116834f0e1e39ac19a824909520bb439d875d0002490411b8e730ae247a402080331cda4c146f14001849212a4000805b23d247bc6f185ad1ce64c14736470f85e60bd49a78e6285db39ac19a82490466399c7358335049215dc1768e6305c6002411842ed8b8a39cc735870f1cee0cd427484eb045a0d3c12484ad095e082417683110626385c73c864b0ef639d43b28709046212a402e805b1c16378c9828c671cda37dc22b87b698cf010c25584af01664a5a630c4a9095e2e5e0d081668f9f12a425793188f0b092c0198301031e1e148f444a187ce1f3c2504b8da19e3d54151909097072e0c15282a9053640925c1cb831e860a647a84b83853a0a9c79c4b818b6e4daa582c371183d2a0600f80250205264635686f318cd13fe27f91c28e3f264438f8db094df126c24c8a2e943f1c0c6de49d589e61b9c24149978826287a4c8c6f718cd26069148e271f520c0c7e8496ba0764dea4accd9f0dfe36721e1c4570e990a2e30680ad078645ec1454939823e02021fdc3fb127240ac14d901e92730a9414f908e926b3cbc9e6471591021c52498c669249d03e60f780f8925b00d49894929893a40da3a6c0410e99065628781948f470e943d14921875e4fe248ec0411fc924660be93e09217140c9ed48c58d52320235fc5a50d7d22c634e93bc915b0a9498e4879895e21e234cc29d0d31229609490a29133140c99f437787be0dda23fc53b08fd111e15e89d48187030c223461f8186187a418c55d106122066ee80968aaf155c965487989d639221bbd221012d0da61b4837690c71a7443c83ad10c6325a43cc69d277a37fc48c89172265218e8d28dff19322e5c43183d503e249bc6518b0d13d6453c2a787ef100e17f464e4863922e24646ff93b3079246945cb8175193206e41ca93bd1bfe0cb431b86e50bfe467c94c86c717f6327464f8ca30926322c63689eb044a0ae46ef813a8ba72a04121806d0ba5215634f85d12655162e2bf858b0d3e17c4428cb8d0d150f5e2a783d6909706cc93847e780864a7a3e6caa702a22cba3dfd0010592134a3dec18f01051d4663893e68e9b16b48ec82108e1b0ed4378c0df07751b560278b5508c64b24954469981620b4234ad0470d5e412a2c9cedb0d2a164c7eb469584a2093c5c0466d95f230544e98f37182d0fce2ae83f28b27096c7f345918b22164c89b826904ce3bd22c9c5911dde418c13590788b2316442c9825104a63c3a2c9c5911df6) (ReplayFast.packedGroup 6 0xb0c63d84d2846716ec2db8980845f0d4c7fe422da7f61e9a109cefd04b24332106c51b17e507ee1a981bb85be43720c6c2270022066a0a5c207095a12ac0a5414d9c82096c74e414b8c2a47c209fc253001503462ea823f018b006489a40a9895a12ac95a408584f209343a34083858e134a040c5d50485016625684ab255d014e0ee81f4807b093c19885c7046500c629e8732800312a40008e371cce00c401e87f91bbe4c1415c82bb063a0c6c1878e6d1bee39d473c8e651c2e398c2d483ea807b000471b8e67010239e401e8e6d00a637dc01d8e730b3e3994041805906360c3c70b8e6309661c4c11b4083800238dc73380811cf239cc73286b31cbe09a426e84e90d86014c6fb803d1cda14ec29685bb1cea11bc1548457189a086c6444059800238dc7338031010239e47398e650d66137427486c300a637dc01e8e6d008e14ec296822b057639d4237805908ae398c17c8d24810312b425484e909ba16fc18e86c50d11014e02980011c6e00c40238e67057231a473c803d1cda39cc25484e909ba0b8c70b8e650d8612cc18286b31a61014e0008e370062011c73382b918d239e4739803d1cda167c179831b061e399470b8e630d6600fc32c80d10b4500f673980011c6e00c40238e671cbe080c25484e909d613748b885c11ce2014c15c8c672562089c6348e0b061e09bc04c8e790d86046c01e40538952000471b9171006239c42e080551ce6011c7338e5f0a7613a4275852d09ba37dc2368121057645341138c69061e09bc04c8e790d8600f67328e63069a393c3598331141500c67328de31cce000471b84eb09ba020c70b81ab031e00c4739808500a637dc02682b9007a02046348a9f060a39e2029c031000238dc26e84a909ce014c72f8de3023a02140188e73000238dc73380831c2e063c26e84eb0356099c2738e6d086224b420a8457153e39d41828b811cf102160188e731bc6000471b8e670106385c0c784dd09d606ac25484e709d20c7473c86c30d662b642598e6d00a710cc8b840319bc6000471b8e670106385c0c784dd09d606ac72f8267040614ec25684ab095214b42da80311bee014c13885d114ce165c042831d1cf212cc736805522b618b423640859bee399c0008e370a7614b45f69185057639b42378e7508ae2992041c4a9095e014418d816a80a7393c02d802f1cbe0474133818f00fa1c7402980591cc60bdc6fd4059895a12bc17740539cbe099c73380011c6e0bcc1878dfb1cc500c60008e370b6a378c72f82671cce13a427584dd009a0ae44b2822b0e8609c4179830f1c2e06ac727834d1cc600c40c78dfb00b60cc438e879b14e601f41668378807b139c26e8432801717149b9400993221c7a000ce651cce388c72f825b0106000472784a90012002c03181bb008604bc70b803d00a60a5c15380e91cea11245aa8e711cda16b410987650e120f9c2068411014209cc73940538376385c01e80011c9e096c04184a9041a1d9c3f6805300b239cc13993050e8e39b415f874d1cea1144738405984b64faa029c1bb1c2e00f4041825b041a1d8c3cf80011c9e018c021812f081a028404f827303160c62005c0091cbe096c041820b1bc6014c0058e7305020164040c4171ce10166019808304b608343b287230002393c2e7800d1cee1c9c7054053806612a414b82a71cea2d547368e710b5a104c10987650e121c8c1f3800d0892382c09580e88017378c019825b010600047278205095612bc10687650e46002c0068e0b00d202cc015804b1c2e063c176400d80b2045c040400b9bc612a4206800d1c2e012c9d3800a801b378c019808304b608343b28723031e0c0c005c18d1cd9002672f825b0016020c0008e4f095237dc01c82a5041a1d743b2873b22c61c8c00680a91bc60474004840d031a39b42d993a707ea014c2248e1701a6063c003807c801304749be80850102382c0c780091c2e0c7c1888e791cc6495c196822e8153174472f8df7054a081410584ad095609cc3a38157058900366fb80390106397c12d82a5041a1d8c3cf8e73045a39cc72f825b0016082c25484af09ce13a426e818b001a378c140818f1c2e0c7c0b38e790d86014c3598e6d08621054623400d9bee000472782050a7e14ec25584a9095e018c054813f1cda012401580c5025a00344fb413f9bee096c152891d01a3104473840a98376385c2d080390106096c152820d0ebe1dfc3b387ed0eca458c00580011c9e054422f8e0b025a02a40248e6d096639e418980d11cee170c2f0837505a5034627484eb18fe0d2c0ee8e7c815300e4041825b054a08343b291630002393c0318205095612bc01580a901a200360908e708017020c0008e4f095213a426e813f1c2e002c6f1800d1cbe096c1be8e73029639e436186b31a620544596414b827e385c01e800d1c46397c12d808304160004727800b1bc60df473991ef0eca1c243ae85a1029a062c031820503f614ec25584a9095e2e0473a82a70712010c633812f00563a2c70587710152103406d814b1d5a0fa4736414b82a2052c4dc924b165203c4442870687132e0410e437d895209cc60d815115f100360058de3027e385c01e80830002393c25684a91cbe096c1be8273260a0e6c60d8e6d065a16b425982131cf21d8c2d8879f001a1a221bec13f1cbe096c70b803d0106)) (q (ReplayFast.packedGroup 6 0x67451e8b45111e223436886ff06062d1a0cec4e70a8a16a40ce85e303c61964316887f08bd1966445919710f918b632c862d0dfe1a268cb8af08cb32d9c9328aee833b139c1d6819d07a516a659585a906f228e4443888308bd067636885e3033a220c4438303033a16a4595462d96721bfc59b419d8bc618b48cb819d0b85193e37f8b1c89bb39ec11f419d8da214c42228dff0b621a2c0ce864f09ba17bc444464f8a62139c22286d11bfe16c4345819d075a1b944448c8e8c5b151427385e303c61b44577887b10fa1bfc1818af08bc70de451b45cf84363fd2273c1fb09ce13ae5a986ff16a1139e0fd8379147e224c448845f8da20c0a1e1c69d0da215ac1758b9308be323a171c38d03f61b4c2a281f503f20ec40c282e303d244e4095939700264e3c5c7437983f60f0c2e18b0d071a2d4444988910d3a062c36885410a62148c5a583790d8a0a1c289866702d22d3c3459359046616f424c846716990de60fd83c30b86224c448837883770d5c0dd43c3963a139c2e18b0d07862cc43eb8b430a2613aa2e4c493249113ae447888d0b910f0e273888f111a170c586869d0da215041d6934725064adc0c08b3f1686175433891bd26b20f0c24984e125862d02273c5c3161a139c1d6934727a21a742b5871508be148c3238b1b162a2c64338849326b1139e43f85c3161a173c2738793075e062c2f18b1b275a1a7427545e3842a226a273c5c3075e4eb436882eb161a222444584e701f2191c338815313762ccc24b8e288b9f173c3c98b0e8b9f178c34e818b0da2173c10a8b8889cf2cd4445851309cd178e43d91971111173e5769197166903e636885ab05d60ebc9d691ad0da615140f780f903ca3ddc1e8939723ce0e4406e917c8b931a743688b868b87161458e45b382a62d3a2d5d3470c8e0eb4354854527e2061490f81e911a244e22d4c6ff1659168e0ab86548b0b1bfc58f453f86d633b21e1c3c317e513ae2b5845e89cf46b433d91e689bb1b449d68dff1162185a260d31b0c9a12ae2d985b12311129616f8693239108b61d1822d2335117e2a285310a263be436285cb105d06761ed8e0d033a36aa1f7c57f0a7a14c43319189003605041f792a4886b0dbc96b431989e61bba182c01301410b362a7880683f707ec3818ca2845f01743ff41fb877a0e34166822f07ea07ec368830505d60c641d881f486330c6487a4305877a0e34166822f07ea07ec34e830503ea0ec490f4431852a0b021bcc6d116d90c161de838d059a08bc1fa81fb0da214c418283790b0a005c1ed937705fe454c1144379877a0e34166822f07ea07ec18287030d3a1b44218837904060bfc21a8850886310c414385bf22520d4c1b38aaa886316d421a43c38b621b121bcc3bd071a0b3411783f503f60de40fa86d10da6165c34e853d0ad64eb40ed91f70a261a2c97143058d3a1b44369853d0a6215ac0b4933b0a260e2477c867b0b2e1b142e6913303b630d20fdc69d0da214f42b5851b060a1b9421882eb078606748fc932b1c1a17342d891bd0e0625840fd897887871b44372843105d61a743698531088a4cac2d8937707b610d410183c2886b44a41a9836516da17fc4714305886a3f1422f910f060a43d222fc6d10da614f42b5845e88df16fc8de445f8a3643d418082f7209a439410185bf05d62ff46d3817d0bb2165a21ac6d1204e439487a82f905ea443c8269349040110ce8d592be885b486c3ef81ae845f08bc1fac7030e0233d21ccc703085908be117831b8e062c72117c3bd071a0c6c0e78399045d0c6e1de838d059a1c0c36890030dca0fd41cc87d3276e465c18d843110e621d456b8b6d0a264872218c56b0bde369c647431ba0061b9418d43f58e061a743688979178625ec9db8b6d26562ada117c5451c3e1c0c1178d4287330b341de838d086610c436885451c3e0bac8018ffb0dca0b7c381831b92c22aac4b18c8e859b0ef41c6854506360fd41668e1f073210ce3818b9e87330e642188703156d10c61b38ffc87ef295437f8a52877f1bfc57742cd87ea0c6c3548395077a0e3436886d30a8a0b341fb818503d24c9c1df939703020d2c11c9139204e00a48de8b9b03f208cc095812d058e4d2c8ab8286877f0e5418d86a907ee061436883eb072a0c6c35483f7030a4c9c16686d10a620efc3c484e1110239ec20786ab0c9e3a9c8de440f8da214c48d68ea70ca90efe1de838d0d0e0efc335867119e10b8e2a2818505c607a21fbc3bd07ea07d2171c6a905c50b361fa83f7072a151418d818503d21aa436882cd03010fde1de81f487eb0c6c3548395077a0e34368853107ea0fdc20783e90d0e3f4421887030e023742218c70302aa10b63808b66877f44041df90d2881f1b441ca831b0d520fd40be9327077a0e34369853d0ad6146c6d381811e4206ac2ec8597081e19ec5c9440f881e1b0a1fbc6d1072a1aa41fa817d0cce0fdc28d86c30356103e6ef898087ef19c433586d1072a1aa41fa853107d21c0c6e843f582fa0fae813834a87d314543c4439b8cd619c46b0431b877a0e3436882eb072a0c6c8d7839a87872e6c8c2439b8e0632c21c4c029002e0f6c0b28daa86fb1c0c4b043798da246b21bac70317850c6e3818cbe86330f1486343038a360bb65b6921c85c70d44166c7271d510b061608c7909a509662dd8434846f) (ReplayFast.packedGroup 6 0x1d245d28bad0e8206520a0c5310da21e240a287dd0a7a15ac34291ad237a198c0a085cd0ca50e2618583910da20c0c0a2845f033a1b24298869d0a7e0e24289842105da009c101820710ca198c33388b30bf306dc2ad840f10161d4c791883303921b6c063862305891086368842107d6148e0a780a7276e0e549d6935f2359108634e86d10bf21b121f5c42124390c2e1c886d106060bac0a2819d08be156c0b4830b07d6148c52481b7029e0bec5d986711031148e28e84e7829e029c2738cae8a3b465c54244218da221845b643eb91021b441f5842110ca2db414388650da21a2c2bf8c648843103c44086d1036e1b2440593790ea6251479191c516da07241c280c705060a1c8be868a881f0e8c64b43eb910206dc36888b31752292c1cdcb6d050e199c40c430b8d0e0c2c1cd8ba51752292c5d683630cd205447e1439b8c5a19646808d3106a30e8c9bc430b8da20bac343830b03ee082c1a8839b07d619ac6468869155205543ca8eed0d6a39ec7ea439b836e053c65480a71ac20e6c40c43eb955a2b6416f81550ce23efa1a8c6870f760d4452a8a51120229321a8c14f1f7e3f0c1b7908c8617080c0fb830a860707ec1d693d106050c2e432894b1166241c4a2430383f64d1c3218881075a1aa43688303030e0c2c0fd93470da246b41d683cd1cf60e443188654861708fc0c0430383f60eb435486d107d61b4435481fb268e220418591ad0606190c207853d0a6215ac73d84210b62132a181c1fb268e190c323888106160c0c29186ab06a2051428e46ab83f60eb43548145033a117c0db86d10a621aac3618ca919ea178c67846c3952a1ace37f8a928d5714441f587888cb306dc8e886ff1a5d18b655186ff1549148e18584dc86a30eb4354853d0ad64efc834840b06a2006c89c44dd994a1bfc651430386060b8a185c1fb268e1b448d68643075a1aa49dd8b6d22720604143801b0b6e4d5c11f430383f605140ce845f036e0c0c1d686a90dfe294c335814f06de20443a4879115ea0c2a217c14f06d64fca181c45f033a07ec1d693470c8e27940a28a5517ae06dc2a08bdf1956178c249848f17b62f3c2178bd2828b07ec18186a9075a05f4993888102890c0e0ce845f09ba07ec18185230c5a1bfc2a281e3174118b62a281e30da237fc44085f9915e2db2291c6c9045a1bfc4408cb30d9208b43688dff12362db226ec1fb06060fa643183c38dfe32920a2c1fb0a7a15ac35483ad02fa4d1c6cc86a507a6246479086430c8e006c0a284dd047e0f348a4839120d2086c0d1828087031bfc6804303994614c40ce86d1060605240aa838107d233ba1c0c6d11bfe22044998b6c860707ec2a281e30da20e0446788cd060615140f18bdf0a8a078c9c8438188be465c0fd8531033a117c0db855b0da20e0465886a9075a05f41a5902707d2071c3a487d519ea479467743818da237fc4408b6d06f317bc4b043358dfe280a171cbad0dfe2eaa0fdc379274a0b8c34e819d08be06dc0fd86d10da614c419a85f90702353c4aa85e31a9a14fc2cb851b18e90cd61bc93a505c60e3422f81fb07863afc19a86e51246323a19ac1790da20cb417582df0a8a4eb487281e918fe41bc19a90dc8787117c1bc82e3274a07ec8cb86d10d3a22f445f83c2870315ac6d3838086f307ec9d2837905c50f0e5b6932a87030f0c64786e51e410de6368893f12820c0a171c1fb0a460e0467d893f12822a749d2838d033a117c0db855b0da21b4c68b850906f205a468a81511032158c7cf86670e923c8c17187110faa1fc45cd8d11096e4b142088fca86f30e040fd893f12824e9434e86d10da614c41bc4381a74a067422f81b703f61b44369838110e221bc56185e30c5a2b0432c85968c5b07ec1c08ac3274a1a740ce845f036e14c42f1853f1581178e27e92188703148c9d2869d071a067422f81b703f614c40a7881107021d243ea8e1d0a7e05a46a68f9f05c608cc9ab4381833a117c0db88110e921f5470e81fb071a148c0a783810da21b4c29893a50bc6165c31686598a2631d2316c1691a9a3e7c8d691c103e9178e4c583890a1248644c343818412081c4a9933b1f663e7c7de838103ea0ec47e2452388be148c368832d05d60e340ce81fb0bc606ec56145e395ca2a22291c6d1274a1a740ce845f036e156c0fd86d30a622a744a0893f02e6345c2918d1506f3144c1bc8c750b2d148e284893f128205442b187491e461d043ea87f1032612dc96284130a4634422dec155029e2b022d4c01124a1117e0fd845f0b5235c437f8d6e8b5307ec22f896f0da225b45b6869d033a34141c6852326561b141438d691562144c333868b029e35b40b48d6f0b7a3f2c7e3841126b114fe289837889cf19c481e445f997e117c255c6ff1981117e22f819d19321b4434e85130956062c0a78215170e062c289933b0d8a005400e818b0bfe17f447380a30a7e25c2255c6d1095637fc440891f16d912ae34e85130da221ac4368b8688bf067464c845f197a053c2ad85410d9214c43388e1d0fae4d6481e87d90faa1d3c41b81c30db6031c311845508da2ef42d58d3e88bf1b2437f855b0a8214c422f867102aa13f425c8e2924321f643ea81b30e9e20dc0e186db018e188c22a846d177a35ec8d28ab288bf1b446c3897712ea0c0c55a4379895619ec35e419d86f2))))) (q (q (q (ReplayFast.packedGroup 6 0xdce45488a71049064e0db854d15ca05cc5b886ff16fa4cf4284869d1e022de40a8856310321d2479186670e821f543f886c1032612dc2b7851708262dda0c8cc0903221bfc605419183222bec61488e511c606cc37a8c2b0d3a103c60780490bc64a143758c27072a4edc1b98a5e881f1bd461588e311ca3c1c4818825184e0e549bc8a5e83232bdc0c88c3111d2239c37a8c33081e3c1c6178903104a0e549bc8a60881f06cc37a8c330d3a239c4748c110092178c94286eb185e0e549db8a6106e711144588b0a8323073c57b840f08660dcc0c884c90d9a08b42be419183220e8c0d9855b089a49bc3a98f23238a071c0d7814905ba1302226c51b18ea23cc47886670cee4c4422681570e8d11361d186cd036649bc98887530e8e3c8c8e2838b2771064628d83a30d9a06cc2ad81750ace49bc80b86f50ea61d6c0a488f711ea3c8c8e285e714f206bc06382dd18ea117c62a84a7032214a42268c4f0982199c46b84b50c524932260c28723c60c9c19485f30f720e2c3c5445f9bea19fc9eb828723c64bd43dc437387461b340d9855b02ea111433384c124de08b498887530e8e3c8c8e2883314f20e1436d80c70506188c1b9838b058d0dce34e88e10092117c8cf9299183630541b98c1889831304264d1971839130647888f3104910d636681b307460e14141855b24de1d4c791883314f21b6c0638623058d10ce219843488bf144c34e91f31e0e1b1433a88dd16d910d61d186cd02ea10d4937822d202e1bd43a9858d029229b48e29379035e315416e85130cfe0c9c194838b0ea110d61d1855b14d2202c9db937910361d4c60e8c5302924714289867f27ae13240d7828705ba17f48b9832888670e8c366822d14b62fec9bc8f07180d108637a8b02881f103c61487031849103e207842115fe1c0c57e44218ab6108447888f3186230ec78f81490dee316434e92ff104a14c453493e30866314a210c4210dea05d41d1901702921c0c47688eb187e1a7497f88250a62298c9bc8c390867144c9ec440f881e307460986fd07ee3082207c40f232e30c4210c7031859103e1798c29184a1bf461583f780923b4a1f7cdff244a11121f5cf0d254d0ea69d985de87372e0c81a9095053e3d621c4d06906990d26274861910410cbe8a98c6b0d890c2e18b8e948607169401d83e6820f02f408342eb9996302465f8cb119de2a4c58e835b11f10b8e28984f885471574915423b853a045c34c8a7b05a906762a08531260d061e1b591da828b1e4c5da4141a07e329207cc6d10d5206049a385d5047e006c0c38a748107055c3284049810605140a08a95028208ec07c81fb009216ac04183af033a117c0db88110e921f5470e8cf515ca14246558d6112ce0bf40dd8a0b1252125c6ab93091ab5050611d81fb009216ac0a2819d08be06dc37f83491526143c4f38d5f0476117c0ce81fb028a01241d785ab0dfe2a4c0a780f9010614c40a082fd037615fc37f866b036e156c90d87490f221fec3a08a930a1e06541b7843514120c3426c842f04161adc61485dd1fe908ee04184dc83771b44369843281f31b440fd80490b560bac04181450b0e080c99d868503ee252c37f8946810707ec02483af028a067422f81b7275a16ac323808301f24cec43088110e923c8c3ea87f11c3a06ec4af896112ba1424655854b0926256c770895683772b9449940f98a621a740fd8049075e4eb43688647012e46b429f80f916da020c32185ab028a067422f81b70ab608ec0dd88110e921f5470e89f7085e309c5728c528477454c2df8ff4837706dc54885e31525020e0a28a8303f601241d783cd028a14c434e81fb00920ebc9d686d10c8e025c48b91ad0a7e03e45b685ab0c86067422f81b70722173c363919f050e029433385911032306a024c145033a117c3688303009208ec44082e30a2606ec1859179010622cc1764083836e156c3648531081e4a9c40d875302923c8c8e28833236207241c28667018e0a0c36d86230546020a185c8810da2219417641bb84760b8c2898881028a0fac298823b0d3a0b8c29f888100921b4418182eb033a117c29181bb0a26220436888b505d90b8e02486d106060bac0a2819d08be06dc0b482e30616053c7de82df10221d2465787d51c390c2e28e8a51149a055474d42e3828a2a0c11d8303033a117c171840f26f23282171c881036e1b44459839b175108ee024830303f605140ce845f036e1b4426e823b05c620443a2914f245d0b8e185823b05d606ea024c303028a117c0ce8389009208ec0a782e31952029c65942e385c60c2e6438bb685c72b949c88bde84770fdc8cb8aad0dfe2aaa024c531028a0c2c1c48141009218b20a0c029002e0f6c1d4404987120c0c18581fb0722067422f855b0da21504298814109c2138c28882e3065e1a14207881b07de05249d582bb0c66132c1fc800f0022005402491ad0dde0f24970823b0b264bcc33643ef836e1b4436485311036202c0a4875309963c8c8e281c9070a031c14182c5040646148d68e7b0ca50cbe2ad83ef0c62103c0db86c90a62206c40581490ea6132c79191c50b820724197838487df15fc3688e850b623fd411e824d183e1bfc60e4141828a0e24181830b0722117c0ce86d10da61b24298856b0f1205242d4829502821304371864707de199c742921b0bf2) (q (ReplayFast.packedGroup 6 0x192c363843d01fe060c3c4402d8202012c0f786b710024b3c744848903b6042c07f8165087a060c60788dd0ec629741ae8e15208a441c7c99077221200b42d080ec830726040c1930d2251059608086b70912042c07f84f309c2121c2a0853b1d1215b42d7852324021b0498681e122520d940c1404b82ca13a4025813483c31e243ca90bb2082091c83940ff8406088475d4085825e0b02038c2fb0266069c0f782c9011a0404042807101fe191c3258789087a08fc1db800f1d7607841b881e78e062a8a0f0d0fb1c5a410207fc185020202142b684871d121224329853b09c213cc20485af0a4603fc36040858c8a4d0a038c2fb0266069c0f782c9011a04040c286b700e2122424286470c96150c0f48085087a079c3c28c650cb61702042c23f0682003c0b28ebb05ee0f14894407185f604cc0d382c9011a040435b8409030a13cc725802b080613840f780ff047e1b041a681e105de160c2c78605052a08843838981010a13a40384221a5d6011c038408d85f604cc0d382c903de04042b6836718c618c404692cf090e3a24244865303b614ec2a084e109e61024203852324021b0407f8101076a4b3a07fd15d2651023663186310c66040435b86470c8a192c2d98221087a081411f83b7001e03fc204813502ca08a440b852f0daa0d0404680090f3636ac2de836b225116ce3258647021e1e9c68d843d030616ca21ec24d0b22011c75d436785f6069c16481ef052e4bac3b28645051a31e4097843d06cd1d960808801090e194c2218ec88c3f011c9aa4367852e4bac325823f1be63002164c1a705f61954164865106ce040409a86fd0c82379c30f84d28dfb01349c34367825e377c3df42c98caa069c0f7813305f6040435b86fd025e13a40458ddf20020b24104876510ba318c1b391288dfb069c0f782fb0ece080c103833b18f60b0c48a890d0dfa318a3b3c101026a19542fb86b70ece09c403892b08677040419d476782021d9c19dc64709120cec20492e08c3f0a5c63d861f1dae121a3b3c6550bfe069c0f780088ecb04bc0459001059223f217fc20904060bfa2decb25153a344c68b8d111a2a05441f145b3a17643ec8398e351f1d0da62de85b3147d079e1438008834f04043dd81a683cb1bdc5b441e186d21d920d3c10105f6069c27a84850a8606143b886470ef607920d3c1010d6e1d9c3b8864705f607842a1848509e6079c725877a82670bec08086b703d605e43b881e103ce150c24281330ece0f542a1848509e6191c72583b4826702440d381332516390a3ddc139008604da3dbc2210dee1c0c62c418383060d9c1a98a5e830730941ab8a6280e3040409a80dd1cde060c03847a78d8e042c244479b958e1bd4561479586b60dc454c443d81fe10f43af42fb85f60e321b4c36906ce0d9453546fb93521bec9ee8d168f13308460986fd18391e1647588f50dfa23c217dc1010d6e07bc09c813700861d9c3b8864705f51dc608084870912150c9b44767820200ac0c18e3b01fd0bee08081ef05f605e426242fb820207bc09b81390086059498082e90ece1dc417d88730dea21da17dc2fb12fa1bd44bc42fb829e0bec4b486f512c11dee1ea83b48ee34f7c4a34767913a1bd4451476586d22a945828d188497092c77e42a5a0b2434c1528f6e8ec7307460a8499182d1c8e39190508b3307c494341318b320b84098400b903a002a3afc00f003203aa3aec12f07a91d362ce86af045d1d1e77e8fb7031e42ea35bc3df0d6d1d0e77b90ad0e671fd483047319d8e3db43fa8f468e534f3c3be4723a14e0a64865471f9fc23fb438ec2991fe5120e1ee83df0906025a2efc5df09a51c4e7608bb517860e945f0471185be23ea387cd29091e348a2a8cbb317522b945e044ff8aa213fa383d041213a0a6485d46e38ca2172c32a46b787ba121404b46ab802a009c0b38e7e8cdb008c4f046659d262e7a331c49907ad196624c843485ef42ec7db82f7216d17e609a8a770ca1177e5c685df0bf20a6c7b545f9a156177e154829d1e99173e010801301d514fe29f8fa28b8345741a640a7829e029a2dfc015004e05aa2bec3450682199410f44c98afa13222d8c51b116e11e22d5c8631505143e0aa855522864792264c4c92055136626c850e8b533284586815115050a865c182a0874f127c655439b97ae124c5e742ab874e4de2150c39b05420aac80d42a19e760a847a4450f8a1e40ba2becded203e0a74824453f88be0a747d5453d9e464662291c5cd0c091476940913f0a95143e86a82a1212513a60d0804502c913760be93ba837306e4911926e89b3136482d82992161136614e923487c70f8c24c8e1889970a847dc44c99bd2423a22fcfb51f620a9c7d0404f809e4e9a1e5c3cb086510d60b8850907ad0d1e9378753238a3c8c1ca838b243606bc21a81491d210c2e1a385d508bd0c0637f89de85f30be41858a590eea0c02185c30b05f33ff47fd82f505f20bdc8058fe104023e7a25bc2011bbe0a1a25ac5950d150c067fe8fe106023e7a22fc23d047e1aa43e5430b88be4ea48ae80130615117e02890270b0608a207cc0f92301113637a8c0c88671a7402486ea881f07c404881a486e707b40bc938d247506460c88b7b16ea2b8c5b986ff0327064c5228b7d0a361bd45bf81b71152229c6ff837323e62dc42f1922516f1) (ReplayFast.packedGroup 6 0x9f4333903d039e0ef40fa82ff0e06069c55542ff8cee3ff418e870310e629a45b68fe285d7073c34e83bd09624bfc44086d103264b8a104c4b104120bac44083470cce0bfa1a3c19306770a1c2f485f316da46f492a42ff85fe0ca63818a5285ff20640db837485d70ef41d981431102240a104c209010b1a740c283b1264e47040428647012d0a7e3818a928413088433e8677041209f644085ff236e46b42334221a2a6082638183bd09620baa0d3c35b14d1064e1048015004e080c0b3832882d7028c2c941438e062332099d2fb046d042e1ad8353183903fe2af8e12810718c42fb8654808b091c828402980522c6a015c2171bf24b6c1614029805203fc0858d85067604ca014c1b701fe042c0f684e919be064c0d38cef026645b42688149008a00a44fb80cb093a204c28284890b820f543b285fd063e0a1a014c0ff22da1344022851b18ea13a42af81ed02f215b48e78089005605ac1a39383004e00a40a18e610816088427c85f30d360d24041402b83da45b42688045011205e40df8b910dea00aa099ccef01fe042c0c9813283c7057c20741a781fe042c0c9856d07564f440d3813303b7369c1b941a787564f444cf837311fd064e8d281e3075e15143768647012e064c201938a832726749c5410b832636144bb897501fe13a466f810b0dea362434e8c8f233e18dc3238d7507ca35fa0c9c193088633ba0c9c19313ee13a466f80cb01fe29e479187f119de0b340d3827d179617f46ff41a78dfe13a466f80cb14f21d148a7926f195e03fc17f8cf0832703fc0f88193034e1bd43798dd108f23b9a0d3c6cd17ba374c09984791ac608b414f840883272e7436680ff03e222045c284e919be33bc37f8cf10a361a7445883d318ea467c1ca8193034e05d4116829f07ae141468e41a792be354464786370c8e0f946734193891e12644c98db7237a4a620b6c1f11c0105961b5816c81ff2c6c65e8a9119de069c07f8193080e059421e8488832714242748cdf03b60ea48a087f11e46187426981931c010ea61d48cde83b713a466f853909a6187479187f122821264440842b1326076a0c9c1ef125227da07fccef034e13a40c984070aa21bd407f869d086601241ca93b7086a4a64387440789d2337c3538409234632ac24c85c0832713a466f84c1032612242d983a3086a0ea624c842b0b81064e26084e919be1a748cf840709a60e2c32286ab072a22042c1869d233e156435686cd07522f2c24c914124921fbc3f881930f42085c49343a98d9a1a748cf855924de10d43a98499091e20cc6db86470751160e5d986591aa1101e30e87451e46453c3f88407228212646a844c189d2337c26085b32346170424c9141086a1fc41ca8f231c5e187426944c18d4213a466f8559075a13049e886eb09a61b2430e8f230e9e1fc441d91410932189436d866723e6145c4ca85828d4f0124759461d836e4a020d3c1a719dd0886110932a88cf17fc329404f8caa119c027846c837706ec35344e9889213a467744f38c3a4a12274c2ed163513061d6864485db0bb4279438997260e221b3c01105290bb61b38cbd05da337a015c9a5134600aa1a3c1f107220f5217dc63308764c1432a42ed834e110c8d284c105fe0bb417d42ff8a3617bc65b82fe85db111433b82ed13ee32bc2a7926f0ea63c8c38a84d3068e38ba176c4450cce146c44084e905da134c988895e8983110c8d2869d00924a1494c8637098227dc67381d11739130652384e907210a7e9378753238a3c8c1d181b70a9e0f5470084d3037238940e483830e2a0a7c14d814905ba27dc7ed8599063a13023b3c70d07a51d9636681490a9e10240b5916524661d141ca87638f42466a23cd2390bfe146c63a84788e2b06dc938470783e60f52322ce2f08650d9e32283668df70ec40dd8ece8c8b191427946d5871a3e7a322c1a70e2a24bc37a858319e5170637a8dba8b671bd45ee4583875a02121b3c36709e514be8dd92e289e71c0c66444e98c6610ec070919d0caa45c498284e78bf20b121b3c367034d0dc61d783cc86cf32f41b889f7036e153c1b384430d3a467c27384d30192072479187f1059a3352273ce2f1c02122e1d781f289131bd46b144438dea33ca21ecae508131bd46994407a4de2e721b8c371034d100e37f89a086e31bd4679888105fa32bc5ce869d233e153c93783a30ea620cc3668a91125e335421a83a90926191c67343678dea32841b38aa91ac6139c34e80491d9615421b3cae515b6465c34e80491d9629421aec04925090cee8d286f51b110bfe1d6851b257610ca17dc8c911962092164c48b012d09f637f8bda846717f48cf822198d60a1a099c6f50265078606c91fe83b70ebc48141a78dfe33c20c1c821233d05961d7843282671bfc6ea410b8dfe361a07fcadb1ac62f745b28d3301bb14240d989e6811b03241658f54810b240c21940718bfe0cba025c1eb0ee100b608086b705f604cc0d382c9005a012c0468071010a022c06e864b0501037608081350d6e20042438e15088603741198634810b081c17f808504fa17fc8dc407182021adc164802d00e202361018b8b011604d2038c02d0202069c0f786b700e2081404582810bfe0cec37d407184f209dc2ff808b129624fc3828946805b040416481a703de04cc17d86b7011a01c4025802d0c8e))) (q (q (ReplayFast.packedGroup 6 0x3b323eec2790baa3fd22e0c5c105011f4e402879f048a0bcc18b837f06f642dc0c783311dfa09bc83247ab88aa432a1a4c3490f551e263c48c3b0f121bfc61e43b3972a26fa11cc6d3237a4afc11c83b28f9f27ec37f89f887eb05d41fa47cda37a47f204ec4e109c6176c959406180c202740cf83d48f97075c6cb42e594821bd452141e585ca1c0c0f247ab9b421bd46ce472f8f561cba37cca2714521be451547ad8f5a099c8398e0904a2276206acec70242035208bc1171d8e044c76647c993821bfc4df45df897613e2163c2c70bbd1f169cd8a32822f045c08e8f2a8f7b0284052851b10691eee77b829d1e3109ae135825121011e6e3cd87ad9de21e9e1278f088f3709443cac26720e51e26380870318ad1e1e53486f514d91e1677b8f1b1de20b4c3c0877d0eda45ac8a3403d9e363c24778803d1e091dee5708adc8ee746343fa42218e0208823b8ca1b0dfe28623b2c7651e2e099c87d476584d609a478447519dee3c6434c8ecc8e6f3c247c790fd04764272392c24f20811c76a00825d048e3bc2387c12f1fe51bae7018f948dab048c08b8f968d9304ac7f446bf82560f52153d01320ca0a9c84146aba19e1a7e36c90d2878342ec86890c70dbe0f04667467b8f0e0f9a32cc03f07cd000e6fe8003224518e601a9315081d16e62dc92608bdf2c5c58c848d162914fe03a853e8bb327cc03d89d08a7f01dc6224079936201e456440f381e62c62265c8030529117e29f845f0532132a2e0c0431d1516fe14b83908b6713b417541e1818e4a8a0bdc0d9105605dc0bd81e08b073c74923455195020dcc32a453d81c204da10cc14902a24b3401441a7801e08640d341db87564f442b681da8a770edc09a42258436089229ccefd2196104c86445378b6a1322296c0f3248913c677e81111f0d13a630684e780b613662e382350ee618e221ec43d01664b7413b44c3842e09e2260d27f0271122631982fb01c2139a243c07700f2298223fc4831c29110606c84408447088c3a84443862245d2181c457060510f609487e688571554485440f806a1afa204c5a11159101e0148b4e82c314540b044038a6a11fa1fbc6430c7e191c04b859687eb0e8c8e543f3817a24f21f2c4f117f103d605880f487bf156c42543dd93d21c9408b8840878f3b8418f84c2878b31fc13c404b8e02012a1d8c6672621012e381804b19e90b261ee83df05910be634e82f90cfe19d434e804925a10e760708134859f1bdc518408587da2f92025c08500961bdc38182cf19ed0e5e29e875285f3144c33d935a821719fc08542cf8a26220478382cf05f217bc106922524710be638183bd071a07d490682f919450b3e1de8f0707ed05860b083f28217478c08541eb91ae454a042c6f70109042e33f83b0810b1c0c0258cf70e06042c0428cb0821707ac34e839702f24d241e2810b059e10cc1ca83c70f5a1e8465f86cd2336328a1cbc32d197e0e5c783839d00924f2404b43c58a2619fc0b183c51be907ae0f589f8878b1f1497b43b18f8a058c6fa87b925ea0a1a016c0fb005907ae37b81ea86a712646aa41eb83d60d4a1b2c499249107ae0258f070e0602142198395077a0e34440839d1d8607ac1b28ffc873b144c8f9867b0739012e381804b19dd0ea67f68fe10e3a134a1cec049250a144c8f98675235a251c439897912c20b7c0a7842c84fb155413e43939c0a00b21c4c1b3036e2f121bec09524290dd6410873686e71a7c34d815686cb042c614836519fd0d6e24f8d7880971bdc02583538e0633da167c2cf18110d2637b87031b910ca60a892fd113107ee25881fa85ff05ec04481ac85d713e42ec93b4853f05543e6427da2ee29f2025c04b07e908962bf85f71fe908863818a2e820f017c08341fb82aa16a20efc6a9076231ba0d3c09325c102a678490fd21ee43e403f8f8e8097012c0d3404f83be03fa025c3bd009607ec942863f0c8e1a742b584b1009e467c99591f90a3605f42f780a90711013e34e919f077a07ec94286430c7e191c21993490a3615ac97f93cb009e007400a85bf035646a40f580a0809f4cac32585f3233e47e428d80a9009e0e3427c8143018a102a10ec01b02ee4a920f3c1e71ff9050e161916f058d013e1c98225046e134c76b90008097013c0258881104a0df40ba83bd0d3a47e4995804f0096073c97f8881104a081c10180270d9206cc333855502861bbc1ca92a70ea63c8c41981c703920524063832b071e48b4162414383661b94325839d09b24a9c26987530a7a0b12027c56b0bde369c412404b8962012c44081431049012e28d8c750d3a467c9a48ebf104a007400a804f0816191c02592850dde02842a0927703ba121a027cebf104a081c1018015004605e434e919f265647e428d856b09f214dc296853b250a192c027821d03d6088210ec0e505420872110d2071c55079e1e28ff2834f069c0f384b102d210cc1ca83bd039e07d49bc8a8302aa1b520f3c1a70866079c1d883bd03ea0ca4258816902a23e741e28f9a83cf069c0f342098c664d5a0f3c209077a0e340f3870315460d4c55541e7896205a47e0815503cd08260a8869d233e2fa41de81fb250a191c31b85550442199c25c8be70fa21f6429381b70f921c6c53f8d411a8611dc69e41a7841212c40d38881068e199c81e829e834f0bac44086770cfa) (ReplayFast.packedGroup 6 0xa5c01f83d502da04b40978f87058e3d543718651219602ac30d845503f217f443641f9880a1814864840d00760c0c0d0d16101a500fe867879b0186012c01f869f1bbe1fe433b867f05f61c3c7aa87ab011f0d244c18b6c807f1c3c0ad401f84b6007c0478ef1008e396c72b9065210641cc1349081007e17f43de86b9034100fe12d801f011e3bc4839906504d2420401f83cd1cae396c2da804700c20f540d186510852108c27c86e70f51068e05281a30a4500fe841803f1f5e08040d0c6d9210d00fe3fc82970b6a420c0ad82af20c21b8c30584050c0a41f442e840d0b4a00fa047c01f0f2a419200fc25b003e023c12a81f904a6093c02383d51d3a3a7c87d8ddf0bfa02943de810b03421ae401493051f82440425990f683f33a047418255008e0f5485d8257219a377c2fe80a50f7a042c0d086b900524c14723408f803e096c12a808f03f2094c12790fb058e011c03085b50ff2377c14b80050186012c1e683d51eb643f474e83f31f1e044c06f82d703e61e040d1915f0a461034213830321ed07e67aa8879219e16d43fc8ddf052e0bcc37190cb080a181422a90c9081a169418187b10e121cec40786270af61b648698201062e3edc85d90b706620e7a047c01f04aa096c0478253049e43ec0238061128616d437e8297055e00141e683d521fa3a7484e860b01be07cc0d181a10b9a148c7e08405081a43dc87c85a508a200fe01f867b0c4d023e43c90cf12860abc848860b052e16d402383d50dc6432c2028605219210342d284510c4e2024406916b22be1da41f38f87007e3ad40d08fb6803f096c3cd80c30096023c12a81f9076a094c12790fb008e377c2fe80a50142146c00f805f1eb6484c7c7811307410ed616382550f3621e47408e83008e16d42fe80a10f7a007c350869d1042186c1da83c083f3023c12d82550f3607e4129824f21f6011c37e85fd014a028428d801f242614aa0fcc8791d023a0c02385fd0f7a1a74295408f84aa023c0adc0c300961b8c32a84050bb611ac4ac408f84b6095437186510caa10142e58943081a0a5c157808f049e43e484e90fd21ee182c2d284511ffa189c0fc81a1101a3f048af8658811f19544a182af052e103437e80470f36433c86590c921221694228860b0c4e2024406916b22be1da41f38f87007e02cc75a8fb702b6023c440847c8e4b3bf48658f55023e088212ac25504a21e9a12acefd04aa42ea12dc72520ca404c12d90728e4b0924392902c8493092412390ba84971c74125902c911b144c28b91708e7314c439c45338a664a52445c56b008e4b1c3de444d889a3022444d07f21f2095c88c4887802a0392442cccb00962c7243ac9230e0624ca401c6c50a2e0292033c80300cd1f2e77993d28e0308843e5849f092a21d43808da28f9722146c984971b2d075e0eb87ca88df080c23748858e02287a2ecc6b522cd06660cc85d9135d15a63bc8f7e882f15a478d426384c6444c20b8f1284cb444c83e825721ed098e20884131e2d098613090531dd209b4820426184ca09841318f1684cb43ec1328f0890fb339437a8ce08bb721f488d88851ed511be34e9285050e3bcc2ed846e8def31d412141d783ae1bdc6df45699dee1de4766452b8ad214aa171c4a905c522162299114910700241a485f30bfa0fe443ed23708aa11447b2487b8f8a0d9c24f8dc90de6371a248d07f1de204647c042a389220d9c24f84951b85030e32a80c30bbd04ce151846a8187170c32886430c7e1e6c32380970d3a04cc74090cf1d0617cc2fe8b6d237a218c43d82c7099645c4061487b8c86191c04b85ff0c7e201434f422f9f0e08bc83247ffa5da1ffa3b8c77125561f72278c4f11ea921e6866825721750ba685d9065066242da060c647012e190c31f91bd0d4a0a5477590b90042030410b82e90a8e4d042ae868690ef04647c348759b4a1c0c6e643679b661bfc6da41439d2a0d9c0a147ad948601dc5ae419f8346067c27c479b8406081c11b45f98dfa1eb2275c5f9058d0c6e10183748267195409985df11021944321831b0b861a7431f88650406291c27585f30bfa1a948de86c71d96064443682c70dfa250c3cd812f1c0121b640082950bf221ae00c801101450a8e8b982a322e11eb66ef8134818711ac2af80c2899719d477c40c38186132a099c6510bbe18fc09982030ca2191c04b831b0b8613ac1e683d51d1a1b1c1d781f3032237fc41291850dfa377c23580d50f59122e9a4848a90d348e40f945df96421bd458e44eba6ae170a18dc31b1625086e44086430c8e15ac30d820305fa0f341ea8e8d0dce1b940f882951dd642e400c80210182085c10d818908160ba41fb9341095a1a1c2ef854681ab1fb406a4399873213aa432c65110c708dc30d813290c309fc1e6892b07a9097e12f824704a6414a12fd01304be420242ed07f08a241f2428c11b10973e041238f7e9083162c143483593fa1bd44fc482b957e1c0c567481f944e1bd45154817936a1bd44d84813a2263e5471a907c90230e8438182ce900b080c46b916e900715b4895471991ae050a23ec47d13561bdc38c4801855e3b5a3b8c5c124721f72110c2210ee111c646284708ff7401c1298fe8853b3ac414e8e688fdb048c08e8f668fcf3abc14e80008b97172c2da86048fc329dc30d8eeb27d91f7e36a8f150236)) (q (ReplayFast.packedGroup 6 0x83c1d683ab068a0d0c0f987a90f7208048fc40b78b66053474040af815e195205ac821265502be0038651015e09c443140af8ca2001c05780d1058d02be00386510baa0814295863f110200dc49280d1001e08dc9c385b5237a0fdc92a8805274901fe3ef83031df901f677e87770ea101ae91c880280cf48e442a8242805f003c7fb401f84424ecc40840078caa001c2ff801e800f019c84190650186012c00f824500fe01ac16387bf1e8e0aa400390810b3600bc83983f30d6a3e046f587810efe0a143fe85e50bc210340759316805f019c00f806b04fe001e84190651e8e0aa43df8e551cb2030c025824504ea3bc4839811d05b61e043bf87210af2001c8f0907e800f00bc0698007036a02bc2ad86d700fa14a40c7874f038d01ae05a80671de201fc8419065003e091413b83d500d604ac3288f8104762004830406b80fe007c1e683d5009a019c8419065048a01ac830823b1f0202cc07281dd00ce41943cd801f20fe0ddc09187c524a642d203fc01f00fe02dc94e87be816f195403f804300ce420c83280c30096007c12282750bee180480982a70b4e134c05b810f01c21c5c1fc804120f902de033801f00fe09d411b80b70c02010c3cd80e5131e0024929870120fd01fe00f827f00ce3bc484190650186012c00f824500fe1efc7a3811d055200bc300907309a60b6c10b87810efe1c842bc80eb01a61b640038959210e01f423589e3031e3eba075c44908ae45cc83e407f803e019c778906504ee01fc83f81230d92088203fc0672106419400f82451f0208ec83080b7055e0a32033c0670f7e007c94e806709d6007c03387bf253a007c6f7807f0ca9036606f89c48183045c278407f8636019c3df801f079a0f54300807f216a04cc033807f06361efc00f83d5079a42d4300827522e6030406a86510c8e176c37c40c18c021efc8b982751dfa3d548648997219501fe00f831b00ce1efc13a807f0182045c3e740c18f361efc2da8275058e09147418e81219e3bf47aa8f8700b604443e286dd0182434430484d880ff007c30080670f7e09d4122917300fe019c00f87bf04ea045c30091730bb627d203fcefd1eaa3e1c02d811100fd019e00f80d9253a007c03380db8bfe09e206cc01f1bde019e03380b58caa007c13a886480cf007c13f80b50636030c00f8301009a0f54033810f01c20364095865116d64cbc26986010bee012c3cd8245076a016c06d807f274e1ea41fb86790d55036e26983b500b60bcc16c87370f021db43ce8231065a0cc40759183062a42bc358837f0db2063c7e6407fa19e432c86485390c71019e180806700d702dc15792dc80cf0c6c00f8301079a0f5402680b50bee17b430084490186012c122807f052e036c168833907b64e9c328814109521e6c74190cf21220e7c7c3806b03ba42d40f986410a2a165c033865b0d3d0e7e30593cf230e202498b4339852e0c6c1e683d50ca208d40a0c141216a191c3d44235a19e432c86490910b4a103c30587b480ff007c1ea83cd009a1e6c2fb860109a64cbc96e843d076a009406f81f3031608d403f93a708c2131c3d786790c2e0f9211ac5f70f5239ec1cf407f80fe05063ef87ce80ff433c86590c900fe3e1a05ac6550636030c025801f048a17dc30093e9060238841ea83cd072a108c08781f1025607bc32884050e6e0b643c0877d0eda1e743ac916b0ea2016c11a82310ae215dc1968339016a085c0a0835706b22b445658a5515ba0a76282866282830cb40a040eb9f1643a411d9098816b3884026879b048a134c99785cf01d61f9c14e82f3085242bc05a83f70e1910a602586b10ce60dfc25886d902a24c647e640b58cba19e42af80b48847007c1808e21009a18049f4831b0186012c12280e901ca00ac14b80b308460b42213ce7b0dd1108e1ea83cd01be07cc0c584050daa02a43e28e8d13f627ac1ac89ec880b391429c836687a3207476387f51ed90f0639280d504410c6e18d8654876b1eec77e439f8dd210fc8df42d19dfa3c6477b82d30f021df43bf876d22d61ff43a882d10166001c072823508924c5a18dc01f0bfe4e92181c87721950c0613b801e84b713dc9954257882a1ecc42f421393e2012c4db413fa31a04fa00fc6550426007c3cd85e90be6095c12d869d11021a948de8ecb032109a613483d085f7011c74a41a383460f52134c3ad0491068647786ff0341096e00f844c84af030c0258c0084930ebc0c84213803e4e8a0fcc30113b906863798c5882b742041349072818b094c12790fa81570924816403f8426094c1288f16803f1954062801f007e07e46ef85b5008e420c08780c30096095c1638f470ca241fc30d8455015617f40d0815b07aa07c443641a188d60f6c446831a82b736446ce88830926366a055cf47210641fc22a86e3058e1fe414b85b502b6101430283f320fa10347c0803b060602ac0d04257825e3fa20fcc7bf202604bc18340c5807e023e83287951de100fe12a801f0186012c124803f04a6093c87d904121fa1fe46ef804703f20b1c12b85fd011e05b405180c50ca1023e6ef87f921fa023c36c9100811f1e6c061804b0cee19fc98282fb1c12023a12bcf5b21fa1b8c87c840508aa11ac67086ff19c507e614b810f055e04a484e8f8f0eee1a6201fc249021e433c81690bb04ae43342da87f91bbe) (ReplayFast.packedGroup 6 0x40108297056e18cc97a803b048a17fc30083f301120114087803905ae1e043b0876d013e084480990571c063dfa04fd07d0dd6445a01cd02d01ee3e1c864803904221cac9ba40458f8a0114046c12102263e5a022c0f710f6432a01dc01f011a291c00282070002185424185af0082007c0108297056e18cc97a808d008a17a42cb8821021e0ef400283f307aa0f34265808903de0e54014803b0f0e04f41444045821e00140d0811f00770114950845300760ef41f980ab05ae1dfc2bc9375109502360208001004218cc97a8005056e0a5c00f83bd07e602240468eab0512032c048cc4f0dea312a046c0452542114c0558121103d02267aa8f6d1e8e047c9d78f2a804300047528004803f00240208001000a185410385e90296027c2838045003e008415b863325ea0d249508453023d008600085070c2a081c2d78483104217a40a585fd0bfe205404680910112066c01080bd08fe04dc205819e811b21ac0cd401f8bfa075c2d78483104217fc3de8043003e18cc1a4849b09320b3c1d0401f8906134c0f2808d003d047e7aa8f47048e3cfa08ec3690b79010606180410bfe113208bd3230269027e2ff87b6808309dc020403d807a027c86587ed1e29027e08f81211df9010606181a0807b3d543f68ec6800b010401e8005013e2204237409f840622049d9408fa656310404f4005800a194a028c245219a42ec7db87d30bc90016020800100a2048c002803c80cb3d547a3824f1eb500166ef83cd07aa1fe40028275008e16ec10185fd0bd218ac241815711ae0dcc1ba84ad099647e499287bd003607bc0b383bb05ce0c9a028c03d0082080c08b80010082048c01e8def088e0ef4099810f148e047414b805100ca00fc832909121a23bf41458f5480a30104091803d1bde00040998a47088e120c101810f023a0dcc09d81ef02823aec02885e902ae0a5c1de808f09961e1c144802902a23ebc7e78ed50ee63eda0a0cdef079a0e540478f010f0e0a24014813da6f24ce208ecdef088e0ef42dd84d3044e01440478787023a1d1a099c001008200f46f7844701aa023c7554123808200f4101852b022f120c9d9846e80b717fc21c403f807e016c83240f7a192114c86540ed84fe111a032c05b0246019202dc03f00b502b614d8ef680c3013415e929e807b194c020803d008e080c3d480010b760184241810f274a0ef413a87f91bbe111c14b862b02da46fc37486d10bd6028c02b805f015e4e8c16b877d22d603b407b80ad1bfa421412790fe81ef4184127909c81db3db47a687791e5500f601e827f022d016e1358ef0807b0184241810f274a1ea49a386dd077a000402085bb0406045c12280f7016203b415e86bf0b1e18a42e782f105b21e043be876d0fd600f4099908521fe43ac02d8331046104ce3fa863b1f0211d483f4117a74a1ea40208203000216ec24181bb075e4d1c047819080c3000402093a50f52045c3298047006215ac2dd820304ea1fe424180610c5646fc37486d10bd6068a08bc117008203543e7411780020104223811704ea194a08bc0010082080c3d493a5088e0f341d78881048a0af436e85bb04fe02c408b86292165048e16d87850f021db4091908503fa447a091c7830e65047616c87810eda1cc414d8742811f0954047411182260a6c7c240eb8342031607580c502b503ae43c906481ab035407540f7848a1b742dd820304ea02c407686070c56134c07b829b20c242b42738ef681ef3db47a38f4d09d23b1a076c11120c903ae77e8f55023e432a032cf5507a23d1a020c06508ce01949d282c10082308c1ea40db8ca600041d484830c5602c41cc804b13121bfc4c6405d9b2e12346d1404180ca036c02e800100ca0b0402086290c5e18cc329848301d90106032827901d6017407b80650582091430092f5079a0ebc3e788a50082475415140eb80ba000403286dd0582091413d82590906045c05980e90c5603aa08bc7cf09221f7c088d09121a213a477e40f780ca119c9d240ed9dca02c2075c887016346fc213405d80ca036c3d44041884a41fc82890a7223a3e5c88890f90b8e1834701805d01620f6402085ad0ed603b43f4870b05e60bd432b813d05de439a032c06501a64e8c075934704924eb2075c0650899035e2db93b080cb0b040618065025e0c1c7f040658002034424180c30582010c28380d300c2035c2fe80ab27420294050851b003a0194071814d06e613e206bc2c10186010c06b80b31c7e381c28f80e481af01143e78851015702ac83240d3a7de0344241852b274a21d49d94045a196011483f40d184be419497690cc8187092c38e906480ab04ac02a400385a61e043be876122d6000a057d0d121223e1c865847501ed02a662183d480fb4cac0f9405580d2077484540078eca433485d826d1df90006003865100020b1c3df917f01a100063288007000245fc4314001800e02bc32880d310c61c9c35b810f0baa030c025820507aa0f3432a812f03e207bc363834506860d042da89430dfa00dc7468801052e035c0708005003601bc03e81c1000203ac10f8649264215042be927304021c6401480550342044413392ad01510446722823481d7163c30c80eb20aa157a000ceaf1d3a3844740800104ce08ea075c5cb07fa4bbc19140d38caa219400382710ca202bc1ea83cd0d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x192c0128043009e111c094812f01a24fbc49083cf032102360698788809f0004002804f011a192c068802527dd023602180250042000400288810c86192c30782030b76011c11492312749013e02185730002001409b80250042192c062804e8087009400280010c9600fc9f78043011a04ac010800500020094325803f04d1023601080050002192c01f802502724fbc027c1ef1d1a0642021c001000a192c01f80250042220432186470c1e04d409d808d040616ec8df91bd0376077450e822900861e2446b833b25fd010e9318190804b008400286470002192c0128043102a023c0948099025e013c1d4810f052e18cc06a85ef009603b2027c001000a008402180251102190c307820301462e2a021c0050086013c046ca770581013e02180250042000400288810c86183c10180b5012602349d280050002192c2dd86330042080c1fb84ad110206ec32191bd0c1e46fc2b5921d22a601142728bff069a013c97f40ed998e331466540b580020014047c64b04fd010e00080050c9609e401080050c86000409a80990126025401288810c1e080c021808d81463a82021c0050042190c1018001110216ec8de860f237e165c0128245021e191c32582970c660ac410b80d5274a48748a9804509ca2ffc1a692ff039e17bc025808e804b091400280010c960094046827b025e04a400080050c96023440a83bd00860ea2046c75d01d9009600080050c96023400080050c9609e40008005026a024c04c8245077a043c32580250c1e008432180b5043603d4269800b1d4103d614b86331fb2035407a9065219a42ec7c390c92122167c2ec40f590260b54229877d06ce104407a40d5a1963e5c88c8e3520fd02d6122810f1102291c6f7921d22a609e48db8e8d011a024c289888d11ae2ffc0148ea126c605a414b863301aa02d416a8fb31ee61ca47d740f5a10242a49e78f9881d704a470340e383ea04da06cc9ef13da03648cb89ea807300e47aa40d581420bdc1748cfc816b16a40fd8153146d010e14b8042811f05a408e8f731f6e3ecc7d793310aea03d203ec2790d8a4cac023851724b900ee88c8f15082a4442010c0050002192c295802100761ea41ea8279236e0f3414382170b1601f404681ef0d6e0dcc0ab832f0cbe13941a683ba80fb000432582791bde011c1e691b707aa01f402f81dd0aa2023a03ec001079a46dc1ea86b706e6037c03e408d87aa04b413f4089a0a6084488940659e7e08447b24011802202340444043a00e3de47f9813f1fd100ee00080210c6214ac002864b008603bc01d80b500ca291c06a878701d6380409d8a7701c503ae0f782890ab64ce492381b30ea63c8c0e3814f02a216345f8802881ab00fc06a812d1c01019605a8001000a008401d8ee30c66010c20186310a56192c307806501aa3aac01e83f301c7187c16040d581a200fc023822881a71fec7f940b58002001432580ea80770004002864b088e00ea032ce2f07aa0a1c85a81dd0cee4c2c1bb85968087000401080430406001435b87a906e60af4319864b0d8a2234226887d11120194229826480870014000864b0077034422640218a560ef400080050c96183c26980b5004216ec0238ea1044e09141ea803b0086043c096828f0015014686690cb00a21044864400b804a0bcc00590651f0e433484890bb0b8a454435a876f045e1e7c2ce837b21a60c5c174400b817a0a6c830800b1f0900967aa8f47004a3da2021c001000a183c01085bb0a5602d402382271d420f341ea82030086017c0ee8103216a0ddc05f930b019b07ac3d4404380020014307828f0076134c41a80110222022201dc52b0002001401085bb016a011c113864b0eba00ec059886080770004002860f004216ec29580b5079a1d741ea82030c961adc06f87a9104201f2010c001000a192c13c8001000a134c0218c7916de1adc103864b01a202d4295860f034200845238289007618bc4108291233e21aa01dc0d109a618d404885b7019e00ea010c0050002192c06881a109a6010c63c8b6f040e02d43078eab019a18bc010819a819b03442698635012216dc066803a8087010c061c001000a192c13c404380020014307864b016a0344061862f09a60684021812f102a1c7a021c0431dca008407140c38c6a09e42db8287034102d600080050c9609fc05a40bda1520a6c7b440b58002001430780b50b76192c29580ed01aa080c01f92eb044e068475583cd03c6005c4108135027607740a040b580020014325827b007e1132051c1eb2749028607b8f548077034401d92f0808b144c33a86bc803f0a648524011808a3caa002c005000244ec00080050c2a007c14782b1040e0b2405a8001000a185400f80bd040e0a3c31882c925ce0a540088019237e1ba436883af056220549a380a101a20642050c2c9276617ac0508135026e07c405140a18142030c06081f8817b001400080bd056216ec00f8615040e44ec0cd82c90022089c0558652817b0014000913b01a60004002801f040e185416480b584f202ae2d780b0813f4ecc32940899f0e045486540459eaa046c7b3403b80760a92020c01925bd00ee7a3874d1e55007e00f8652804b002c7954021804a02d49b6401f800a007c00090ed0562185440a803d0042045c3e24021856216bc2ff818c803f007c1de8041000a) (ReplayFast.packedGroup 6 0x9689d82c0802317fc32980110bfe0a04003800100c200ca008c5ff0502454c00080d70022001410280251716194c33b85d507ee11f46324039a41a1bda019c0250bfe0a040088007000a31fc01e87cb241a00cc4468263007500962ff80250ca500d61588cb8804b17fc1408005000e01a40339153002231fc09d920d0a262ffc0298eb8802317fc002800700d20f5403383cd03ba00440f94019804a3bf2005cefd219a002c8644011800e0f5400283cd00aa07748a986670bfe0a0403480670002035c1de86ad048a081408780190052194c3e5917117fe2fa430785d518fe01641d6920522763adc26f8011042e0c8402884d30c6a02f42248038802305a400882f7006a112431984d3017a00e601c829b1d8e095c7b240399dee095c85240358c1e18d407f829703620b6c8fa878105ca457c0a98ed51e5a3f2c7e48f311f8d00861e683f307aa01541604019850e144c33f92051082090a005c0a104ad001e01093a5000a001c00c83b70bae018c01b82e1001601aa010c005000e00641db85d505c2002c9a387a9076e175c031803700ce200a00cc007000a09cc3298019274a0064002800704e609bc3ee8e8d0f5100660008005000e09cc137860f00161f7491c92ab0ee20104218400780fe002c3e78007000a0814164800b013e0082003c00500321b1c00580010c9601fc1098e8d000d0066005801900fe1f3a00cc00100320b240028205006a4a1430886d11736194a01ac00b004301fc41a4019800200840058005006a006403f82210c963a341408081057a00ba01ac0050baa000430780210016081432586b703d62e2c3b84021801603043e78021059203040058005040a000401a92850c221b445cd8213275a1a7499583af0e0d00d6060800b10690086060800b0042084a019ca210e06285a010c0c100161f3c00285d50002183c060800b040a0f348a986b711ae20d474680d8803f035c0c14007800e3aaa00cc07f0f8900365118a6f1451002e010865300421adc0058005040a00042e885af124a1f343d4852b0016001449286a10bfa00042e883b7006e01b40378057003600840068815088e043c1de8a47089a0f3427680b700320d0417186bb09a62d54014931912d60c947238723003e3274209803880330a5c15b80af05ae1df48b5841704ba0062010c6b70002002c0068447000a08142ea864b0d8e0edc11f8261004206843c486a50c6218bc3af40218002192c00580050baa0edc09c86c7247200840ea8e8d03e90086000800d001600142ea83b70c96111c130844c801b003400580050042194a012c0ad1d8d00862e8853a801b002c00285d50a75002e0058005056a002c329802100161adc0028205000209c42d785ff0c0200340198159004900ce2ff85af0c5202c4004402589a6000439185af000a174410280090c6a06ec8de86e90c2627541cc804b12b2017424c848f1b250036000800504e2009401084d30016091408783bd102a1c8c021844908c6007c00690d1205a3e1c77e8539006616b423a84a0801b0b6401c8781006a104c8af872107ce003401f4043800a17fc2e8875f04864d1c3d4403f8b5a3dfa01ccef705323ba200fd04f003e4322012c00b000a0ad409a40218016001415a80010c5618c400586b7000a081409a82bd050202c42ff87a88033415c2b4902080231484007903d103206dc5d3400f954e1bd4551400b80020014005800f274a000432580190502025404c800b0fba0754002800f0baa183c35b820503d6454c63286750042134c23880108043000431980e3025e05a40f3811d1f3d006600080050016003c2ea860f0d6e08140518020801f15ac32585d5040a0bf41e68e8d0dca3fd412185bb04de0084007801900360fdc09a8217038212b422e400b8002192c00285d50c1e1adc102900d004a00240f5915301ae208477986c526560084632865f0cea121407d84e50502150c005808a804b000432580050baa091408783bd004a205485c82b1026a0a5c31980991fb200e416d87e10f023bcc3b0806501121024828904f0822114c1b34025800a000432585d50c1e1adc1028025019a0082012c0a9058100861378b8b026900460fa871e801705a40a34005800200140108647004a002c01f80110c6218bc073401180420014323800b007e03ac000864b004a023c084850b0022034444086430c1e46f48df8ecb27dd00fe00280010c9600440688021001620540128647007e27446048c05092e432c7cb911920a21c8c83f80f10b4204fc38287fe807f030c008c021000a000400580251102190c2b5860f040616ec02682bd07ee46f431a84ad08ca3fba005c02500420014323803f00160b040838001000a002c160864b01a2004413c8042801700fc01280210002001444086470c96183c10185bb07ee46fc0dd84ad0016042485a83af008e222c0464047800200140108647004a080c44085bb0376002c01f860f237e192c03e8109075e4e92005c021000a080c00085bb07ee12b43078881237e00fc01280110016222c3e7400b800200140088021007e011c0128213048a004410188810b7606ec321864b077a498c02784d32172002c115404f842e0362021c021000a009432389db13ba000432590b9052e18cc99a80d4807f0004002864b007e00f401280b513a1009601080050002)) (q (ReplayFast.packedGroup 6 0x19f403f8891080e153436683f70bfe467c3268b4b0c4618cc36d8003169901fe0db8819130a0fdc233407d968a2adc81e8bc280230e3c0db815102e6004413e807d00e601dc6ce8da3143204041ce407d836e1b340a884a70a1a05cc455921b0e8a1e846498333066e0e0a036c1b70ac5019e356806100ce01b2037ca77058901b635680610dfe332a035d1350589015602a921a80d318ac055406780960e62030c38b09a6018458f806119820184005838b19ea019c17e81f1170a1e641ca8ba10d9a06dc659926f02ea06e43a9901705063c8c0a48a7925024a1c0d280c71fd6338c49a862f0f15019e0328067174227ec02e8cb280cf4d1c31b8647174227ec0e88cea80c3193c00580650dfe0182032c3af270901865cf806b0dfe073c005838b0ad6018444081f1170a019425481630a2a021c8f58fad0322088c1268e51051e24cc658836107f613240bd8ec880cb002c0308799072a07c45c281b30ace073c2ad8029094e14043348cb102ea1a4c032814923d64a1c0c88cd71c72209c02687db192610dc1ff92c319d1019633486cd0ab63af43e887d90faa1e843a78837070a4c3c0e54061801601840d9855b196249bc3a98f2324e227e2030c38b075a316c9e88eb3268e2314189830f05ce14c41fb84c7005219a4729862f0c9603a4601405da57a0f7a005c00b0b8500d637f8b4680170e2c269800b0d85003637f8a94801700d437f8cc1001a00d437f838b00160f4c1ca83ad075e01840148ba10d9a22042ad89111922206c49b8cb3018e033c3a98149262206e467191c50276199c141805d236a06bc7f589350f16138427182dd0c521fe413791bb26821fda030d3791741002e366800d006a1bfc440855b079207bc0058029174206dc4408509126e06ec0308ce30a3a187467587450c8e453c9a3926f1965002e0db8561094e46cc3a287491e46453c3f287d50fe210ac91e844b00ce2f4c032800b0735019e9238ce308e601946754035997e33d403486cd0c4a033c22488810ab60e2c30e874f10761b6c33386b10d5e01b41e480670cda06ec2c08035052616bc2dd90c121420a6434a406999ea32fc0db91d100523384034806d87a60e541d683af173e1b344058cb10ea60d8c0dc8f231fe20a6c53c406991020f240308933037501862ae862f07e21a040ce8c95231100d62c08f6122160a4c29b400d8716134c01a8559019e00340348ab915ba26cc49481b70d9a158424e8625099a1414940845915961d140308ad4801b00d40348559089201b4517885710b2284c28481b70c3a14747918a2d0fe248f4747800c80db033c67a849d1d461fc479187c71c66149c2ab4069806a0e2c22480e900d201ae37f8cbe80d31894067855908921874366874f10761b6c35886af1e6a019e1e48f611ebe192c2d786ed0da618d201ac38b09a600d403389b10dfe26ca033c0350192019c3598ab915ba06dc2a792711e461fc41668acb078e4d141768ad5092e376a033cacf0dfe2b4201ac0350f9d01762ae9274806b00d402e86ff00ce3304082849f19b1019e2a780c9078e4d14176815103863c8c3f8923d092e33aa032c64706321a32005c3c70bea002c0dd4061809a10dc70d405d806a1bfc6bd899b1332041424b849f1b8a3a3c6da403599c233d402e8cbf019200d401483c719ae29e43a28749229e1d0464283d3072a0eb41d7880b1769017667a81f3079203242ad803500520f1c66b8cbf00ee1c543a4874b0e821cd4642805d092a49144408651268e1bbc317862912c246fa02ec0c9024a03bc0ea8cb080b3465c6a940579426465c505405597d60652029c30b268d010652187d7083e010459d40518ec61f42027c1b30b05013636681b70fc9011e38a8f0d0171010e3a0835f2315010652187ad00ea4aac581403f871e10ec8b88488807b08e404e403b82e201dc20f4039836605c4008403582a2070c3a487d523a5009637d91c103aa077c0418726804305cc00840199a960d7c61b40118a0646cc0a88c5e8017161c2ca8683032500260a8855b036e22ac908817300ee3522003c311069500168cb8d58800720e427f4001800a001c03480010e4e00dc3294001800a001c10280010022000c137802122760b040758009131e494c9724003802200140038069040a00040058019004a44ec160908b24d600244c786471d1e494c8e085b9048615fc2c492e70c6a015414b82450732012c7f08fed1fe6402480285ad0005009600c800b000a001c0348025006a422a012c00b000e00940004019801600440038005000200e489d82c1016604ac00480190ca616bc06d401980d2006463f4039a2761afc16040359612435a005c011000a001c000827100160af405992dd016601a4095865307aa31fc0048019a7ca191c086400b8022002c1e0800b000a001c138801107aa0f3485a86530c8e00f43e2400b800a09c43298011007200240028205000216ec4c781bb0ad6043c003803504e20914034860f18fe4d9432383f70dca4d0409d86fb021a12b405f80bb0a8e00ec26986350032112422d800b00a602f40c5892d1eca0a6c852403b842e1a1c25d84bf06fa014a01cc005000e09c400883cd0ca631fc019c3ad0f51002e86690bb0d6a002a008c005000e01a42ff801104de019c01c8517006604a42e0403380020014003801104de) (ReplayFast.packedGroup 6 0x1c67b40098c6603842994007800e005c07e40078086005c65f838b09a6005c58e8017000e00244fc810b0052154c00580111962011c5cf401183da05e401e84c48013002c00186f10f31001e00380171639001e00b88850ab6005c001838b09a600840038011005e00245e18a1103660f7c7608f0d241d002600b855b0716134c0108007002200bc0f980030012454c14385fd014a19941dd81991dbd00be55b89b114a6011c5554011802e0e2c2698021000e2a4c0088d43039a00bc333867f065200a2017ca1122a60a1c61885fd06be0b2c03a80a51df5004600b838b09a600840038a930012037c8a982870bfa02940018cb1106a11340cc83a505963bfa003c0170006415401480070cca016c5494007802e008482a802923461a841c584d3030a0eac9dd800705ba0c4c1879153050e02940178151006e35dc6188a11090e004201bc151094e156c3658565036e36e490d842d0cde1d143a486df0f4201343ea838708560a0c22f864b1fa63b64225853f094500be8d1818507564eec1899153014a0a1c350834f0716134c00189b10f0e032403c82cb1d8a00bc01b4021802e065c0298a930042199c33f800900fa00a2010c01722a60a1c0c885fd00422f0c6a18d7702e202e41af920a80430a1c2fe915303220e2c00b8003004200a425485131e02088c277804b0cca3eb483a835f196100860db82ab179a2ed403d802080a7065c00b90550052014c02e8667001201f202ec05320aa00a48d18197002e000c8a991e300ba0f249dd82dd00be2f0c6bb80891861017e0a88665085901761e9839500b74de45cf4053802e2a4a005c00b08f1005e37a80170006330a00bc0170087000c29540178c7a0a5c1c780030d22010c37a80170006002c0f681f117462c8441a805d196900f6268916d007a017c0af805a8087010c00187668097000c1dd4043802e11e40018690807b4cac143831f1c99005e14b8017071d00962498cd30f8648f200bc0250dea000c00b8b21036e1a44004803d00861d1490d928104323392021d14f174649bc65a403d964206dc2a69055234600a42b187491e461f543f8842b247a2e8c66d84130071005e37a8016804b0a5c1c786f50006005c0cb8691164227f40048105050e127c39f401780062a5a008c2cb1da1002e1e4820d06261372004c6670cfe36e401440038006012c58e87030007000c00880610012002c4bc897b1049002e00180110716018422280090cce46942698881104a0de444e93111199002600880610006042c0148445063a0c7c1c5854900162204412891f007a1a748cf92911bfe146c00b89a71dca0f2426980092759005e01e91a503e21e648d4839509a605bc457887f036e074c1cb89348023000c008888112462092005c015002e2092004c64b0541000e001800900162204012806d075a0c4c02940258012002c0128043150e22047838029123e240c1ca8b9926f22c42021c009001600941c5800309a6019c0218a9280cf010c0058a3711023c1c014869d233e2fa4033890324260e542708a4924da2a2c0ba83d709261264547868d1519019e42d81930762219a021c00b11023c1c014869d233e2fa40c8806712060e5403f912515ce202c5878b1500861d5203fcdb902a201fa033c1930cce36e443f4025871600f4783869d1d960ebc17e8545275a191c04b89030406142c772892103d2107427282a10c96487200ccc6d11cd00260018067001200946d6898913162b0c19d90550032199c0438da880db1aa419d91e31c95009600486a90006019c0128d71233e415400c8b3d156230b45dd8d6d011235a2012c0090006019c1c7806d158a21c44378a63011a484c012831d0d7607d47f1406d80121aa4008919f20aa22040468667162601b46dc808b2281023682a834681174a6c176406d8fe23c8c0368cc8811301ec01c40198032077a01fc4a90a260baa00cd1c10e4e0752004c0191ade00646a78ac3000630ec1af80110d3a3c1c8cf8da9007e28640048b50807f30ec6cb807b1a9e0d7c0b98d971b522d4401f815111b6367201ed0b909e5006654480110d3a000c783919f16260e3c2a680191ad234ec616924906ca127c6b5803f141d00662a681b727de00f46a68d4902a2158c03d827d0e923c8c90880190faa1fc421582cd07c210ec503403d8a9a05cc1af88ab007a0bb203fc42d0cce0b74297403d86ca3652001c003007a002c03f83ad0d520a1c36283131d7101fe044803d80fe00440459153236e487433b867d11020fdc01e408b802201fc001848111b1020e03682ec80ff17fc008c0671999000e001801100163c1c0148089050e199c18e807f0106233444e903d10e5020e005808901060a1a044c5ff0015021e5e4903d16a100f601e92848023000c0338dad00220a1c3338f071b5235bc5618db916a1004600180671b5a3c1c6d48ac3131626242fd9133072a00445e4937916a1004600180671b5a35bc3018d971e0e36a46a78ac300222d42001c003001617fc8a991b7010719dc33e83f70ca501fe34e86c509ca3b2c1d78545275a0f140f4400380064e947838d6d156234ec0b985ff22a6199c18e8549167a0a040a8807317dd000e1c78217274a3c1c34e807f1582153436685ff22a6467c3ee864d0cce2af431186330db6000c415407f9e0e1a748a986670cee))) (q (q (ReplayFast.packedGroup 6 0x1fc43f98f230f8229e490d80c702924d4491584cf07c201c45ec88c707dd01c628284010836106403985dd04b606aa035c8c311820fbc5e8405780ba0024033804b0dea18cc02b80990d4e02a202bc03900ce01fc8ce8bd114ae0e9c5d7400980d6017400480390aba019c37f80710ad6012475993f7010a0fbc19a805713990216033884d108e213c8cb885280e31bd402e804b0c6601ac01c800902c2145403387c500e2273c50a919d232e010c000808300df05f43508bf3241a11e41e484dd03021dd474381aa80d70174025800903e2017e07086330876334429e92a3230a01ba004c00900ba017c37f806b140626cc3e286a7010901ae37a800900ba017c02586330072019c8ce807f00d6285203fcc5d00921a747599299004d01ae01c85130dea06cc2a78071136a465c2848171029e020c484920d0331017e025863300721574070843b19a2110439c922b08da0fb431b843700d606cc37f807f1a1a017c55c8eb30a12279c6a2407f8dfe153c03f8eb31a560164282849324f211da03fc6ff0dea1dec6e7806d1b82124c655406ba6ae461403540098072157403386f50dfe00244e688471092273c4188f0700fd002637f86f500721574033854f0002000c01e80e10c6610ec0048cd108d21ce4371922b08da0fb429a809d013e023c5e2409fa6ae009c0c88a5717722f442e48bd8813b3acc04c88d30a2620bc5f9402786ba190c34e88310ad6157403f801d004e4cec0c48ee108160b8a03fc35d0a260be496c934080b3016468f405180360c1201cc0290072014403385e30dfe0e22028c02900720554179805109fa019c33886f527ea4d847148bc7092e012434e9299177d00e601c805d07d20174027c6f5194d00e603f8051005213f42a7809d013e45040a880390232013a04ec09d00fe00a40078a9b014218b204fc7f30e821fc479187ef229e06cc0a88171248e14940e2407f80a2043c0148067013a292c5d386ff175a01fc03b409d80a2000c033810f0e0d01460148051013a017404f81b30bc61bfc686409f815e01740148051013a06cc04f85e313fd027e21988810052027c0108445116212d204fc1b3013d02be02e802900a202740d980290bc6023204ec0671172272445d86f5178e01745d3804902aa19c47598bf717621f6438d93ff149e02b4010c0490ad61a741ae851b088a37fc9a4919f2532190c3258021013902b637f8bc480a3017402880290dfe06dc2f18ca48157019c5d040a98dfe023a04cc6ff1141014601484fd00ba01440c58099088a199c9b085aa81473ccc8a284fe8133014402e81b70052178c033800700e1014602e805100520264050c433036e027e2f1839526f22a0a04cc05d00a200a404f8099036e1bd42f18aa706a2340a04fc1b70bc601c204cd1a30052014402e81b709fa153c37a85e300020a7c5538d21007a2f9c1f1804f0cce349c0779153050e17e424440518052019c02e80990a3631d4028856b0d3a0d7422288b11bfe4d24440919f0c8e192c010868b0b2a271404ec51b148e07c417f803d012e39bc03784c080a3026403384fd013a13f4033854f0d9a1bd44e78baf17720554338879909720e54028409d88f208340f8866726c2271a04cc09900ff10cc1ca8067110206dc2f18a4b116601fa04cc1b700ce1bd42f18bae812f080417d81a4811f019c5d68a5515ca2eda033c00d00cd023637a8d0e801b00340f68126811717fc8db802c81071bd450640718dea281202fcc8300bd00b628d8070801b019c02e8083075e10cc024800d005a3acc37683c3010a142437f8647011635146c08913092e208a045ccab15ca125c6ad40858dfe284c5728a0a8097134c025800081070034284802d00ba1bd403b8001007a020c042808b011a023c014851301262b944be897f00e230ca049c1ff12d201c4615408f8fae19c49b08d46811b053c2a7836b00ea05945f1919524121d0401480c7019635f46a387f30aba18cc41f82cd233a48ac24b8d72810b1bfc37a85090a9e363c0db8cab1252178c217849f092e372c01481a11b82373c30085110109022e2848079234600a4338935926c20d6a041c02d001a017403b86f50f8a28540db8ae50bc6283403c802880ef1bd4284854f00da343c50289291a4e000401e8633233a348403b88070fe23c8c90d8a7901060524063855d099e48ac1f0841b1a590036414805d075e10cc0064079830a0eac2b685130d42483401fc03f069d00b603382fd005a019e01b8000805b017467c8079105214240f7802d0a9e1bd4033891315ca1d046c187f3247a152c00084931afa00f46bc86331906467402f40679a8e35740db8cab0002178c249848f007a00a46aa80671ab102267fa808785764d5a03cc05d001e01b467c81ef005a025c37a8d2d000200f44a78d0f1a06153c03c80290a2631d40228d210b9201c42c6407982e622ac6dc835f0cce454c2c6406d8dfe4962016c06d09ea05fc016406d820206fc1c940458bfa01142d1406787da10ea030c6c7124a193202fc6f51b1d01760018000809b156c026405b8be22102029c0030655012e00185be808f000c74640458d360112021c69b099500f60018390806f000c1c6402f80064562015c00300550086257821c802f07c42d84011875a03e2005c0031611001e0f8847907761e62001c0170006) (ReplayFast.packedGroup 6 0xbc210403f805e136c0c8402f804600bc027803f166e2aac5048e0119fe350c0db8018807f001401f404f805e013c011805100e63804549835f00ae01d476e80a50bfa3f8c17d828680af015c508407799ee0e9465f407380a200bc0118a41168a2da41af8e0107a62cac03b80df15dd0146017800500a238041e980df00e500be0178cb1000a2c3a017c023009e0f2c1d7869d011e38041ea919f00920d7405292990d8e164c084802f07ba27e2047c04f07960ebc0028b111c022b9c8cb8b0c809f008c047804f0e5e012c3e28e0100cf06dc033408f89b6008c70083d3072a027c002801d012632fc0db8b9f011e2a4a04fc585003d00ce0c891a50511008e01184790ece00cc1ea80050006008c8d2809d997e2e7c6589197194501be37a806f1691026628d8097050e1b046ef927a80671d9c01191a50d3a0f540018049250a18dc94c8ae7163a26dc23d8b188047008c01983d280470264011800507a6037c5cf409980461cbc03283bf15e1008e0118093963e001467a4023804600147009393196102461b690c28047073c7008022811f05c4718873d03a5007600e8a2e811b2adc5298aab191a2b72042cbc31b1632a455b40839aca029c5ef4035803e00d40118689167101de367807680ff32c41d18b9e80ef1a5c1fa40738dea01ba038c0551bad008e37f801e802b008c00a8203040e3b8c0728633058501be5798b2f232e2cea036ca3d16621f5c591406b937a26b44dd87931371019e9ce801900b34b5469a4057902e28c4500833f1411014637a8b48809f0014397404b9b1a1bcc6c5404592f225ec0dd403f8dea2cea01ccb11074a2c8200fcaef166e2d145958c8d16cd00765088a011396323450440198ab610ba007c00f1ac9005e3798b66801f1bcc6b340098d4200fa002c6ff001200140554009800a003c37f8017003a0024002805d001e1bfc00b801f003206cc1c083a324de05d43a9829d1e46016471985190669007e69291971aad00660078005002e1bfc00c801da32e32ca00cc00f00ba001437f8017001201b44a583811a4a253455283a302ea10d414e848f00b23a3c695401780ba001435387a8801f12ac002c039000a019c0078017110222bc1f7400f800a00e478380490a261a74219800f0d8a45a40258395250a15ac00b888125320fbc8cf864b003a080c103840b058a0b8c063816f07d629e200bc0390952001478380491d661a74219851300021b148b485d323e60f240338215233e0be42ff801d002a080c0b58190801f00e400285130012019c00788b91176489a007c0391e0e10cc1ca80491d664a1434e85130952220494c86430ba6003c54383ef2692467c10192f90031003e9db84351a0e123c6844005800a019c0078009000a005c00f804f0a9e06cc37a804b1afa25fc4be8d4702ea011450a8e331e4608cc3f888071af101164be897f0072144c63a80450f3235e41ca829c809f019c37a808d178e2aec06e8d46803f000c00b80670679005e01c8513003e005c0be91a3241a11e45f981f100861374026c3c90001010e3ba915d00a206aa00bc01f000a005c01c8513241a1bd455d8d0f00d630ca00fd0550071005e033800f8dea2f1a002c1b700121bd40008003002e003c002801f1c6624a43a28505229e49bc0ff89690466355200fc0170dea003c0008003003e013c01c851318ea00f40048005052e019c02b9197010607fc4b481f105fe1e643ab8045072a06441208d5509320a740b791a9035a12dc636401f803e003c28480170dea00e4289919723b60dac049401f800200f400786f50006005c004800500864674315890527be007a021c1710086465c1a98caa8087340c69083a30539003e00080030072144c5f98043009a043c00791a308f201bc1e4801322ba1372007c04d021e005c000800300e6003a026c0390a261a8436285dd17e6199c00b86f5001201c48d1847903e228ac0268a2480e300e428986a10d8a17745f986670002000c37a91a3241a01c40268d21159a01ac624404d8d9a153c2b08505093215bc3f787f10fe63c8c41987c114f21b6c22b844f0832135402640718dea349c569809100d714240c340178002000c37a80090072019c5ea88d511a62ebc00b8bb915ca295c03889cf12521414119806a80e3019c5d78bb915ca001c52b40178072144c03391a318ea2f442828499125232ac4e7801714ad015e4a8894f1a06134c1d18175008a0a74690404f955e465c5534005800a349a004c009009e12aa004c04f00ae0174004803900ce01c402492850c6e07442ae856b00924fdc34e807f253225cc1f740718072144c027805703660174004810f0aba153c02586f5011a18cc8ce80011af2201c3f88f2309ae072455d80c702c248ac0218d8300de20b40ba8d46809f015c02e86cd009e1bfc3d480491d6632941168cb2809f015c02e8009021e00e425480670a2600040258633233a01c40b08c75008601bc027856b08661a7422293490792174c3de80970b260642027c6f50d9a013c1168cb480e3017400480570072019c03f807100e7019c08781f30dea153c1e9839526de2a5a038c05d0012043c007c077001d015e0338057015a019c02b88bb1172017401c86f5178e0fbc03f40578012019c02b804b0dfe2e8437a80390a2a1574033854f0c6646740358807093e)) (q (ReplayFast.packedGroup 6 0x2ed2003c01119460054008803f00361994003800914d2013c57f40098022005401f8665001200649db8b9e803300440038a928017156c56f814f001500260048015234600fc003801114822d145778b6916b20dac0b8850d00f631ca00ac0111946000c0cb8007002200bc00a8b1c800f000c3cc80df0012000c0088007110224cc0104011800a177c001800905fa00440c8835d0d8e01d42ee869d233e191c00280230a9a006451c8b27165201ec0124019800600241ae82fd0022064436380750c9618fc002869d00460064015801d15ce0144033802680570dac1aa8a3a804f1a748cf800306ba191c00282fd1102007451b8bf500523ffc01382f916ae225a011c003001207c428d809918ea001423c823d006601d449d85fd000607c402f80051102008463688970932225200fc059273e4e7474993b680131ea4011801f00060bf40088009194600bc00a400980060bf40088191004600240f8872d148e00b40158cf50cd6328a016c061057e04c2015c01d227a025c421824c8047001400fc58516ce007c01f87e2803f161400f800305fa1cba00ed07b218a091c128825320963c446ef910c803733e400140198cce19c404740158ab62e7c9b78a9280272adc9b78bc2801b2cac5a28a410f262cda005cadf10362f82004c0911a6a0d546b24003801a005400480190006002c350818507560d2c95585ff00f2004c8a940038032000c00680150d4200240f98e01000a17fc0074019801a005435092910011005602e8003000a00340048015003217fc8a9805b1fea199c9c0820b004600ac00082bb0792193431b8ca30ab6006c6a18d6715561b34023801c803701dc00d82df0f46437c1ab8ade80570ebc3224023824e005200ecdb923ae00a43a28513107a1884362401b9b1a2adc3658697029e0d5c370878d0619006600a8003000a003400491a50002016c2ff808b1fea25ec4d5896312920aec48787a2802b000c002800d001217fc02d8ff5002a07cc1e9800f0d3a0eea00ac5ff005e4d2494880010d1e0aec3268637196200546858bab1a6e1b341594015802a2f0c3d18be0802b06cc91f91970eb6363442286cb0dc1003e14386c50cce13ec289802900fa36e49b08aa2801b01743d486a70006005400280590096003c0069197273e07b49ce814f067e01c2006c0050096003c02c83d3072a037c0029197001a006a00ac003001201240028225002a00640f983af1d961bb433086a307ee1a14101933b03ee251a00cc3d3072a0ebc00c8ca30037156c046936f0106053c02a8bb480330214685401580ca4e5400a8019003a008c8cb89470035008e4b0801a803b233400dc04d037500660268044802b0194017800d194632fc8cb8cb0801b2f7c5e18bab176a19ac1ac8693120206dc366919b05be472401487a502de14543c891270351000e004800d0006085c00a85ff07aa314413c806308ce02040058868801b002400c80150bfe454c00681850756468c0ed80792776004e8ae8bff00263a2a006c009002a454c33385ff236e016c006801b113e2da45958b45166e00b416f83a50d2e29048d383570f2e1e3c184820b1fe9006e00a800922a64e042ff91b7001a1bd40de852116762d2401682df05ca00041ab8711079200e486f4019801a002400a85ff00322bbc4df8b2b003648348d192390a262d64520803b0051006e0398b2a8033002400a85ff001a006490692390a2600a437a89c315e62cbc521817100810066006806e802b1cbc006c0090ad600fc00c80031c0238bc10b801506e207cc24588810f92026c00e8b59166e2bbc5a28b6703b200345b1875324a6191c2f38b5f006224c401481630a2a014c00d801302ee44b40158069098500762a686ff15e22d6c960800c803300641d786450b850066024803f0012220404f93490bfe1a748a9805b03e646dc90e8ff525320be49c083d5111a0ab415d82b9021200a4035806d003203cc7bd8f751efa0ee4794401995d62ba43888a34801b2c3c9378b108013015c03f803f0032008c021856d003a00341d58185034238bc0048c31183a00a43388db8808701fc01181f30086006403f803f0341023e77c802880ff0064011807f011e0034604408f8032064203fcaff05121bfc580819100ce0dc200ec1ed001a29a200cc05d00ae007401181f3001a27e465f81b715260064651401d804601fc00e804380ba00041e48042803b00743d4407f80ae007401181ed000a0eec717809c80eb0a1c2c882fb0499007601181ed00ae00fc00e8067000100760028b9f000a00bc00e800100060f2402492690dda191c29681091f063e241278f90803b017400e405780ae177a039c06f168a2bbc8cb8b3680af008c2e1805700cf000c1e4843280af008c02b837103e5015e2e184451bfe00544408b6d276620942c7864b00a3050c6f340438a3605f426e820d2346010a023ccf7074a32c2017c07f197d008e011802f008e0f4c700839507560eb42c6878705120014027d3b716f5011e0178023008e013c00283d500060f4c1ca83ab152601448d180a500ae01d476e836b1945015e4e593b71401014602580670f89013e023802f00460f5400183b30e5e0b94290807506d6468c9e04047a5a600ba01fc0470d4d00be011802f007e013c5348c2915fe3164618833f00ba1632027c005007e) (ReplayFast.packedGroup 4 0x8037007a01740028ca3000e000c0f782fd07a6006c3864007800a001c0088015001a005c8a9866700161b2c004920d0a2600a42a980191c390026389800f0ab60024009400f95de2d145838b368017001c00b85ff001a00440028b6900161c4c350800e802f003400a8011000a007400f8016803b2da45f08ca91bad003600a8011000a001c440803f005e00742ff9153236e0be4014800d0aaa4edc0a28012803b00d49db808517be2ed436681b706de05cc25240158022005200cc7d5106e1b6c3119356802b00145494011800a001c00181f10b320254008814924f6497c948872d002a1bcc6e38dbd17be2d9c1e980191ba2145497483ba803306cc2ac8a7d0fb21d3c0f081ca802b000c00381f1012a49ec9488011000a2da46eb8d8d17c206dc6468d6725d2145401481e10a1d00160028b0d000a001c00a91530cce006400e91a3241a144c01486f516ba028c1048b60803b00640038003002a17fc02d800500de07bc04483d48033001c00a85ff007e0d743ee808700010056002872f0006001417e803f00690046003800303e2025493d92912732497c2cc856b11022e1402483d50dd208940d3844327064d0434384bf097a057417f93332606384a004d3b7067e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29425 : (runProg 6 (evenMask 217) (s29425,get4 s29425 0) p29425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h62 h64 h78 h87 h88 h92 h93 h104 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29425 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R (R Z7357 u16 16) u92 92),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4833 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z5330 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2673 120),Z6084,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z164,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7534 u30 30),Z164⟩,⟨(R (R Z1041 u88 88) u92 92),Z4965,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2041,(R Z5461 u93 93),Z2041,Z2041⟩,⟨Z2992,(R (R Z6458 u30 30) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z335,Z4324,(R (R Z7739 u30 30) u92 92),Z335⟩,⟨Z1321,(R Z5085 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2245 43),Z5595,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R (R Z6823 u88 88) u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4556,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,(R (R Z5208 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u113 Z2507 113),(R Z5735 u93 93),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,(R Z7086 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3845,(R Z7414 u30 30),(R u65 Z28 65)⟩,⟨Z927,(R Z4871 u112 112),Z927,Z927⟩,⟨Z1866,Z5351,Z1866,Z1866⟩,⟨Z2731,(R Z6240 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z190,(R Z4178 u78 78),(R Z7592 u92 92),Z190⟩,⟨Z1102,Z4985,Z1102,Z1102⟩,⟨(R Z2072 u56 56),(R (R Z5515 u23 23) u87 87),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u107 Z3035 107),(R Z6540 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z369,(R (R (R Z4380 u23 23) u87 87) u93 93),(R Z7792 u30 30),Z369⟩,⟨Z1353,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1353,Z1353⟩,⟨(R u45 Z2300 45),Z5624,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3353,(R Z6869 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z602,Z4682,Z602,Z602⟩,⟨Z1582,(R (R Z5232 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u49 Z2526 49),Z5767,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,Z7189,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R (R Z7444 u30 30) u92 92),(R u1 Z45 1)⟩,⟨Z986,(R (R Z4916 u78 78) u112 112),Z986,Z986⟩,⟨(R u109 Z1925 109),Z5382,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2816 120),(R Z6314 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4218,(R (R Z7647 u88 88) u92 92),(R u65 Z237 65)⟩,⟨(R Z1142 u88 88),Z5015,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2201,(R (R (R Z5539 u23 23) u87 87) u93 93),Z2201,Z2201⟩,⟨(R (R Z3101 u92 92) u128 128),Z6696,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4432,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R (R Z5141 u78 78) u93 93),Z1397,Z1397⟩,⟨(R u109 Z2325 109),(R Z5656 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,Z6938,Z3434,Z3434⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4765 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u64 Z1632 64),(R Z5262 u93 93),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2558 113),Z5815,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3654,(R (R Z7248 u30 30) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4066 u23 23) u87 87),(R Z7492 u30 30),(R u65 Z116 65)⟩,⟨Z1003,(R Z4941 u93 93),Z1003,Z1003⟩,⟨Z1987,(R (R (R Z5420 u23 23) u87 87) u93 93),Z1987,Z1987⟩,⟨(R u113 Z2934 113),(R Z6404 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z289,Z4264,(R (R Z7691 u92 92) u104 104),Z289⟩,⟨Z1276,Z5055,Z1276,Z1276⟩,⟨(R u107 Z2228 107),(R (R (R Z5561 u23 23) u87 87) u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3237,(R (R Z6773 u16 16) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z500,(R Z4494 u112 112),Z500,Z500⟩,⟨Z1422,(R Z5171 u78 78),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5695,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3491,(R Z6997 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z772,Z4798,Z772,Z772⟩,⟨Z1731,(R Z5306 u112 112),Z1731,Z1731⟩,⟨(R Z2650 u56 56),Z5972,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3722,(R (R Z7298 u16 16) u30 30),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R (R Z7367 u16 16) u30 30),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4844 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R (R Z5335 u23 23) u87 87) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),Z6112,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z172,(R Z4142 u78 78),Z7543,Z172⟩,⟨(R Z1064 u23 23),(R (R Z4969 u23 23) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2047 u104 104),Z5485,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2996,(R Z6468 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R Z350 u87 87),Z4340,(R (R Z7756 u92 92) u104 104),(R Z350 u87 87)⟩,⟨(R Z1329 u30 30),(R (R Z5091 u78 78) u93 93),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2249 43),(R Z5601 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R (R Z6839 u30 30) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z559,(R Z4570 u112 112),Z559,Z559⟩,⟨Z1492,Z5213,Z1492,Z1492⟩,⟨(R u113 Z2511 113),(R Z5742 u93 93),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3555,(R Z7110 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7423 u88 88),(R u65 Z32 65)⟩,⟨Z933,Z4880,Z933,Z933⟩,⟨Z1883,(R Z5358 u112 112),Z1883,Z1883⟩,⟨(R u120 Z2763 120),(R (R Z6256 u16 16) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z194,Z4192,(R Z7600 u30 30),Z194⟩,⟨Z1111,Z4996,Z1111,Z1111⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5521 u23 23) u87 87) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3044 107),(R Z6576 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z380,(R (R Z4388 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1357 u92 92),(R Z5120 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2312 45),Z5632,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R Z6885 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z614 u92 92),(R Z4700 u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1591,Z5241,Z1591,Z1591⟩,⟨(R u49 Z2530 49),(R Z5774 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3596,(R Z7193 u30 30),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R Z7449 u92 92),(R u65 Z65 65)⟩,⟨Z991,(R (R Z4923 u23 23) u87 87),Z991,Z991⟩,⟨Z1943,Z5389,Z1943,Z1943⟩,⟨(R Z2839 u87 87),Z6332,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z261,Z4230,(R (R Z7653 u30 30) u88 88),Z261⟩,⟨(R Z1147 u88 88),(R Z5024 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2205,(R (R Z5545 u23 23) u87 87),Z2205,Z2205⟩,⟨Z3105,(R Z6725 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z459,(R Z4452 u112 112),Z459,Z459⟩,⟨(R Z1408 u92 92),(R (R Z5147 u78 78) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),Z5663,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,(R Z6959 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4773 u93 93),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1654,(R Z5272 u112 112),Z1654,Z1654⟩,⟨(R u49 Z2590 49),(R Z5831 u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3680,(R (R Z7259 u30 30) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R (R Z7506 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1007,(R Z4947 u112 112),Z1007,Z1007⟩,⟨(R Z1991 u104 104),(R (R Z5428 u23 23) u87 87),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u62 Z2958 62),(R Z6416 u30 30),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4272 u93 93),(R Z7701 u30 30),(R Z297 u78 78)⟩,⟨(R Z1301 u93 93),(R Z5060 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2233 107),(R (R (R Z5567 u23 23) u87 87) u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u128 128),(R Z6784 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z508 u78 78),Z4510,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1426,(R (R Z5186 u78 78) u112 112),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5708 u93 93),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3498,(R Z7004 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z776,Z4812,Z776,Z776⟩,⟨Z1755,(R Z5316 u93 93),Z1755,Z1755⟩,⟨(R u120 Z2659 120),(R Z5996 u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3739,(R (R Z7311 u16 16) u30 30),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R Z7401 u92 92),(R u65 Z20 65)⟩,⟨Z906,(R (R Z4854 u93 93) u112 112),Z906,Z906⟩,⟨Z1849,(R Z5341 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2712 113),(R Z6134 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z178,(R Z4150 u78 78),(R (R Z7569 u30 30) u88 88),Z178⟩,⟨(R Z1091 u87 87),(R (R Z4973 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2053,(R Z5500 u112 112),Z2053,Z2053⟩,⟨(R u43 Z3005 43),(R Z6484 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z354,Z4358,(R (R Z7776 u30 30) u104 104),Z354⟩,⟨Z1339,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z1339,Z1339⟩,⟨(R u107 Z2270 107),Z5608,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,(R Z6846 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z586 u16 16),Z4588,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z5217 u112 112),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2516 113),Z5753,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,(R Z7129 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R (R Z7428 u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R Z957 u23 23),(R Z4897 u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1887,(R (R Z5368 u93 93) u112 112),Z1887,Z1887⟩,⟨(R u120 Z2773 120),(R Z6268 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4200 u23 23) u87 87),Z7608,(R u1 Z206 1)⟩,⟨Z1128,(R Z5002 u93 93),Z1128,Z1128⟩,⟨Z2155,(R (R (R Z5527 u23 23) u87 87) u112 112),Z2155,Z2155⟩,⟨(R u64 Z3065 64),(R Z6588 u30 30),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4400 u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,(R (R Z5127 u78 78) u93 93),Z1362,Z1362⟩,⟨(R u109 Z2316 109),Z5640,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3388,(R Z6919 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4746 u112 112),Z618,Z618⟩,⟨Z1617,(R Z5247 u93 93),Z1617,Z1617⟩,⟨(R u113 Z2550 113),Z5787,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R Z7215 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R (R Z7455 u30 30) u104 104),(R u65 Z69 65)⟩,⟨Z995,Z4931,Z995,Z995⟩,⟨Z1955,Z5402,Z1955,Z1955⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z6356 u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z268,Z4242,(R (R Z7657 u30 30) u88 88),Z268⟩,⟨(R Z1222 u23 23),Z5033,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2213 43),(R (R Z5551 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3143 109),(R Z6752 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨Z1412,(R (R Z5152 u78 78) u112 112),Z1412,Z1412⟩,⟨(R u45 Z2334 45),Z5674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,Z6967,Z3460,Z3460⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4785 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5284,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),(R Z5854 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3707,(R Z7263 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,Z4084,(R Z7516 u104 104),Z139⟩,⟨Z1019,Z4953,Z1019,Z1019⟩,⟨(R Z1995 u104 104),Z5436,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u62 Z2965 62),(R Z6426 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z307,(R Z4294 u112 112),Z7709,Z307⟩,⟨(R Z1306 u93 93),(R Z5070 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2237 107),(R (R Z5574 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3263,(R Z6797 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u43 Z519 43),(R Z4518 u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1430,Z5195,Z1430,Z1430⟩,⟨(R u49 Z2490 49),(R Z5714 u93 93),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3505,Z7029,Z3505,Z3505⟩⟩,⟨⟨Z820,(R (R Z4816 u23 23) u87 87),Z820,Z820⟩,⟨Z1774,Z5320,Z1774,Z1774⟩,⟨Z2663,Z6036,Z2663,Z2663⟩,⟨Z3759,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,Z7406,(R u65 Z24 65)⟩,⟨Z921,(R Z4863 u112 112),Z921,Z921⟩,⟨Z1858,Z5345,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z6184,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z186,(R Z4166 u78 78),(R Z7579 u30 30),Z186⟩,⟨Z1096,Z4979,Z1096,Z1096⟩,⟨Z2060,(R (R (R Z5510 u23 23) u87 87) u93 93),Z2060,Z2060⟩,⟨(R u43 Z3019 43),Z6504,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z360,(R (R Z4372 u23 23) u87 87),(R (R Z7782 u30 30) u104 104),Z360⟩,⟨Z1343,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1343,Z1343⟩,⟨(R u107 Z2277 107),Z5614,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3328,(R Z6852 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z590 u16 16),Z4638,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,(R (R (R Z5224 u23 23) u87 87) u93 93),Z1575,Z1575⟩,⟨Z2522,Z5760,Z2522,Z2522⟩,⟨Z3578,(R Z7140 u30 30),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R Z7434 u92 92),(R u1 Z41 1)⟩,⟨Z971,(R Z4908 u78 78),Z971,Z971⟩,⟨(R u45 Z1892 45),Z5376,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2809 u23 23) u56 56),Z6300,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4210 u93 93),(R Z7639 u88 88),(R u65 Z227 65)⟩,⟨Z1138,(R Z5009 u93 93),Z1138,Z1138⟩,⟨Z2178,(R (R (R Z5533 u23 23) u87 87) u93 93),Z2178,Z2178⟩,⟨Z3080,Z6640,Z3080,Z3080⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4412 u23 23) u87 87),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1368,(R Z5135 u78 78),Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z5651,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,Z6933,Z3412,Z3412⟩⟩,⟨⟨(R u45 Z634 45),(R Z4755 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5257,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),(R Z5797 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R Z7234 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4040,(R Z7459 u30 30),(R u1 Z89 1)⟩,⟨Z999,Z4937,Z999,Z999⟩,⟨Z1967,(R Z5411 u112 112),Z1967,Z1967⟩,⟨(R u49 Z2902 49),(R Z6367 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z277,Z4256,(R Z7680 u88 88),Z277⟩,⟨(R (R Z1226 u23 23) u56 56),Z5044,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u43 Z2224 43),(R (R Z5556 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6761,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z484,Z4480,Z484,Z484⟩,⟨Z1417,(R (R Z5160 u78 78) u112 112),Z1417,Z1417⟩,⟨(R u45 Z2338 45),Z5686,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3465,(R Z6978 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z750,Z4791,Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5297,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),Z5903,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3715,(R Z7294 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z160,Z4120,(R Z7526 u92 92),Z160⟩,⟨(R (R Z1037 u88 88) u92 92),Z4959,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2018,(R Z5449 u112 112),Z2018,Z2018⟩,⟨Z2982,Z6442,Z2982,Z2982⟩⟩,⟨⟨Z328,(R (R Z4314 u23 23) u87 87),(R (R (R Z7735 u30 30) u92 92) u104 104),Z328⟩,⟨Z1311,(R Z5075 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2241 107),(R (R Z5585 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3270 64),(R Z6812 u104 104),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4534 u93 93) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1434,Z5202,Z1434,Z1434⟩,⟨(R u49 Z2497 49),(R Z5724 u93 93),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3521,(R (R Z7059 u16 16) u30 30),Z3521,Z3521⟩⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R (R Z4821 u23 23) u87 87) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1780,Z5326,Z1780,Z1780⟩,⟨Z2668,(R Z6056 u88 88),Z2668,Z2668⟩,⟨Z3764,(R (R Z7343 u16 16) u92 92),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R (R Z7362 u16 16) u30 30),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4835,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z5331 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,Z6088,Z2674,Z2674⟩⟩,⟨⟨Z165,(R Z4138 u78 78),(R Z7535 u30 30),Z165⟩,⟨Z1042,(R (R Z4966 u23 23) u87 87),Z1042,Z1042⟩,⟨(R Z2043 u104 104),(R Z5463 u93 93),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2993 u126 126),(R (R Z6460 u30 30) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4326 u93 93),(R Z7744 u92 92),(R Z347 u87 87)⟩,⟨Z1322,(R Z5087 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2246 43),Z5597,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6824 u88 88),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4560,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1489 u30 30),Z5209,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2508 113),(R Z5737 u93 93),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3548,Z7087,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,Z7415,(R u65 Z29 65)⟩,⟨Z930,Z4873,Z930,Z930⟩,⟨Z1873,(R Z5352 u93 93),Z1873,Z1873⟩,⟨Z2734,(R Z6242 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z191,(R Z4186 u78 78),(R Z7593 u92 92),Z191⟩,⟨Z1105,(R Z4986 u112 112),Z1105,Z1105⟩,⟨(R Z2075 u56 56),(R (R (R Z5516 u23 23) u87 87) u112 112),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u107 Z3037 107),(R Z6552 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z372,(R (R Z4382 u23 23) u87 87),Z372,Z372⟩,⟨(R Z1354 u92 92),(R (R Z5116 u78 78) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2301 45),Z5626,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,(R Z6870 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z609,Z4690,Z609,Z609⟩,⟨Z1584,(R (R Z5234 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u49 Z2527 49),(R Z5769 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,(R Z7190 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R Z7445 u92 92),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),(R Z4920 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1930 109),Z5383,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2818 120),(R Z6316 u30 30),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4220,(R (R Z7648 u88 88) u92 92),(R u65 Z239 65)⟩,⟨(R Z1143 u88 88),(R Z5016 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2202,(R (R (R Z5541 u23 23) u87 87) u93 93),Z2202,Z2202⟩,⟨(R Z3102 u92 92),(R Z6715 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z4440,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5142 u78 78) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2326 109),(R (R Z5658 u93 93) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3439,Z6942,Z3439,Z3439⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4767 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u64 Z1634 64),(R (R Z5263 u93 93) u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2576 49),(R Z5818 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3656,(R Z7255 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4068 u23 23) u87 87),(R (R Z7502 u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z1004,Z4942,Z1004,Z1004⟩,⟨Z1988,(R (R Z5421 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u113 Z2937 113),Z6406,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4266,(R Z7695 u92 92),(R Z294 u78 78)⟩,⟨Z1278,(R Z5057 u78 78),Z1278,Z1278⟩,⟨(R u107 Z2229 107),(R (R Z5563 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3248,Z6779,Z3248,Z3248⟩⟩,⟨⟨Z501,(R Z4496 u112 112),Z501,Z501⟩,⟨Z1423,(R (R Z5173 u78 78) u112 112),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5697,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3493,(R Z6999 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z773,(R (R Z4799 u23 23) u87 87),Z773,Z773⟩,⟨Z1742,Z5311,Z1742,Z1742⟩,⟨(R Z2651 u56 56),Z5978,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3724,(R Z7302 u16 16),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R (R Z7368 u16 16) u30 30),(R u1 Z12 1)⟩,⟨Z883,Z4846,Z883,Z883⟩,⟨Z1833,(R (R Z5337 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2688 49),Z6118,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z173,(R Z4144 u78 78),(R Z7552 u104 104),Z173⟩,⟨(R Z1065 u23 23),(R (R Z4970 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2048,(R Z5489 u112 112),Z2048,Z2048⟩,⟨(R Z2997 u126 126),(R (R Z6472 u88 88) u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z351 u87 87),Z4348,(R Z7759 u92 92),(R Z351 u87 87)⟩,⟨(R Z1330 u30 30),(R Z5096 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2250 43),(R (R Z5603 u93 93) u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3319,(R Z6840 u92 92),Z3319,Z3319⟩⟩,⟨⟨Z565,(R Z4572 u112 112),Z565,Z565⟩,⟨Z1556,Z5214,Z1556,Z1556⟩,⟨(R u113 Z2512 113),(R (R Z5744 u93 93) u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3557,(R Z7119 u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R (R Z7424 u88 88) u92 92),(R u65 Z34 65)⟩,⟨Z934,Z4882,Z934,Z934⟩,⟨(R Z1884 u104 104),Z5362,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 Z2764 120),(R (R Z6258 u16 16) u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,(R Z7601 u30 30),(R u1 Z195 1)⟩,⟨Z1114,(R Z4997 u112 112),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5523 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z6580 u30 30) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z381,(R (R Z4394 u23 23) u87 87),Z381,Z381⟩,⟨(R Z1359 u92 92),(R (R Z5122 u78 78) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2313 109),Z5635,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z6892 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R Z615 u92 92),(R Z4708 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1604,(R Z5242 u112 112),Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z5778,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3613,Z7198,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3996 u23 23) u87 87),(R Z7451 u92 92),(R u65 Z66 65)⟩,⟨Z992,Z4924,Z992,Z992⟩,⟨Z1944,(R Z5392 u112 112),Z1944,Z1944⟩,⟨(R u120 Z2867 120),Z6340,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z262,Z4232,(R (R (R Z7654 u30 30) u88 88) u104 104),Z262⟩,⟨Z1213,Z5026,Z1213,Z1213⟩,⟨Z2206,(R (R (R Z5546 u23 23) u87 87) u112 112),Z2206,Z2206⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6732 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z463,Z4458,Z463,Z463⟩,⟨(R Z1409 u92 92),(R Z5148 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2331 45),Z5664,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,(R Z6961 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R Z696 u30 30),(R Z4779 u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5279,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2602 113),Z5836,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3684,(R Z7260 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u93 93),(R Z7507 u88 88),(R u65 Z127 65)⟩,⟨Z1008,Z4949,Z1008,Z1008⟩,⟨(R Z1992 u104 104),(R (R Z5430 u23 23) u87 87),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u62 Z2959 62),Z6418,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4274,(R Z7702 u30 30),(R Z298 u78 78)⟩,⟨(R Z1302 u93 93),(R Z5061 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2234 107),(R (R Z5569 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3260 u128 128),Z6788,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4512,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1427,(R Z5191 u78 78),Z1427,Z1427⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5709 u93 93),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3500,(R Z7005 u30 30),Z3500,Z3500⟩⟩,⟨⟨Z808,(R (R Z4813 u23 23) u87 87),Z808,Z808⟩,⟨Z1756,Z5317,Z1756,Z1756⟩,⟨(R u120 Z2660 120),(R Z6006 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3741,(R (R Z7320 u16 16) u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7402 u30 30),(R u65 Z21 65)⟩,⟨Z907,(R Z4856 u93 93),Z907,Z907⟩,⟨Z1850,Z5342,Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z6148 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z179,(R Z4152 u78 78),(R Z7570 u88 88),Z179⟩,⟨(R Z1093 u93 93),(R (R (R Z4974 u23 23) u87 87) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2054,(R Z5502 u112 112),Z2054,Z2054⟩,⟨(R u43 Z3009 43),(R Z6488 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z356,Z4360,(R Z7777 u30 30),Z356⟩,⟨Z1340,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1340,Z1340⟩,⟨(R u107 Z2271 107),Z5609,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3324,(R Z6849 u30 30),Z3324,Z3324⟩⟩,⟨⟨(R Z587 u16 16),Z4598,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1571 u78 78) u126 126),Z5219,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2518 113),Z5754,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3569,(R (R Z7131 u92 92) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R Z7429 u88 88),(R u1 Z38 1)⟩,⟨(R Z958 u23 23),Z4902,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1888 u104 104),(R Z5372 u93 93),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2776 120),(R Z6280 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4202,Z7628,(R u65 Z221 65)⟩,⟨Z1129,(R Z5004 u93 93),Z1129,Z1129⟩,⟨Z2175,(R (R Z5529 u23 23) u87 87),Z2175,Z2175⟩,⟨Z3067,(R Z6608 u104 104),Z3067,Z3067⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4402 u23 23) u87 87) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,(R Z5131 u78 78),Z1364,Z1364⟩,⟨(R u109 Z2317 109),Z5642,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,(R (R Z6920 u16 16) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u45 Z622 45),Z4748,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5252,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),(R Z5791 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R Z7218 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4006 u93 93),(R Z7456 u30 30),(R u65 Z70 65)⟩,⟨Z996,(R Z4932 u112 112),Z996,Z996⟩,⟨Z1956,(R Z5403 u112 112),Z1956,Z1956⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z6364 u92 92),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z270,Z4250,(R (R Z7658 u30 30) u88 88),Z270⟩,⟨(R (R Z1223 u23 23) u56 56),Z5035,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2214 43),(R (R Z5552 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3145 109),(R Z6754 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z475,Z4474,Z475,Z475⟩,⟨Z1414,(R Z5154 u78 78),Z1414,Z1414⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5677,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3462,(R (R Z6972 u88 88) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z747 u16 16),Z4786,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5289,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R Z5856 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3708,(R Z7280 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4102 u112 112),(R (R Z7522 u30 30) u92 92),Z141⟩,⟨Z1025,Z4954,Z1025,Z1025⟩,⟨Z2000,Z5437,Z2000,Z2000⟩,⟨Z2970,Z6430,Z2970,Z2970⟩⟩,⟨⟨Z309,(R Z4296 u112 112),Z7710,Z309⟩,⟨Z1307,(R Z5072 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2238 107),(R (R Z5576 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6800 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4526 u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1431,Z5196,Z1431,Z1431⟩,⟨(R u49 Z2491 49),(R Z5718 u93 93),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3506,(R Z7044 u30 30),Z3506,Z3506⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R (R Z4817 u23 23) u87 87),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1775,Z5321,Z1775,Z1775⟩,⟨(R u120 Z2665 120),(R Z6040 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3760,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7411 u88 88),(R u65 Z25 65)⟩,⟨Z922,Z4865,Z922,Z922⟩,⟨Z1859,Z5346,Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z6188 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z187,(R Z4168 u78 78),Z7584,Z187⟩,⟨Z1098,(R Z4980 u93 93),Z1098,Z1098⟩,⟨Z2062,(R (R Z5511 u23 23) u87 87),Z2062,Z2062⟩,⟨(R u107 Z3028 107),(R Z6511 u104 104),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z363,(R (R Z4374 u23 23) u87 87),(R (R Z7783 u30 30) u104 104),Z363⟩,⟨Z1350,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1350,Z1350⟩,⟨(R u107 Z2278 107),Z5616,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3339,(R Z6853 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R Z591 u16 16),Z4640,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1576,(R (R Z5225 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u49 Z2523 49),Z5761,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3581,(R (R Z7176 u16 16) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7435 u30 30),(R u1 Z42 1)⟩,⟨(R Z983 u87 87),(R Z4909 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1904 45),(R Z5377 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6304 u88 88),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4212 u93 93),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u65 Z231 65)⟩,⟨Z1139,(R Z5011 u93 93),Z1139,Z1139⟩,⟨Z2193,(R (R (R Z5535 u23 23) u87 87) u93 93),Z2193,Z2193⟩,⟨Z3092,(R Z6656 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4418 u23 23) u87 87),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1369,(R Z5137 u78 78),Z1369,Z1369⟩,⟨(R u109 Z2322 109),(R Z5653 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R Z6934 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u45 Z637 45),(R Z4756 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5258 u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2555 113),Z5806,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R Z7238 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4054,Z7464,(R u1 Z91 1)⟩,⟨Z1000,(R (R Z4938 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1975,Z5416,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z6368 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R (R Z4258 u23 23) u87 87),(R Z7683 u88 88),Z283⟩,⟨(R Z1227 u56 56),Z5046,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2225 43),(R (R Z5558 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R (R Z6767 u16 16) u88 88),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z488,Z4482,Z488,Z488⟩,⟨Z1418,(R Z5162 u78 78),Z1418,Z1418⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5690,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3467,(R (R Z6992 u30 30) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z756,Z4792,Z756,Z756⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5300,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,Z5956,Z2626,Z2626⟩,⟨Z3716,(R (R Z7295 u16 16) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,(R Z4122 u78 78),(R Z7529 u92 92),Z161⟩,⟨(R Z1038 u88 88),Z4960,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2020,Z5453,Z2020,Z2020⟩,⟨Z2986,Z6444,Z2986,Z2986⟩⟩,⟨⟨Z330,(R (R Z4316 u23 23) u87 87),(R (R Z7736 u30 30) u92 92),Z330⟩,⟨Z1315,(R Z5076 u78 78),Z1315,Z1315⟩,⟨Z2242,Z5588,Z2242,Z2242⟩,⟨(R u64 Z3271 64),(R (R Z6819 u88 88) u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4536 u93 93) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1435,(R Z5203 u112 112),Z1435,Z1435⟩,⟨(R u49 Z2499 49),(R Z5729 u93 93),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3524,(R Z7061 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4823 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R (R Z5327 u23 23) u87 87),Z1781,Z1781⟩,⟨Z2669,(R Z6068 u30 30),Z2669,Z2669⟩,⟨Z3765,(R (R Z7344 u16 16) u30 30),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R (R Z7363 u16 16) u30 30),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4837,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z5333 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2678,Z6096,Z2678,Z2678⟩⟩,⟨⟨Z166,(R Z4139 u78 78),(R Z7536 u30 30),Z166⟩,⟨Z1062,(R (R Z4967 u23 23) u87 87),Z1062,Z1062⟩,⟨(R Z2044 u104 104),(R Z5476 u112 112),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2994 u126 126),(R Z6464 u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z348,(R Z4328 u93 93),(R Z7745 u92 92),Z348⟩,⟨Z1323,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1323,Z1323⟩,⟨(R u43 Z2247 43),(R Z5598 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3283 64),(R Z6830 u30 30),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4566,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1490 u30 30),Z5210,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2509 113),(R (R Z5738 u93 93) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3550,(R Z7098 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7419,(R u65 Z30 65)⟩,⟨Z931,Z4875,Z931,Z931⟩,⟨Z1877,Z5353,Z1877,Z1877⟩,⟨(R u62 Z2754 62),(R Z6244 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z192,(R Z4188 u78 78),(R Z7598 u30 30),Z192⟩,⟨Z1107,Z4988,Z1107,Z1107⟩,⟨Z2102,(R (R Z5518 u23 23) u87 87),Z2102,Z2102⟩,⟨(R u107 Z3041 107),(R Z6556 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4384 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1355 u92 92),(R Z5117 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2306 45),Z5629,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,(R Z6871 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z612 u92 92),Z4692,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1585,Z5235,Z1585,Z1585⟩,⟨(R u49 Z2528 49),Z5771,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,Z7191,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R (R Z7447 u92 92) u104 104),(R u65 Z63 65)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨(R u109 Z1931 109),(R Z5385 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2819 120),Z6320,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z244,Z4224,(R (R Z7650 u88 88) u92 92),Z244⟩,⟨(R Z1144 u88 88),Z5018,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2203,(R (R Z5542 u23 23) u87 87),Z2203,Z2203⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6719 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4446,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1404,Z1404⟩,⟨(R u109 Z2327 109),(R Z5660 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3451,(R Z6947 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4770 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u64 Z1643 64),(R Z5265 u93 93),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2579 49),Z5820,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,(R Z7257 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R (R Z7503 u30 30) u88 88),(R u65 Z118 65)⟩,⟨Z1005,Z4944,Z1005,Z1005⟩,⟨Z1989,(R (R Z5425 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2942,(R Z6410 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z295 u78 78),Z4268,(R Z7697 u30 30),(R Z295 u78 78)⟩,⟨Z1279,(R Z5058 u78 78),Z1279,Z1279⟩,⟨(R u107 Z2230 107),(R (R Z5565 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3252,(R Z6781 u88 88),Z3252,Z3252⟩⟩,⟨⟨(R Z506 u78 78),Z4502,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1424,(R Z5182 u78 78),Z1424,Z1424⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5699 u112 112),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3495,(R Z7002 u30 30),Z3495,Z3495⟩⟩,⟨⟨Z774,Z4801,Z774,Z774⟩,⟨Z1745,Z5314,Z1745,Z1745⟩,⟨(R Z2653 u56 56),(R Z5984 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3733,(R (R Z7308 u16 16) u88 88),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,Z7398,(R u1 Z18 1)⟩,⟨Z904,Z4848,Z904,Z904⟩,⟨Z1837,(R (R Z5339 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R Z6124 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z174,(R (R Z4146 u78 78) u93 93),(R Z7567 u88 88),Z174⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4971 u23 23) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2050,Z5491,Z2050,Z2050⟩,⟨(R Z2998 u126 126),(R Z6476 u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4350 u112 112),(R Z7761 u92 92),(R Z352 u87 87)⟩,⟨(R Z1333 u30 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2251 43),(R Z5605 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3320,(R (R Z6842 u92 92) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z573,Z4578,Z573,Z573⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),Z5215,(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2513 113),(R (R Z5746 u93 93) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,Z7120,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R Z7425 u30 30) u88 88),Z35⟩,⟨Z936,Z4886,Z936,Z936⟩,⟨(R Z1885 u104 104),(R Z5363 u93 93),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2770,(R (R Z6260 u16 16) u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z4196,(R Z7602 u30 30),(R u1 Z200 1)⟩,⟨Z1126,Z4999,Z1126,Z1126⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5525 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3052,(R Z6584 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z384,(R (R Z4396 u23 23) u87 87),Z384,Z384⟩,⟨Z1360,(R Z5124 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z5637,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,(R Z6908 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R Z616 u92 92),(R Z4733 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1605,Z5244,Z1605,Z1605⟩,⟨(R u49 Z2532 49),(R Z5780 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3614,Z7200,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R Z7453 u30 30),(R u65 Z67 65)⟩,⟨Z993,Z4925,Z993,Z993⟩,⟨Z1947,Z5394,Z1947,Z1947⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6344,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z263,(R Z4234 u112 112),(R (R Z7655 u30 30) u88 88),Z263⟩,⟨Z1215,Z5028,Z1215,Z1215⟩,⟨(R u43 Z2210 43),(R (R Z5548 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6739 u30 30),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z466,Z4460,Z466,Z466⟩,⟨(R Z1410 u92 92),(R Z5149 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5666,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3456,(R Z6962 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4781,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5280 u112 112),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2603 113),(R Z5844 u112 112),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3688,(R Z7261 u30 30),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u93 93),(R Z7512 u92 92),(R u65 Z128 65)⟩,⟨Z1009,Z4951,Z1009,Z1009⟩,⟨(R Z1993 u104 104),Z5434,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2962,Z6422,Z2962,Z2962⟩⟩,⟨⟨(R Z299 u78 78),Z4276,(R Z7703 u30 30),(R Z299 u78 78)⟩,⟨Z1304,(R Z5067 u78 78),Z1304,Z1304⟩,⟨(R u107 Z2235 107),(R (R Z5571 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3261 u128 128),(R Z6794 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4514 u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1428,Z5193,Z1428,Z1428⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5711 u93 93),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3501,(R Z7006 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z809,(R (R Z4814 u23 23) u87 87),Z809,Z809⟩,⟨Z1768,Z5318,Z1768,Z1768⟩,⟨(R u120 Z2661 120),Z6012,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3756,(R (R Z7323 u16 16) u30 30),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,Z7403,(R u65 Z22 65)⟩,⟨Z908,(R Z4858 u93 93),Z908,Z908⟩,⟨Z1853,Z5343,Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z6176,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z184,(R Z4154 u78 78),(R Z7574 u88 88),Z184⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4976 u23 23) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2056,Z5507,Z2056,Z2056⟩,⟨(R u43 Z3015 43),(R Z6500 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z357,Z4366,(R Z7778 u30 30),Z357⟩,⟨Z1341,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨(R u107 Z2272 107),Z5611,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R (R Z6850 u30 30) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z588 u16 16),Z4600,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,Z5221,Z1572,Z1572⟩,⟨(R u113 Z2519 113),Z5755,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,(R Z7138 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7430 u88 88),(R u1 Z39 1)⟩,⟨(R Z959 u23 23),(R Z4904 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1889 u104 104),Z5373,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R Z2785 u126 126),Z6296,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4206,(R (R Z7633 u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1130,(R Z5006 u93 93),Z1130,Z1130⟩,⟨Z2176,(R (R Z5531 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u64 Z3070 64),Z6616,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4404 u23 23) u87 87) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1365,(R Z5132 u78 78),Z1365,Z1365⟩,⟨(R u109 Z2319 109),(R Z5644 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,(R (R Z6922 u16 16) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u45 Z627 45),Z4750,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5253 u112 112),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),Z5793,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,Z7223,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R Z7457 u30 30),(R u65 Z71 65)⟩,⟨Z997,Z4934,Z997,Z997⟩,⟨Z1959,Z5407,Z1959,Z1959⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z6365 u30 30),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z272,Z4252,(R Z7663 u88 88),Z272⟩,⟨(R (R Z1224 u23 23) u56 56),Z5039,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2216 43),(R (R Z5553 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z6755 u30 30),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z478,Z4476,Z478,Z478⟩,⟨Z1415,(R Z5156 u78 78),Z1415,Z1415⟩,⟨(R u45 Z2336 45),Z5679,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3463,(R (R Z6973 u30 30) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z748 u16 16),Z4789,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5291,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2614 113),Z5861,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3710,Z7285,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,(R Z4104 u112 112),(R Z7523 u92 92),Z158⟩,⟨Z1031,(R Z4955 u93 93),Z1031,Z1031⟩,⟨Z2006,(R Z5438 u112 112),Z2006,Z2006⟩,⟨Z2975,Z6434,Z2975,Z2975⟩⟩,⟨⟨(R Z321 u23 23),Z4310,(R (R Z7733 u30 30) u92 92),(R Z321 u23 23)⟩,⟨Z1309,(R Z5073 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2239 107),(R (R (R Z5578 u23 23) u87 87) u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6801,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4530 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1432,(R Z5197 u93 93),Z1432,Z1432⟩,⟨(R u49 Z2495 49),(R Z5719 u93 93),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3517,(R Z7055 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z4818 u23 23) u87 87),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1778,(R Z5322 u112 112),Z1778,Z1778⟩,⟨(R u120 Z2666 120),Z6044,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3761,(R (R Z7338 u16 16) u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,Z7412,(R u65 Z26 65)⟩,⟨Z923,Z4867,Z923,Z923⟩,⟨Z1862,(R Z5347 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2725 113),Z6220,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z188,(R (R Z4170 u78 78) u112 112),(R (R Z7588 u30 30) u92 92),Z188⟩,⟨Z1099,Z4981,Z1099,Z1099⟩,⟨Z2064,(R (R Z5512 u23 23) u87 87),Z2064,Z2064⟩,⟨(R u107 Z3031 107),(R (R Z6534 u30 30) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z365,(R (R Z4376 u23 23) u87 87),(R (R Z7784 u30 30) u104 104),Z365⟩,⟨Z1351,(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),Z1351,Z1351⟩,⟨(R Z2294 u112 112),Z5619,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3351,(R Z6857 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z592,(R Z4674 u112 112),Z592,Z592⟩,⟨Z1578,(R (R Z5229 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u49 Z2524 49),(R Z5763 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3583,(R (R Z7178 u16 16) u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7440,(R u1 Z43 1)⟩,⟨(R Z984 u87 87),(R (R Z4910 u78 78) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1918 109),Z5379,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2812 u23 23) u56 56),Z6308,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4214,(R (R Z7644 u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1140,Z5012,Z1140,Z1140⟩,⟨Z2197,(R (R (R Z5536 u23 23) u87 87) u93 93),Z2197,Z2197⟩,⟨(R Z3099 u128 128),(R Z6664 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z406,(R (R Z4420 u23 23) u87 87),Z406,Z406⟩,⟨Z1375,(R (R Z5138 u78 78) u93 93),Z1375,Z1375⟩,⟨(R u109 Z2323 109),(R Z5654 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R Z6936 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4757 u78 78) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,(R Z5260 u93 93),Z1625,Z1625⟩,⟨(R u113 Z2556 113),(R Z5808 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3652,(R Z7239 u30 30),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4062,Z7481,(R u1 Z100 1)⟩,⟨Z1001,Z4939,Z1001,Z1001⟩,⟨Z1979,(R (R Z5418 u23 23) u87 87),Z1979,Z1979⟩,⟨(R u113 Z2924 113),Z6372,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z285,Z4262,(R (R Z7688 u30 30) u92 92),Z285⟩,⟨Z1254,(R Z5048 u112 112),Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R (R Z5559 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,(R (R Z6769 u16 16) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z489,Z4486,Z489,Z489⟩,⟨Z1419,(R Z5164 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2360 109),Z5692,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,(R Z6993 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z4794 u112 112),Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5302,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z5960,Z2628,Z2628⟩,⟨Z3719,(R Z7296 u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z162,(R Z4124 u78 78),(R Z7532 u30 30),Z162⟩,⟨(R Z1039 u92 92),(R Z4961 u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2021,(R Z5458 u93 93),Z2021,Z2021⟩,⟨Z2987,(R Z6452 u88 88),Z2987,Z2987⟩⟩,⟨⟨Z331,Z4318,(R (R Z7737 u30 30) u92 92),Z331⟩,⟨Z1316,(R Z5078 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2243 43),Z5590,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3274 64),(R (R Z6820 u30 30) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4550 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1437,Z5205,Z1437,Z1437⟩,⟨(R u49 Z2505 49),(R Z5731 u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R Z7064 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4825 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R (R Z5328 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u120 Z2671 120),Z6076,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3767,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R (R Z7365 u16 16) u30 30),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4839,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z5334 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,(R Z6108 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z167,(R Z4140 u78 78),(R Z7537 u30 30),Z167⟩,⟨(R Z1063 u23 23),(R (R (R Z4968 u23 23) u87 87) u93 93),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z2046 u104 104),Z5480,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2995 u126 126),(R Z6466 u88 88),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),Z4338,(R (R Z7754 u92 92) u104 104),(R Z349 u87 87)⟩,⟨Z1327,(R Z5089 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2248 43),(R Z5600 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3317,(R Z6833 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1491 u30 30),(R Z5211 u93 93),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2510 113),(R Z5740 u93 93),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3553,(R (R Z7109 u30 30) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7421,(R u65 Z31 65)⟩,⟨Z932,(R Z4878 u112 112),Z932,Z932⟩,⟨Z1879,Z5357,Z1879,Z1879⟩,⟨(R Z2757 u56 56),(R (R Z6248 u16 16) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z193,Z4190,(R (R Z7599 u30 30) u104 104),Z193⟩,⟨Z1108,Z4990,Z1108,Z1108⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5520 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),(R Z6572 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4386 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1356 u92 92),(R Z5118 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2310 45),Z5631,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3372,(R Z6872 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z613,(R Z4698 u112 112),Z613,Z613⟩,⟨Z1588,(R Z5236 u93 93),Z1588,Z1588⟩,⟨(R u49 Z2529 49),Z5773,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3595,(R Z7192 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R Z7448 u92 92),(R u65 Z64 65)⟩,⟨Z990,Z4922,Z990,Z990⟩,⟨Z1939,Z5387,Z1939,Z1939⟩,⟨(R u120 Z2821 120),(R Z6328 u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z247,Z4226,(R (R Z7652 u30 30) u88 88),Z247⟩,⟨(R Z1145 u88 88),Z5020,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2204,(R (R Z5543 u23 23) u87 87),Z2204,Z2204⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6722 u30 30),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z455,(R Z4450 u112 112),Z455,Z455⟩,⟨(R Z1407 u92 92),(R (R Z5145 u78 78) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2328 109),(R Z5662 u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z6950 u30 30),Z3452,Z3452⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4771,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5267 u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2588 49),(R Z5829 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,(R Z7258 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R Z7504 u88 88),(R u65 Z125 65)⟩,⟨Z1006,Z4946,Z1006,Z1006⟩,⟨(R Z1990 u104 104),(R (R (R Z5426 u23 23) u87 87) u112 112),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2946,(R Z6414 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z296,(R Z4270 u93 93),(R (R Z7699 u30 30) u104 104),Z296⟩,⟨Z1284,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1284,Z1284⟩,⟨(R u107 Z2232 107),(R (R Z5566 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3255,(R Z6783 u92 92),Z3255,Z3255⟩⟩,⟨⟨(R Z507 u78 78),Z4504,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1425,(R (R Z5184 u78 78) u112 112),Z1425,Z1425⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5701 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3496,(R (R Z7003 u30 30) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z775,(R Z4808 u112 112),Z775,Z775⟩,⟨Z1754,Z5315,Z1754,Z1754⟩,⟨(R Z2654 u56 56),(R Z5992 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3735,(R (R Z7310 u16 16) u92 92),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z7399 u88 88),(R u65 Z19 65)⟩,⟨Z905,(R Z4849 u93 93),Z905,Z905⟩,⟨Z1841,Z5340,Z1841,Z1841⟩,⟨(R u113 Z2708 113),(R Z6132 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z176,(R (R Z4148 u78 78) u93 93),(R (R Z7568 u88 88) u92 92),Z176⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z4972 u23 23) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2051,(R Z5494 u112 112),Z2051,Z2051⟩,⟨Z2999,(R Z6480 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z353,(R Z4352 u112 112),(R Z7774 u30 30),Z353⟩,⟨Z1338,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1338,Z1338⟩,⟨(R u43 Z2252 43),(R Z5607 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3321,(R Z6843 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z579,Z4580,Z579,Z579⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),Z5216,(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2515 113),(R Z5751 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,(R (R Z7128 u30 30) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7426 u88 88),(R u1 Z36 1)⟩,⟨Z956,(R Z4895 u112 112),Z956,Z956⟩,⟨(R Z1886 u104 104),(R Z5367 u93 93),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2772 120),(R Z6264 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4198 u23 23) u87 87),(R Z7603 u30 30),(R u1 Z201 1)⟩,⟨Z1127,Z5001,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5526 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z3063 64),(R Z6586 u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z390,(R (R Z4398 u23 23) u87 87),Z390,Z390⟩,⟨Z1361,(R Z5126 u78 78),Z1361,Z1361⟩,⟨(R u109 Z2315 109),(R Z5638 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,(R Z6917 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4737 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1608,Z5246,Z1608,Z1608⟩,⟨(R u113 Z2549 113),(R Z5782 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R Z7206 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R Z7454 u30 30),(R u65 Z68 65)⟩,⟨Z994,(R Z4926 u93 93),Z994,Z994⟩,⟨Z1953,Z5396,Z1953,Z1953⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6350,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z267,(R Z4236 u112 112),(R (R Z7656 u30 30) u88 88),Z267⟩,⟨Z1218,(R Z5031 u112 112),Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R (R Z5550 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),(R Z6742 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z471,Z4466,Z471,Z471⟩,⟨(R Z1411 u92 92),(R Z5151 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2333 45),(R Z5667 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,Z6963,Z3458,Z3458⟩⟩,⟨⟨Z724,Z4783,Z724,Z724⟩,⟨(R (R Z1674 u92 92) u128 128),Z5282,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2604 113),Z5851,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3690,(R Z7262 u30 30),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R Z7513 u30 30),(R u65 Z130 65)⟩,⟨Z1018,(R (R Z4952 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1994,Z5435,Z1994,Z1994⟩,⟨(R u62 Z2963 62),Z6424,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z300,Z4284,(R Z7706 u104 104),Z300⟩,⟨(R Z1305 u93 93),(R (R Z5068 u78 78) u112 112),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2236 107),(R (R (R Z5572 u23 23) u87 87) u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3262 u128 128),(R Z6796 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z512,(R Z4516 u93 93),Z512,Z512⟩,⟨Z1429,(R (R Z5194 u23 23) u87 87),Z1429,Z1429⟩,⟨(R Z2457 u16 16),(R (R Z5712 u93 93) u112 112),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3503,(R Z7007 u30 30),Z3503,Z3503⟩⟩,⟨⟨Z811,(R (R (R Z4815 u23 23) u87 87) u93 93),Z811,Z811⟩,⟨Z1771,Z5319,Z1771,Z1771⟩,⟨Z2662,Z6016,Z2662,Z2662⟩,⟨Z3758,(R Z7328 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7405 u104 104),(R u65 Z23 65)⟩,⟨Z920,Z4859,Z920,Z920⟩,⟨Z1856,Z5344,Z1856,Z1856⟩,⟨(R u113 Z2718 113),Z6182,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z185,(R Z4158 u78 78),(R Z7576 u88 88),Z185⟩,⟨Z1095,(R (R Z4978 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2058,(R (R Z5509 u23 23) u87 87),Z2058,Z2058⟩,⟨(R u43 Z3018 43),Z6501,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z359,(R (R Z4370 u23 23) u87 87),(R Z7779 u30 30),Z359⟩,⟨Z1342,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨(R u107 Z2276 107),(R Z5612 u112 112),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3326,(R Z6851 u30 30),Z3326,Z3326⟩⟩,⟨⟨Z589,Z4620,Z589,Z589⟩,⟨Z1573,(R (R Z5222 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R Z5756 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3574,(R (R Z7139 u30 30) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R Z7432 u88 88),(R u1 Z40 1)⟩,⟨Z960,(R (R (R Z4907 u23 23) u78 78) u87 87),Z960,Z960⟩,⟨Z1890,Z5374,Z1890,Z1890⟩,⟨Z2787,Z6298,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4208,(R (R Z7634 u30 30) u88 88),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5007 u93 93) u112 112),Z1131,Z1131⟩,⟨Z2177,(R (R (R Z5532 u23 23) u87 87) u93 93),Z2177,Z2177⟩,⟨Z3076,(R Z6632 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4410 u23 23) u87 87),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1367,(R (R Z5133 u78 78) u112 112),Z1367,Z1367⟩,⟨(R u109 Z2320 109),(R Z5646 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R (R Z6926 u16 16) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1621 u93 93),Z5255,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2553 113),Z5796,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3637,(R (R Z7229 u30 30) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z4038,(R Z7458 u30 30),Z88⟩,⟨Z998,Z4936,Z998,Z998⟩,⟨Z1962,(R Z5409 u112 112),Z1962,Z1962⟩,⟨Z2893,(R Z6366 u30 30),Z2893,Z2893⟩⟩,⟨⟨Z276,Z4254,(R (R Z7673 u88 88) u104 104),Z276⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5042 u112 112),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u43 Z2223 43),(R (R (R Z5554 u23 23) u87 87) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R u62 Z3160 62) 64),(R Z6758 u104 104),(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z483,Z4478,Z483,Z483⟩,⟨Z1416,(R Z5158 u78 78),Z1416,Z1416⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5684,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3464,(R Z6974 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z749 u16 16),Z4790,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1678,Z5295,Z1678,Z1678⟩,⟨(R u113 Z2616 113),(R Z5867 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3713,(R Z7293 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z159,Z4118,(R (R Z7525 u92 92) u104 104),Z159⟩,⟨(R (R Z1036 u88 88) u92 92),Z4957,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2017,(R Z5443 u93 93),Z2017,Z2017⟩,⟨Z2976,Z6438,Z2976,Z2976⟩⟩,⟨⟨(R Z323 u23 23),Z4312,(R (R Z7734 u30 30) u92 92),(R Z323 u23 23)⟩,⟨Z1310,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1310,Z1310⟩,⟨(R u107 Z2240 107),(R (R (R Z5580 u23 23) u87 87) u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6809 u30 30),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4532 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1433,Z5199,Z1433,Z1433⟩,⟨(R u49 Z2496 49),(R (R Z5720 u93 93) u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3519,(R (R Z7056 u16 16) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (R Z4820 u23 23) u87 87),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1779,Z5324,Z1779,Z1779⟩,⟨(R u120 Z2667 120),Z6050,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3763,(R (R Z7339 u16 16) u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R Z7413 u92 92),(R u65 Z27 65)⟩,⟨Z926,Z4868,Z926,Z926⟩,⟨Z1863,Z5349,Z1863,Z1863⟩,⟨(R u113 Z2726 113),(R Z6236 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z189,(R (R Z4172 u78 78) u112 112),(R Z7589 u92 92),Z189⟩,⟨Z1101,Z4982,Z1101,Z1101⟩,⟨Z2067,(R (R Z5514 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u107 Z3033 107),(R (R Z6536 u30 30) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z366,(R (R (R Z4378 u23 23) u87 87) u93 93),(R Z7788 u30 30),Z366⟩,⟨Z1352,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1352,Z1352⟩,⟨(R u45 Z2299 45),Z5622,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R Z6863 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z596,(R Z4676 u112 112),Z596,Z596⟩,⟨Z1579,(R (R (R Z5230 u23 23) u87 87) u112 112),Z1579,Z1579⟩,⟨(R u49 Z2525 49),Z5765,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3585,(R (R Z7179 u16 16) u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7442,(R u1 Z44 1)⟩,⟨(R Z985 u87 87),(R Z4911 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1924 109),Z5381,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2815 120),(R Z6312 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4216,(R (R (R Z7646 u88 88) u92 92) u104 104),(R u65 Z233 65)⟩,⟨Z1141,Z5013,Z1141,Z1141⟩,⟨Z2200,(R (R (R (R Z5537 u23 23) u87 87) u93 93) u112 112),Z2200,Z2200⟩,⟨(R (R Z3100 u92 92) u128 128),Z6676,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4430,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1383,(R (R Z5139 u78 78) u93 93),Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R Z5655 u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,(R Z6937 u30 30),Z3433,Z3433⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4763 u78 78) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,(R Z5261 u93 93),Z1630,Z1630⟩,⟨(R u113 Z2557 113),(R Z5810 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3653,Z7246,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,Z7484,(R u65 Z115 65)⟩,⟨Z1002,Z4940,Z1002,Z1002⟩,⟨Z1986,(R (R Z5419 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u113 Z2928 113),(R Z6402 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z286,Z4263,(R Z7689 u92 92),Z286⟩,⟨Z1255,(R Z5050 u112 112),Z1255,Z1255⟩,⟨(R u107 Z2227 107),(R (R Z5560 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3220 64),(R Z6771 u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z499,Z4490,Z499,Z499⟩,⟨Z1421,(R (R Z5167 u78 78) u112 112),Z1421,Z1421⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z5693 u112 112),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3489,(R Z6996 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z764,Z4796,Z764,Z764⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5304 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,(R Z5968 u16 16),Z2648,Z2648⟩,⟨Z3721,(R (R Z7297 u16 16) u92 92),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7533 u30 30) u104 104),Z163⟩,⟨(R (R Z1040 u88 88) u92 92),Z4963,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2038,(R (R Z5459 u93 93) u112 112),Z2038,Z2038⟩,⟨Z2988,(R (R Z6456 u88 88) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z333,Z4322,(R (R Z7738 u30 30) u92 92),Z333⟩,⟨Z1317,(R (R Z5083 u78 78) u112 112),Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R Z5593 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6821 u88 88),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4552 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1439,Z5207,Z1439,Z1439⟩,⟨(R u113 Z2506 113),(R Z5732 u93 93),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,(R Z7073 u30 30),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4827 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R (R (R Z5329 u23 23) u87 87) u93 93),Z1784,Z1784⟩,⟨(R u120 Z2672 120),(R Z6080 u104 104),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3793,(R (R (R Z7356 u16 16) u92 92) u104 104),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29425 ok29425)
