import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32003 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 7822284257551779889168) (lf 1368103) (lf 1368103)) (node (lf 99135754491495030974873608) (lf 1008922871206674472) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676933) (lf 9395699724) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432581) (lf 102259078152220) (lf 84122371432581) (lf 84122371432581)) (node (lf 1360121175145234446) (lf 7379517368183718068248) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 44535523139599) (lf 7822257256844736544822) (lf 44535523139599) (lf 44535523139599)) (node (lf 24696914000) (lf 6567779561946705330196) (lf 24696914000) (lf 24696914000))) (node (node (lf 9346855575561) (lf 878304193998700596) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418983) (lf 900818886352863260) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 1004392885984198664) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014909153342) (lf 15838576696) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 12282159239) (lf 954875284275494988) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 8264952079822667284510) (lf 516155) (lf 516155)) (node (lf 1728715) (lf 116012436815952) (lf 1728715) (lf 1728715)) (node (lf 3178809) (lf 1071954579257966634) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 774702701744455704) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 7084387488397454164012) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 747674507715854348) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 774708756708950046) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 8265006119719660945432) (lf 133602945179827) (lf 133602945179827)) (node (lf 1712209) (lf 1135020368009478198) (lf 1712209) (lf 1712209)) (node (lf 139104664576213) (lf 91270471270436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 792713258540826760) (lf 864791188510081078) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35737953443865) (lf 927843783054671900) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 950367282910494732) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 792724804888477732) (lf 3211529) (lf 3211529))) (node (node (lf 2080612379) (lf 711647907975233552) (lf 2080612379) (lf 2080612379)) (node (lf 4362592313) (lf 7527136360068471586846) (lf 4362592313) (lf 4362592313)) (node (lf 16980386013) (lf 950373883738456132) (lf 16980386013) (lf 16980386013)) (node (lf 3178821) (lf 130857454403688) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 107212584484888) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 7084261376612771282968) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 1135023665873322028) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 81373390077966) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 954870333990141982) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187621) (lf 837756396002066460) (lf 3557187621) (lf 3557187621)) (node (lf 6510223433) (lf 7822347331036307374138) (lf 6510223433) (lf 6510223433)) (node (lf 974903) (lf 127554489745446) (lf 974903) (lf 974903))) (node (node (lf 46731190542357) (lf 878307492936286266) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 954875276826345500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 1826992) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 1044925280483213348) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 1134993977179881488) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 864785690750451752) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 107761266884616) (lf 876645) (lf 876645)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577765) (lf 6715389545532692463640) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 7600923348458071916596) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 1071961174448783374) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5301739535) (lf 810742501865848876) (lf 5301739535) (lf 5301739535)) (node (lf 134152566751380) (lf 116553870016540) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008921229322158224) (lf 1135020368680566848) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980599027) (lf 13154779204) (lf 16980599027) (lf 16980599027))) (node (node (lf 954862087250813074) (lf 900825489529700416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1423169371576303644) (lf 954849988058611742) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1007709) (lf 122606552809508) (lf 1007709) (lf 1007709)) (node (lf 3326245) (lf 1044931881714122790) (lf 3326245) (lf 3326245))) (node (node (lf 1351843) (lf 7822230214356251344912) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 954863182198259752) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 96766150508552) (lf 1990851) (lf 1990851)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100066766635142) (lf 7600959357463881646096) (lf 100066766635142) (lf 100066766635142)) (node (lf 128106595147973) (lf 6862999537914772619308) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845))) (node (node (lf 684626317392527492) (lf 109962102112284) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879678096) (lf 8264961083723387158552) (lf 11879678096) (lf 11879678096)) (node (lf 1504246261309030414) (lf 7527136373262611120182) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 8255332403) (lf 9002749779680795328532) (lf 8255332403) (lf 8255332403))) (node (node (lf 1225023080250851336) (lf 927840490224205876) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107986125593821334) (lf 1008905279020367900) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406036) (lf 122604673761288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1843393) (lf 127556100358206) (lf 1843393) (lf 1843393))) (node (node (lf 10330428896601853558792) (lf 1008919579315667022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 7379517371482252951582) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 129757338796140) (lf 1663131) (lf 1663131)) (node (lf 3244349) (lf 936846590839750706) (lf 3244349) (lf 3244349)))) (node (node (node (lf 872488965) (lf 878285499884830736) (lf 872488965) (lf 872488965)) (node (lf 7181131819) (lf 864774695634042904) (lf 7181131819) (lf 7181131819)) (node (lf 8560262138234951729288) (lf 8264979109117012951084) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 8560054939110678544396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 819744752982736926) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 7822338305145354944536) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 7379562422871689527354) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549813) (lf 11006312484) (lf 16980549813) (lf 16980549813))) (node (node (lf 936845489248256136) (lf 927848737836482614) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1531963) (lf 900825483422728220) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 1098994316951322636) (lf 1728711) (lf 1728711)) (node (lf 3293453) (lf 792727003911766052) (lf 3293453) (lf 3293453))) (node (node (lf 3959676955) (lf 819734300642738192) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 1135012669817356318) (lf 565315) (lf 565315)) (node (lf 1135030266232471756) (lf 1062965524495695952) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293509) (lf 130853829541938) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 878296495538143256) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 1134993977716752408) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 7527091336166825705524) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 9529917454) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 138549068849182) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639461) (lf 927828389891653660) (lf 3825639461) (lf 3825639461)) (node (lf 114912858317001) (lf 1135030263882711098) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 97867943788586) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 954865381221548067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126002723126591642) (lf 1008919572671741980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973286937) (lf 14161526846) (lf 5973286937) (lf 5973286937)) (node (lf 3522845) (lf 8707800041680603316260) (lf 3522845) (lf 3522845))) (node (node (lf 1288063580368977934) (lf 900799095143464976) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111478853765) (lf 1008900880973791272) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 138551552573464) (lf 11208417415) (lf 11208417415)) (node (lf 1062946280693907620) (lf 7527046284777389129752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301325) (lf 1135017069340327988) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930401964) (lf 93468420816916) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87420906365067) (lf 878304193461829676) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638441930803) (lf 819749693805658140) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 7600977402648716738632) (lf 1745107) (lf 1745107)) (node (lf 16846250171) (lf 1949872) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579607) (lf 927847087293972544) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244511) (lf 6715389548831227346974) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 130856850325540) (lf 1007691) (lf 1007691)) (node (lf 3260715) (lf 855775192826708006) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 7527091316375616405520) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 900822184887795752) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 130853695979528) (lf 7315726437) (lf 7315726437)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 8265060158517142978576) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013061) (lf 7822230229749414133804) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 6125057699778824273932) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609030) (lf 113262784528412) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466419) (lf 7527109335172172431384) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 1135012671427969078) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 855765297222058004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 1008905279020490804) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772813353) (lf 900819985864507420) (lf 31339772813353) (lf 31339772813353)) (node (lf 974937) (lf 950340894631034892) (lf 974937) (lf 974937)) (node (lf 3252619) (lf 114362363281476) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028832560971784) (lf 138552693776468) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691372703) (lf 8264961087021922041886) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 1062965522482430002) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 114361021104184) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 878300893047848976) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498123) (lf 954846689523630104) (lf 129204227498123) (lf 129204227498123)) (node (lf 5302231115) (lf 7600923344060025405484) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1098975075497836556) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 878304192522305566) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929043885775664726162) (lf 1135020365996212248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412305) (lf 8265006138411358617658) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461525) (lf 129753378816036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 1008913531129298998) (lf 10403094675) (lf 10403094675)) (node (lf 3959775259) (lf 1008911876090232860) (lf 3959775259) (lf 3959775259)) (node (lf 2023647) (lf 116008409301012) (lf 2023647) (lf 2023647)) (node (lf 3440913) (lf 936845490522816548) (lf 3440913) (lf 3440913))) (node (node (lf 12550627475) (lf 918813493921284112) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1135019266887221278) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 8707493781512778776584) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 130855843004472) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1006706695) (lf 878301993096364056) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 837753097467265048) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 1135007173735530548) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 129751902421006) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401546) (lf 98966985670696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852171301) (lf 94560953106460) (lf 7852171301) (lf 7852171301)) (node (lf 114912858284177) (lf 8265042170506912530496) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007273) (lf 114360618450986) (lf 2007273) (lf 2007273))) (node (node (lf 117108257235091) (lf 1008908577555300387) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857197) (lf 138553498271772) (lf 3959857197) (lf 3959857197)) (node (lf 14564368537) (lf 14966980688) (lf 14564368537) (lf 14564368537)) (node (lf 3473695) (lf 792727004045983782) (lf 3473695) (lf 3473695))) (node (node (lf 999903581552459926) (lf 1008885487810969616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 864790088797028392) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 738665109437841416) (lf 1876131) (lf 1876131)) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 13086556188) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 6715425574329711493144) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960629901) (lf 7822347327737772490804) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877774) (lf 104463537258516) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113810124972175) (lf 138550009159724) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424767508519) (lf 918828887084204060) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1135030264822235208) (lf 1744981) (lf 1744981)) (node (lf 16980549869) (lf 114361155321906) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268893331) (lf 1008911880586788928) (lf 10268893331) (lf 10268893331)) (node (lf 4362592311) (lf 7822194193255813709854) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1062965521677123622) (lf 1827037) (lf 1827037)) (node (lf 3522863) (lf 8707800042780114944038) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 7084387473004291375120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 900825483422728232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 1071984263790657544) (lf 7315693605) (lf 7315693605)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 1135023663994273808) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 7084369473998944649260) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 7674584201973245181964) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 123158389325852) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 7379562404179991855128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 8265060179407863906358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675403389523623988) (lf 1098959680723943444) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 97316510998665) (lf 138551552802868) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772715033) (lf 138550679355420) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 116010289037324) (lf 581655) (lf 581655)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 118757524684948) (lf 684626310882066448) (lf 118757524684948) (lf 118757524684948)) (node (lf 105565935583390) (lf 7822257243650597011486) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241820701) (lf 129756532932664) (lf 6241820701) (lf 6241820701)) (node (lf 3473729) (lf 1062957276011003972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 6346391613663047041048) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772262603) (lf 1135017068803457068) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 8707800028486463782924) (lf 16846266603) (lf 16846266603))) (node (node (lf 80999653353768227677749252) (lf 878307491057238046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825639475) (lf 86864103194652) (lf 3825639475) (lf 3825639475)) (node (lf 44535388905489) (lf 1135017069742981178) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298262528114529304756) (lf 11812519974) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7748434236364146507923) (lf 138551552819254) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 954873077803057180) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 1098994317488193556) (lf 2023575) (lf 2023575)) (node (lf 3277077) (lf 1098975077108449316) (lf 3277077) (lf 3277077))) (node (node (lf 1946378253) (lf 138548129005584) (lf 1946378253) (lf 1946378253)) (node (lf 46734412128261) (lf 1135030262003662878) (lf 46734412128261) (lf 46734412128261)) (node (lf 193520556802128) (lf 93467615510536) (lf 193520556802128) (lf 193520556802128)) (node (lf 3391821) (lf 1071971073274806334) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764852231) (lf 878307490654584856) (lf 4764852231) (lf 4764852231)) (node (lf 95119232770189) (lf 954846689523728408) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 8264979113515059462196) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 855780695753605134) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973579) (lf 107215269134376) (lf 1140973579) (lf 1140973579)) (node (lf 134702322573461) (lf 105557411561500) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 8265060184905422045248) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056315) (lf 134151828045866) (lf 2056315) (lf 2056315))) (node (node (lf 117110136316053) (lf 138550947823651) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362510365) (lf 837756396002148382) (lf 4362510365) (lf 4362510365)) (node (lf 1777865) (lf 16376291444) (lf 1777865) (lf 1777865)) (node (lf 3195173) (lf 96768163774502) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 1135001673761390608) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 864791188308672552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 747672308692598792) (lf 1892515) (lf 1892515)) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 100066497314844) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228177935) (lf 8264952076524132401176) (lf 4228177935) (lf 4228177935)) (node (lf 8707854109071898132620) (lf 1135030263480057908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 15973122068) (lf 7315726417) (lf 7315726417))) (node (node (lf 7600770206283894702214) (lf 819754092724666420) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407757334) (lf 138550008184860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1135030265090670668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 25636585590) (lf 12751192120) (lf 25636585590) (lf 25636585590))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 4228341815) (lf 6862999530218191224862) (lf 4228341815) (lf 4228341815)) (node (lf 1810587) (lf 14966718520) (lf 1810587) (lf 1810587)) (node (lf 3359031) (lf 1044931881982558250) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682631049378) (lf 1135009370342899728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 138551350525992) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 90169349013516) (lf 16443580645) (lf 16443580645)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 3691323431) (lf 8265006115321614434320) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877768) (lf 138552692867112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 104463000387596) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499205) (lf 107214866432028) (lf 110510650499205) (lf 110510650499205)) (node (lf 106114751766673) (lf 7527091320773662916632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1504246261309063238) (lf 8264979114614571089974) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 1990771) (lf 738671706507608084) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898509) (lf 864790095440904244) (lf 44531361898509) (lf 44531361898509)) (node (lf 855784546461073558) (lf 918833285130780700) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704470204565) (lf 116010289004552) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072801) (lf 1949752) (lf 2072801) (lf 2072801))) (node (node (lf 6715326495144419672198) (lf 1008918479804039244) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228341791) (lf 1135006072747491358) (lf 4228341791) (lf 4228341791)) (node (lf 2056403) (lf 127557510234216) (lf 2056403) (lf 2056403)) (node (lf 3211577) (lf 1062942977796014122) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 810731499300290584) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 7379535393577343860780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 8560036924712169029644) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 878296495940796446) (lf 10403045515) (lf 10403045515)) (node (lf 102816485367955) (lf 1135012669414703128) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 8265096208204882935862) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 93469494558756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 936828446616682632) (lf 878307492667850806) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94298575369917379513745432) (lf 954865381221548060) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777863) (lf 1044951121422778380) (lf 1777863) (lf 1777863)) (node (lf 3326217) (lf 747687701855387684) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 79167521783824) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028280) (lf 7600923336363444011038) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 1062965523690389572) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 1099005864239333480) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 878288798956634136) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 7526983234382605828120) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634004080183119200394) (lf 1135030262943186988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 90169483231246) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 1008913529518686238) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187605) (lf 864777994168942620) (lf 3557187605) (lf 3557187605)) (node (lf 53331750363153) (lf 1135020368277913658) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023667) (lf 129753513033766) (lf 2023667) (lf 2023667))) (node (node (lf 46732801155093) (lf 900827140340645946) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078634) (lf 1008918473160097820) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385241) (lf 1728568) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 1062939679261130788) (lf 3391773) (lf 3391773))) (node (node (lf 1288046537603203086) (lf 810727101253877776) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 125907840344261) (lf 900814488306286632) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 114358336749576) (lf 942183) (lf 942183)) (lf 3539279))) (node (node (node (lf 10134610055) (lf 138548665933848) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 6862963498122637312024) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 7822284277342989189172) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1071971070053580814) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080497675) (lf 819749701120606252) (lf 2080497675) (lf 2080497675)) (node (lf 1098977826827436180) (lf 123151745089564) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229187940496) (lf 8265096213702441074752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980599019) (lf 13960085584) (lf 16980599019) (lf 16980599019))) (node (node (lf 954862087049461892) (lf 900827140743299136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1423172670111186972) (lf 1008893184392364062) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 761883) (lf 1004417077119418404) (lf 761883) (lf 761883)) (node (lf 3162407) (lf 130853696225318) (lf 3162407) (lf 3162407))) (node (node (lf 1368227) (lf 1135006071807967248) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 1008906378532012072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 855780695350951944) (lf 1990819) (lf 1990819)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3195253) (lf 1106053) (lf 1106053)) (node (lf 126456052375714) (lf 8265042144118633463824) (lf 126456052375714) (lf 126456052375714)) (node (lf 110514274869385) (lf 7084360466799689891884) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 129751768203276) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379382255801213173892) (lf 109964249595932) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105564995944592) (lf 1135007171856482328) (lf 105564995944592) (lf 105564995944592)) (node (lf 1504245711217672206) (lf 7600923349557583544374) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16846332147) (lf 792727002838024212) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023080250834952) (lf 927848737702264884) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107989974220062870) (lf 138550545121308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9002984002601856041108) (lf 1004417075240370184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16913268928) (lf 129755123646526) (lf 16913268928) (lf 16913268928))) (node (node (lf 10330573011789929414664) (lf 138552291123278) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516127) (lf 7527091324072197799966) (lf 516127) (lf 516127)) (node (lf 2056347) (lf 15973638320) (lf 2056347) (lf 2056347)) (node (lf 3277117) (lf 1044932981896839218) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 89619861569552) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 900803493189877784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 1135009372221947948) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 8707628891700623392780) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 878301993499017246) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 1135019266484568088) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465225) (lf 7527136375461634375738) (lf 5436465225) (lf 5436465225)) (node (lf 16443547861) (lf 104464611000356) (lf 16443547861) (lf 16443547861))) (node (node (lf 936845489248239752) (lf 954870335600754742) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228341811) (lf 918839882200645660) (lf 4228341811) (lf 4228341811)) (node (lf 2023635) (lf 116010289053710) (lf 2023635) (lf 2023635)) (node (lf 3326221) (lf 765702100364902436) (lf 3326221) (lf 3326221))) (node (node (lf 10671579283) (lf 837748699420655632) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 8265042151815214858270) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 1099008065611399276) (lf 1843423) (lf 1843423)) (node (lf 3342661) (lf 1071984266609229874) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 810731499300347928) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 774702701744554008) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 7600878312461798129716) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 104463134605326) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 138551552622622) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639445) (lf 954849988058529820) (lf 3825639445) (lf 3825639445)) (node (lf 123709085573325) (lf 7527172407557188288576) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 11408965674) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 954865386523361338) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362559541) (lf 138552290164764) (lf 4362559541) (lf 4362559541)) (node (lf 15101272277) (lf 14966833214) (lf 15101272277) (lf 15101272277)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007))) (node (node (lf 10551816850382935736334) (lf 918813493921382416) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125908377247941) (lf 138550008184872) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 6125057697579801018376) (lf 1925349) (lf 1925349)) (lf 3473749))) (node (node (node (lf 13356032135) (lf 89620801110044) (lf 13356032135) (lf 13356032135)) (node (lf 8707655931444491223180) (lf 7822194189957278826520) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 7822338320538517733428) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413527748780) (lf 11812372500) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113809185431691) (lf 864785697394393132) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339772796967) (lf 837764092583575580) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 1135045111048913082) (lf 16376004724) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 3691192343) (lf 927848738507571264) (lf 3691192343) (lf 3691192343)) (node (lf 4362592315) (lf 7084324430306089467934) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 116010289250342) (lf 614427) (lf 614427)) (node (lf 3309867) (lf 1062940778772758566) (lf 3309867) (lf 3309867))) (node (node (lf 88253503491431971867082756) (lf 7822239221555506102288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 954865381221548072) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1044909887320424456) (lf 7047258181) (lf 7047258181)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 1135019265947697168) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 8264952087519248678956) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 6272631652368769122316) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803498022609028) (lf 116559171977244) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 32439284441139) (lf 7822257240352062128152) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717199) (lf 8265042165009354391606) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 936830091722686484) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015049) (lf 1008913530995081268) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772813337) (lf 918834384642424860) (lf 31339772813337) (lf 31339772813337)) (node (lf 729111) (lf 14161117196) (lf 729111) (lf 729111)) (node (lf 3260675) (lf 127557308317776) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 138553498820704) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309471) (lf 1135007172259135518) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 116011630624824) (lf 6510321741) (lf 6510321741)) (node (lf 3375425) (lf 127555160834104) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 878301992559493136) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 1008889885857382424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7181295691) (lf 7822284272944942678060) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 1044912086343680012) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 864777994168983582) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061900174174208146) (lf 8265096191712208519192) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436465169) (lf 1135012671696404538) (lf 5436465169) (lf 5436465169)) (node (lf 139104664461493) (lf 15973253156) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 138550679355427) (lf 12013707411) (lf 12013707411)) (node (lf 8254873643) (lf 138551350525980) (lf 8254873643) (lf 8254873643)) (node (lf 1826967) (lf 950363984912433172) (lf 1826967) (lf 1826967)) (node (lf 3457297) (lf 1044931881579905060) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 927820693310242832) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1135020366398865438) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 7231790284410349322248) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424585) (lf 130857453813816) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 837753097467224088) (lf 4764803079) (lf 4764803079)) (node (lf 97318390292645) (lf 864774695634141208) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625468941) (lf 7084387492795500675124) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429720636300764741676) (lf 15973072910) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891447050372) (lf 102265520603176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852171285) (lf 98959536488476) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573265) (lf 1135017070145634368) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007257) (lf 127554758180906) (lf 2007257) (lf 2007257))) (node (node (lf 117110136283283) (lf 1008908582051905594) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857181) (lf 774706000279437342) (lf 3959857181) (lf 3959857181)) (node (lf 15101272265) (lf 15570985064) (lf 15101272265) (lf 15101272265)) (node (lf 3490079) (lf 765703199876530214) (lf 3490079) (lf 3490079))) (node (node (lf 999903581552459918) (lf 138548129103888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 1008905279020367912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351)) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 94568939094044) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228210727) (lf 6862999526919656341528) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898132676) (lf 1135020367875260468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935630) (lf 114359142055956) (lf 16040935630) (lf 16040935630))) (node (node (lf 113810124955787) (lf 138551552737324) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307680295) (lf 927836086473162780) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972254741) (lf 8265069198701746569292) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549853) (lf 129754318340146) (lf 16980549853) (lf 16980549853))) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 10671562903) (lf 10671562903)) (node (lf 4362592287) (lf 8264916051025648255006) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 122607359049770) (lf 1810643) (lf 1810643)) (node (lf 3162419) (lf 1071984265803923494) (lf 3162419) (lf 3162419))) (node (node (lf 99517413499013) (lf 7527109330774125920272) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 927847081589604392) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 9003056017858387312648) (lf 7852564549) (lf 7852564549)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 1135030261064138768) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 7822239236948668891180) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 16912769052) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 7527136356769936703512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 1135019268497834038) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549875) (lf 1071961174851436564) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697043081) (lf 878304194132918326) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953542185) (lf 864793387331960860) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 122607358803980) (lf 974871) (lf 974871)) (node (lf 3514795) (lf 15973810280) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 6862873421732043227152) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935550622) (lf 8264979101420431556638) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 134154579509304) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 1062963873080770640) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 1008913528579162128) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 6641539518842936737816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758980235) (lf 1135019267826745388) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1071971069919363084) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 900827138461597726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 774706000279355420) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 7822338323837052616762) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 11140530214) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 864793387331960867) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 1008916274136809500) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 14161313828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3375385) (lf 1071954578855313444) (lf 3375385) (lf 3375385))) (node (node (lf 1946329101) (lf 711647908646338576) (lf 1946329101) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 810742494416699432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 11812274184) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457357) (lf 1071984267414536254) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 1008889885857480728) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 1135009372758818868) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 130853696028686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140973575) (lf 123158389325864) (lf 1140973575) (lf 1140973575)) (node (lf 134702322458773) (lf 109955994943516) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085524113) (lf 1135019269168922688) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007731) (lf 11946819634) (lf 1007731) (lf 1007731))) (node (node (lf 117110136283269) (lf 138550948683834) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362444829) (lf 864777994169024542) (lf 4362444829) (lf 4362444829)) (node (lf 14564270233) (lf 116010289233956) (lf 14564270233) (lf 14564270233)) (node (lf 3227941) (lf 855780697364217894) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 6715425569931664982032) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 900819985864507432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 8707610875103090622472) (lf 1990891) (lf 1990891)) (lf 3375457))) (node (node (node (lf 84122371432583) (lf 107214597963804) (lf 84122371432583) (lf 84122371432583)) (node (lf 166030416887846) (lf 1135006072344838168) (lf 166030416887846) (lf 166030416887846)) (node (lf 8707854107422429315212) (lf 7084387493895012302902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317388120144) (lf 134150351650836) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 927820697673220230) (lf 837768490630152227) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104730988573316399126) (lf 819754091852234780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 1135030265224888398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 210014909153342) (lf 13153894456) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 12282159251) (lf 1008916274136809507) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148511) (lf 7084360459103108497438) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 116011228856382) (lf 1827019) (lf 1827019)) (node (lf 3424567) (lf 1062946280492073002) (lf 3424567) (lf 3424567))) (node (node (lf 1026915284114751620) (lf 7379562399781945344016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 138551887462440) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 91268860657676) (lf 15638241477) (lf 15638241477)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1135012668877832208) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 138553498271784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 107761535320076) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 105564055535644) (lf 110511187370117) (lf 110511187370117)) (node (lf 105564995944592) (lf 7600878297068635340824) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322785372643846045710) (lf 1135009372893036598) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8255348851) (lf 7674584206371291693076) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361882121) (lf 878307492533633076) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 927840484519739420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406084) (lf 122607358771208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072769) (lf 16375513144) (lf 2072769) (lf 2072769))) (node (node (lf 1253401) (lf 138552156905548) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 6863008537417445982238) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 127558315540584) (lf 1728667) (lf 1728667)) (node (lf 3277113) (lf 130853292671018) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 819738698689249304) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 7527109346167288709164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258185) (lf 792727002301153292) (lf 7047258185) (lf 7047258185))) (node (node (lf 11476787339) (lf 810734797835231262) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 8265042148516679974936) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465229) (lf 1135023666544410678) (lf 5436465229) (lf 5436465229)) (node (lf 16980549861) (lf 11812503588) (lf 16980549861) (lf 16980549861))) (node (node (lf 7674638247921714299016) (lf 900827140072210486) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11511056563710617616424) (lf 1008908577555300380) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2023641) (lf 1044957718492545036) (lf 2023641) (lf 2023641)) (node (lf 3178765) (lf 8707610890496253411364) (lf 3178765) (lf 3178765))) (node (node (lf 1946378251) (lf 774698303697944592) (lf 1946378251) (lf 1946378251)) (node (lf 12953575601) (lf 7822284265248361283614) (lf 12953575601) (lf 12953575601)) (node (lf 16980353237) (lf 130856850587716) (lf 16980353237) (lf 16980353237)) (node (lf 3227973) (lf 130857722839148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 89620398538776) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 7822131139562495524888) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 6863008549512073887796) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 93468018163726) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 138549068587038) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852171315) (lf 900806791724777500) (lf 7852171315) (lf 7852171315)) (node (lf 5436416017) (lf 8265096210403906191418) (lf 5436416017) (lf 5436416017)) (node (lf 2023655) (lf 15973269542) (lf 2023655) (lf 2023655))) (node (node (lf 46731190509573) (lf 918841538850160698) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004372998078618) (lf 138552155930652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288969) (lf 1826872) (lf 6510288969) (lf 6510288969)) (node (lf 3440925) (lf 130852890017828) (lf 3440925) (lf 3440925))) (node (node (lf 1288063580369010710) (lf 819734300642836496) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 112713432342661) (lf 918828887084204072) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 127552476479496) (lf 942187) (lf 942187)) (lf 3375445))) (node (node (node (lf 11208351879) (lf 138549405089816) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 8265006135112823734324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 90169885884436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080497671) (lf 878301994438541356) (lf 2080497671) (lf 2080497671)) (node (lf 134152566636692) (lf 16911761436) (lf 134152566636692) (lf 134152566636692)) (node (lf 1728595) (lf 1135023667215499328) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 15570698344) (lf 16980598971) (lf 16980598971))) (node (node (lf 954862087250813060) (lf 918839888039215168) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 138549068627998) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 1044957720103157796) (lf 1007699) (lf 1007699)) (node (lf 3162411) (lf 801731996895559718) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 6863008529720864587792) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 138550679355432) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 1044931879700856840) (lf 1597603) (lf 1597603)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 126455045701766) (lf 1135017066924408848) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035271) (lf 7379508371979579588652) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 15973056524) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 112161125400604) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12886352016) (lf 7084387477402337886232) (lf 12886352016) (lf 12886352016)) (node (lf 131405666967755) (lf 7822284278442500816950) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662515) (lf 130853696077844) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 1008905279020367907) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 837769590141796380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1044957718224109576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 15973466174) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988180) (lf 1008922877850550356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691405495) (lf 7600878300367170224158) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 134154580000884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309885) (lf 130853830524978) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2483101701) (lf 107212047613968) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 918817891967795224) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443753096) (lf 7379562415175108132908) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241481) (lf 882802293383659532) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 837756396002107422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 7822347312344609701912) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523123217) (lf 7600923351756606799930) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443547829) (lf 114360215797796) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 1008906378532012067) (lf 3422724115) (lf 3422724115)) (node (lf 4228341803) (lf 927847081589604380) (lf 4228341803) (lf 4228341803)) (node (lf 1728663) (lf 14161182740) (lf 1728663) (lf 1728663)) (node (lf 3375377) (lf 8707628904894762926116) (lf 3375377) (lf 3375377))) (node (node (lf 10671579275) (lf 864770297587531792) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 1135017067863932958) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 6051162634893771505672) (lf 1827023) (lf 1827023)) (node (lf 3162439) (lf 130854634897464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 810731500307120152) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 810731499300388888) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 7822239241346715402292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 114358739402766) (lf 7315742797) (lf 7315742797))) (node (node (lf 774698310208405636) (lf 94568939094056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852204085) (lf 1008893184392282140) (lf 7852204085) (lf 7852204085)) (node (lf 114912858316945) (lf 7600959383852160712768) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023669) (lf 104465013653546) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840616371656237060) (lf 954865381221621818) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362559533) (lf 1008922871206674460) (lf 4362559533) (lf 4362559533)) (node (lf 14564368585) (lf 14161576004) (lf 14564368585) (lf 14564368585)) (node (lf 3408159) (lf 1071984265669705764) (lf 3408159) (lf 3408159))) (node (node (lf 87421577519247) (lf 927820693310341136) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747289221) (lf 819754091852234792) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 6272631650169745866760) (lf 1990885) (lf 1990885)) (lf 3539285))) (node (node (node (lf 1122313) (lf 107212987154460) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 8264916047727113371672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306960629957) (lf 8265060178308352278580) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877774) (lf 97866467393556) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 87420906365063) (lf 878307491996762156) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508531) (lf 864785690750451740) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990867) (lf 1135019269705793608) (lf 1990867) (lf 1990867)) (node (lf 16980599029) (lf 11945836594) (lf 16980599029) (lf 16980599029))) (node (node (lf 2080563207) (lf 954868685058244672) (lf 2080563207) (lf 2080563207)) (node (lf 4362592311) (lf 7379472335485979164702) (lf 4362592311) (lf 4362592311)) (node (lf 1007643) (lf 122607359016998) (lf 1007643) (lf 1007643)) (node (lf 3359023) (lf 130853024235558) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044227608610) (lf 8264961079325340647440) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893165191) (lf 1008908577555300392) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 1062924286098341896) (lf 7852630117) (lf 7852630117)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 1135020365459341328) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1135006073687015468) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 792723703766220812) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 116561319460892) (lf 1006739467) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 8264979098121896673304) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532684431) (lf 1135017069474545718) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675403390463279156) (lf 1044916484390191124) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 114908697059465) (lf 138550545121315) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953558569) (lf 954863182198259740) (lf 35737953558569) (lf 35737953558569)) (node (lf 680007) (lf 14966423564) (lf 680007) (lf 680007)) (node (lf 3285391) (lf 129756331606096) (lf 3285391) (lf 3285391))) (node (node (lf 84122707067016) (lf 138553499082848) (lf 84122707067016) (lf 84122707067016)) (node (lf 864796144299327646) (lf 7084387480700872769566) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321693) (lf 122609505796152) (lf 6510321693) (lf 6510321693)) (node (lf 3408193) (lf 15973351480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 878304191582781456) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578930204834) (lf 138548665876504) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99740291179273090748661770) (lf 8265006130714777223212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 1062926485121597452) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 864780749256523806) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 1135023664531144728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 7822320309438543102010) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664330421) (lf 134151425392676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 138550680248374) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 918844280247222300) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023623) (lf 1062965520469164052) (lf 2023623) (lf 2023623)) (node (lf 3522833) (lf 1062946280089419812) (lf 3522833) (lf 3522833))) (node (node (lf 837756402512576650) (lf 954842291477118992) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 8265096195010743402526) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 7674512142180183867400) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490121) (lf 130857722282040) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1543626759) (lf 837753098071392280) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292621) (lf 900803493189976088) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 7527109350565335220276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 1071947980309053454) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891648401540) (lf 107214866432040) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 100059182333980) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 7600977398250670227520) (lf 123709085556937) (lf 123709085556937)) (node (lf 1908953) (lf 129753781469226) (lf 1908953) (lf 1908953))) (node (node (lf 99516071190661) (lf 1008908577555374138) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959791645) (lf 810734797835272222) (lf 3959791645) (lf 3959791645)) (node (lf 1843417) (lf 15839420524) (lf 1843417) (lf 1843417)) (node (lf 3522847) (lf 1071950180942954534) (lf 3522847) (lf 3522847))) (node (node (lf 999903581552427150) (lf 6715389541134645952528) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7822338331541218279556) (lf 138550545121320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1071946880394756104) (lf 1990887) (lf 1990887)) (lf 3440987))) (node (node (node (lf 40134926082057) (lf 107213926793244) (lf 40134926082057) (lf 40134926082057)) (node (lf 2886000655) (lf 7084360455804573614104) (lf 2886000655) (lf 2886000655)) (node (lf 8117504253868195217548) (lf 8265096207105371308084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040902862) (lf 127553281785876) (lf 16040902862) (lf 16040902862))) (node (node (lf 113810124955783) (lf 819754091852234787) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407855654) (lf 954857684640038940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51132995510293) (lf 8265096220299510841420) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980484317) (lf 15973367858) (lf 16980484317) (lf 16980484317))) (node (node (lf 10268893319) (lf 138551351337024) (lf 10268893319) (lf 10268893319)) (node (lf 532543) (lf 1135001674700914718) (lf 532543) (lf 532543)) (node (lf 1810635) (lf 116010423550002) (lf 1810635) (lf 1810635)) (node (lf 3227955) (lf 882802295396925482) (lf 3227955) (lf 3227955))) (node (node (lf 125906229502117) (lf 7822257235954015617040) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 954868679756480552) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 81373255860236) (lf 6778560549) (lf 6778560549)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 711652306021744664) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 8264961094718503436332) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 8707601870102859120652) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 16913031196) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 7600923333064909127704) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125265038) (lf 7822347328837284118582) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662549) (lf 1071971070456234004) (lf 16443662549) (lf 16443662549))) (node (node (lf 114910844559501) (lf 864791188308672547) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737953542169) (lf 900822184887795740) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104419557378146326) (lf 950357387305697292) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3547567) (lf 15973843052) (lf 3547567) (lf 3547567))) (node (node (lf 118757524684936) (lf 7084234350616960499728) (lf 118757524684936) (lf 118757524684936)) (node (lf 105015844192414) (lf 1135009371282423838) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305045) (lf 1004417078864248894) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 130855843790928) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 138549405024272) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 6715326495137909162008) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 1135020367338389548) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 8707908114877520871436) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136196747268) (lf 918841536971112478) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638579221) (lf 810734797835190300) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 8265060181606887161914) (lf 53331750395921) (lf 53331750395921)) (node (lf 974963) (lf 104464745218086) (lf 974963) (lf 974963))) (node (node (lf 46731190509587) (lf 864793393975787578) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816351084699) (lf 138551887462428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 14161362986) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 9002812838871671652388) (lf 3424537) (lf 3424537))) (node (node (lf 6241361933) (lf 7084261372214724771856) (lf 6241361933) (lf 6241361933)) (node (lf 97926681115941660810297348) (lf 819749693805658152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101305041) (lf 9127264264) (lf 15101305041) (lf 15101305041)) (node (lf 3359055) (lf 8707908152260916215888) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 927848735823216664) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 138548665974808) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 7379562419573154644020) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1071954577378918414) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080514063) (lf 16911761443) (lf 2080514063) (lf 2080514063)) (node (lf 99517749035156) (lf 112155286634524) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008921229322191048) (lf 7822347334334842257472) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007723) (lf 1441848) (lf 1007723) (lf 1007723))) (node (node (lf 810731505810817156) (lf 138550947897402) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557138461) (lf 900806791724859422) (lf 3557138461) (lf 3557138461)) (node (lf 1777817) (lf 122607359000612) (lf 1777817) (lf 1777817)) (node (lf 3260709) (lf 882802295128490022) (lf 3260709) (lf 3260709))) (node (node (lf 352291) (lf 6862999522521609830416) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 918834384642424872) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1071947979906400264) (lf 1925315) (lf 1925315)) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 102258473984028) (lf 110510650499207) (lf 110510650499207)) (node (lf 166030416887822) (lf 6863008534118911098904) (lf 166030416887822) (lf 166030416887822)) (node (lf 8707854109071898083468) (lf 7379535399074901999670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 24696946792) (lf 6272631656766815633428) (lf 24696946792) (lf 24696946792))) (node (node (lf 927828394254614662) (lf 837768497676632116) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841239) (lf 837768490630152220) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 1135030265627541588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 25636585534) (lf 13959299128) (lf 25636585534) (lf 25636585534))) (node (node (lf 10671546503) (lf 138551888470088) (lf 10671546503) (lf 10671546503)) (node (lf 4228341815) (lf 7527082316872943042590) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 116011631509572) (lf 2056415) (lf 2056415)) (node (lf 3506487) (lf 130853696258090) (lf 3506487) (lf 3506487))) (node (node (lf 1026919682161262724) (lf 7527136352371890192400) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485877828) (lf 1008918473160097832) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 93467883945996) (lf 15638241445) (lf 15638241445)) (lf 3375473))))) (node (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 127005875298439) (lf 7527172381168909221904) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 6715425585324827770924) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 114358605185036) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 107215269134364) (lf 110511187435657) (lf 110511187435657)) (node (lf 12886352044) (lf 7822239225953552613400) (lf 12886352044) (lf 12886352044)) (node (lf 1504246261309063182) (lf 7379562420672666271798) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 7852679219) (lf 8707601874500905631764) (lf 7852679219) (lf 7852679219))) (node (node (lf 1225023080250851340) (lf 900818892459933748) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220161174) (lf 954862082686615580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8117540287063797563540) (lf 950357387037261832) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980385985) (lf 114361960628286) (lf 16980385985) (lf 16980385985))) (node (node (lf 31337759285257) (lf 954876383787122766) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 7084369466302363254814) (lf 516151) (lf 516151)) (node (lf 2056395) (lf 129756533489772) (lf 2056395) (lf 2056395)) (node (lf 3178813) (lf 1071961176327831594) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 837753097467166744) (lf 3959791659) (lf 3959791659)) (node (lf 8560226109437932765320) (lf 7822257251347178405932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 765688906225369100) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 810734798842003486) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 1135017067461279768) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523155985) (lf 1135030263614275638) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980549845) (lf 97867541135396) (lf 16980549845) (lf 16980549845))) (node (node (lf 936845489248256140) (lf 918841538581725238) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11511056563710483300376) (lf 138550947823644) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777815) (lf 1062965519932293132) (lf 1777815) (lf 1777815)) (node (lf 3244301) (lf 1071947981785448484) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 810727101253779472) (lf 3959660571) (lf 3959660571)) (node (lf 12953567408) (lf 8265006123018195828766) (lf 12953567408) (lf 12953567408)) (node (lf 16980353229) (lf 1098994320709419076) (lf 16980353229) (lf 16980353229)) (node (lf 3260741) (lf 1044932977064607794) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 107212584583192) (lf 13221601413) (lf 13221601413)) (node (lf 7315234859) (lf 8264852997332330070040) (lf 7315234859) (lf 7315234859)) (node (lf 59928551710789) (lf 7084369478396991160372) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 11812323342) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 138549405138974) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 918821190502694940) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223377) (lf 1135023666812846138) (lf 6510223377) (lf 6510223377)) (node (lf 2023607) (lf 11812552746) (lf 2023607) (lf 2023607))) (node (node (lf 46732801187861) (lf 927848738104918074) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 954876376337989660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288921) (lf 12751364158) (lf 6510288921) (lf 6510288921)) (node (lf 3490077) (lf 1098968476816965668) (lf 3490077) (lf 3490077))) (node (node (lf 1288063580369010702) (lf 837748699420753936) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 125908377215173) (lf 954857684640038952) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829))) (node (node (node (lf 13355835527) (lf 138548666195992) (lf 13355835527) (lf 13355835527)) (node (lf 792728653582860428) (lf 7379472332187444281368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960662733) (lf 1135012671293751348) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 91269397528596) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5301854223) (lf 837764099630121004) (lf 5301854223) (lf 5301854223)) (node (lf 1499191) (lf 810742494416699420) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 1135030264285364288) (lf 696403) (lf 696403)) (node (lf 16846315707) (lf 15839133804) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 6641602572536254922782) (lf 4362592315) (lf 4362592315)) (node (lf 679963) (lf 1062972118612672548) (lf 679963) (lf 679963)) (node (lf 3244331) (lf 1071954578989531174) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 7084369458605781860368) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 864793387331960872) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 1062946278210371592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 7600977371862391160848) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 7527082324569524437036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 134149814779916) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 112163272884252) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105564995944592) (lf 7379535382582227583000) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967695) (lf 8265006136212335362102) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846315699) (lf 9002812830075578630164) (lf 16846315699) (lf 16846315699))) (node (node (lf 97316511015053) (lf 1008905283517022260) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737953558581) (lf 864791188308672540) (lf 35737953558581) (lf 35737953558581)) (node (lf 729159) (lf 1062965519663857672) (lf 729159) (lf 729159)) (node (lf 3227907) (lf 134153170223166) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028832560988168) (lf 138552693514324) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691405471) (lf 7822239229252087496734) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 950367285460631602) (lf 1810525) (lf 1810525)) (node (lf 3326269) (lf 104465416306744) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630585349) (lf 878288798419763216) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 927825091356753944) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 7527136367765052981292) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 1062946278478807052) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 837756396606275614) (lf 1155085) (lf 1155085)) (node (lf 8929061901273753084066) (lf 8265069170114444247064) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510223439) (lf 7822284280641524072506) (lf 6510223439) (lf 6510223439)) (node (lf 16443416757) (lf 127554355527716) (lf 16443416757) (lf 16443416757))) (node (node (lf 10134659219) (lf 1008906378532118582) (lf 10134659219) (lf 10134659219)) (node (lf 3959840811) (lf 954868679756480540) (lf 3959840811) (lf 3959840811)) (node (lf 1827015) (lf 116010289102868) (lf 1827015) (lf 1827015)) (node (lf 3408145) (lf 96768029556772) (lf 3408145) (lf 3408145))) (node (node (lf 12550660251) (lf 900799095143366672) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 7822338308443889827870) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 6272523563778688778248) (lf 1826975) (lf 1826975)) (node (lf 3375433) (lf 1062963868517138488) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7231862348606289805445) (lf 819744752580083736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 819738698689347608) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 8264961099116549947444) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 127552879132686) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 107213926793256) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557072917) (lf 138549068546076) (lf 3557072917) (lf 3557072917)) (node (lf 123709085573321) (lf 7822320312737077985344) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023657) (lf 107763548586026) (lf 2023657) (lf 2023657))) (node (node (lf 99516071190675) (lf 954870335869190202) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362559517) (lf 138552692867100) (lf 4362559517) (lf 4362559517)) (node (lf 1777877) (lf 14161674320) (lf 1777877) (lf 1777877)) (node (lf 3440927) (lf 1071986464692994084) (lf 3440927) (lf 3440927))) (node (node (lf 999886538786652302) (lf 954842291477217296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907840311429) (lf 837768490630152232) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 792723703497785352) (lf 1876163) (lf 1876163)) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 10939072540) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 1135001674298261528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1135019268363616308) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040935654) (lf 9932570644) (lf 16040935654) (lf 16040935654))) (node (node (lf 113809185431687) (lf 1008900885470511148) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638441930791) (lf 900814488306286620) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 8265069196502723313736) (lf 1728659) (lf 1728659)) (node (lf 16980599021) (lf 104465550524466) (lf 16980599021) (lf 16980599021))) (node (node (lf 3691241495) (lf 954870336271843392) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 7527046288075924013086) (lf 35738356211743) (lf 35738356211743)) (node (lf 12765696388744587329562) (lf 950367284655325222) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3457327) (lf 1071961176059396134) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 1135007171319611408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777927) (lf 138550947823656) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 130851010969608) (lf 7315693637) (lf 7315693637)) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 8265096187314162008080) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 6863008545114027376684) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 738667308461096972) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 123156241842204) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 1135009370879770648) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297862) (lf 7822338321638029361206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724904574675183108148) (lf 130851816275988) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114910844559503) (lf 138550545244212) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953558553) (lf 1008906378532012060) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 950350790235832332) (lf 974919) (lf 974919)) (node (lf 3293443) (lf 15973613648) (lf 3293443) (lf 3293443))) (node (node (lf 972861642219094152) (lf 684626310076760080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935583414) (lf 7379535385880762466334) (lf 105565935583414) (lf 105565935583414)) (node (lf 6241820749) (lf 127558314950712) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 130854635831358) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 711652306692849688) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893214411) (lf 1135012670756880428) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 1071961174314565644) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 864777994370547742) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1135030261601009688) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 8265042167208377647162) (lf 5436448841) (lf 5436448841)) (node (lf 134705544077493) (lf 93469628776486) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013756563) (lf 138550679461942) (lf 12013756563) (lf 12013756563)) (node (lf 138001528610995) (lf 927851479636181020) (lf 138001528610995) (lf 138001528610995)) (node (lf 1630359) (lf 130856044888084) (lf 1630359) (lf 1630359)) (node (lf 3178773) (lf 130853696208932) (lf 3178773) (lf 3178773))) (node (node (lf 1946378261) (lf 1008885487810871312) (lf 1946378261) (lf 1946378261)) (node (lf 46734412161093) (lf 1135023664933797918) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802136) (lf 8559955857719852957704) (lf 193520556802136) (lf 193520556802136)) (node (lf 3293515) (lf 7674728344649111994430) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617368583) (lf 878304192119652376) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 918817891967893528) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 7822257255745224917044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1071950179332341774) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 105564055535656) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 102258474024988) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 7822338327135587500096) (lf 114912724066449) (lf 114912724066449)) (node (lf 135256306680024) (lf 15973302314) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 117108257235077) (lf 1008913531397734458) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362510381) (lf 819741997224230942) (lf 4362510381) (lf 4362510381)) (node (lf 15101272217) (lf 1949919) (lf 15101272217) (lf 15101272217)) (node (lf 3178789) (lf 801737501835673638) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140077751713934) (lf 7084324422609508073488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 837769590141796392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 792724803009429512) (lf 1892547) (lf 1892547)) (lf 3490139))) (node (node (node (lf 79791760605864921497911300) (lf 98966985670684) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228210703) (lf 7822230218754297856024) (lf 4228210703) (lf 4228210703)) (node (lf 8707800064226900869260) (lf 1135023666410192948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877774) (lf 129752305074196) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 711647915559436422) (lf 819754099167117364) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 1008900880973791260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1135023668020805708) (lf 64327135043605) (lf 64327135043605)) (node (lf 1139548161054703836) (lf 134152364916786) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282175639) (lf 138551552901184) (lf 12282175639) (lf 12282175639)) (node (lf 4362592287) (lf 6715425577628246376478) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 14161412152) (lf 2056413) (lf 2056413)) (node (lf 3277107) (lf 936845490925469738) (lf 3277107) (lf 3277107))) (node (node (lf 810742502000967812) (lf 8264979093723850162192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 1008911876090232872) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 792714907673067532) (lf 15906709733) (lf 15906709733)) (lf 3309933)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 83565568294936) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 1135007173198659628) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 792724803277864972) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 107212987236382) (lf 11476770955) (lf 11476770955)) (node (lf 100617462112403) (lf 7822284261949826400280) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092016033906830) (lf 8265069186607118663734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662517) (lf 1071984264595963924) (lf 16443662517) (lf 16443662517))) (node (node (lf 114910844559497) (lf 864791194952532022) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339638497305) (lf 918836583665713180) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777875) (lf 116007872430092) (lf 1777875) (lf 1777875)) (node (lf 3178761) (lf 6272640672762163413028) (lf 3178761) (lf 3178761))) (node (node (lf 118757524668552) (lf 1134990678644949008) (lf 118757524668552) (lf 118757524668552)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 130856850538558) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1062977067220303976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 138551552507920) (lf 11074084997) (lf 11074084997)) (node (lf 3020251173) (lf 6862900447727854010392) (lf 3020251173) (lf 3020251173)) (node (lf 13893197963) (lf 8265096202707324796972) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 1071986463082381324) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743115) (lf 927848736225869854) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864371) (lf 819741997224149020) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448785) (lf 1135019268766269498) (lf 5436448785) (lf 5436448785)) (node (lf 974951) (lf 114360350015526) (lf 974951) (lf 974951))) (node (node (lf 29139004497941) (lf 864793387533336634) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109995) (lf 927853678659469340) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 1728688) (lf 6510288981) (lf 6510288981)) (node (lf 3522841) (lf 936838887815708708) (lf 3522841) (lf 3522841))) (node (node (lf 10478164980977407000588) (lf 7822131135164449013776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 837764092583575592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 104462731952136) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457359) (lf 1099009166532313192) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 954870333587488792) (lf 11208302727) (lf 11208302727)) (node (lf 97318390243469) (lf 6641602569237720039448) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 7527136372163099492404) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 130851413622798) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43432789811215) (lf 16911982632) (lf 43432789811215) (lf 43432789811215)) (node (lf 134152566751396) (lf 113254932480028) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008921229322190992) (lf 8265069192104676802624) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 12752126014) (lf 1007675) (lf 1007675))) (node (node (lf 954846693886673028) (lf 138551552852026) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423172670513905708) (lf 918821190502776862) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 761931) (lf 116009483042852) (lf 761931) (lf 761931)) (node (lf 3309861) (lf 936845490657034278) (lf 3309861) (lf 3309861))) (node (node (lf 417827) (lf 7084360451406527102992) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 927841584031383592) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 792727002032717832) (lf 1925283) (lf 1925283)) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 102265520603164) (lf 110511187370119) (lf 110511187370119)) (node (lf 166030416855054) (lf 7084369463003828371480) (lf 166030416855054) (lf 166030416855054)) (node (lf 1695823) (lf 7527109351664846848054) (lf 1695823) (lf 1695823)) (node (lf 24696946768) (lf 792723704303091732) (lf 24696946768) (lf 24696946768))) (node (node (lf 1187857) (lf 837768491234181172) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 864790088797028380) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 14161084424) (lf 119311307415701) (lf 119311307415701)) (node (lf 25636552766) (lf 15570108472) (lf 25636552766) (lf 25636552766))) (node (node (lf 12282224791) (lf 954875282128011340) (lf 12282224791) (lf 12282224791)) (node (lf 4228341791) (lf 7822230222052832739358) (lf 4228341791) (lf 4228341791)) (node (lf 1826971) (lf 122608701276228) (lf 1826971) (lf 1826971)) (node (lf 3522871) (lf 1098975077511102506) (lf 3522871) (lf 3522871))) (node (node (lf 8412526040113556504708) (lf 7600923328666862616592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 138552155930664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 11812306956) (lf 16443613413) (lf 16443613413)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p32003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4a5e1c4e920412f062d285088ea71d4c3f28bbf904a1bfa5dec4c70b722eee3ed8b53903a206c37f4ad18b2a2f12525c7930f3620743f2874b0fc643340e248cf8bfa05540fd48cd97822efc5de88cd14960c5c1438edc919b2efc5de8bc115a2426c2ae88cd16a63f5c3a58753103a1f943ed8825214615845e5870317923f3c2dc8bc7098212ec2748bc2919b2efc5de8bc115a242dc2ae81730332067401e85af1782233446781af039e0a1c02d8edd1dd20c3c3398bbb01e6053c0134bbf977e2f2a833c55509d2419a5dfcbc115a21c0c5e4859521ea2d4c1bb81a1177e292c873cbc502d242263f381c50eab1e7c3aa4bbf83422f041bb8595213623342ae81771fc606648738159178e14fc85d86df177e0a7484450f595a22f042d7817f21ea42da87bc59f09b216fa5e1c5a51786141287ac3931fa543ce409877aa1e316542a38bc5031a43be3ef90ed90261cf2875c6c50d86179a874c7930f3620743f2874b0fc607142b185b6a117422c40d50e786b22eea85fd0bf0e954396021815d21c7007406950e181e2126286fc4e90b46142286ec4e90a11436e1e08504a1b3133421b8474a1af17dc33250d589d21412869c7e50fc53f9609982ac81273f940c640918122002c04950d1862e0e8a867c0dd0391433628985b6a1971fc431450c98d3e1ab42f350c7853a0d02862c29d0689430e2ae8198a1830c4c17b50bf903a1f6a85ec5af072205fc0e850bb8b6e1f6c40e874b1036425a85cc55d212142de1a78bbea16b06b4859c0e9039d1dfe3cf877ea1631f8c3f2879aa14f164485350af8fb642b640e881aa1571b1c0bf90a9853a0c1a84fc6c106e21bea84dd09f178e1a4c84d8bcb0d521c0c5dd8bc92132051c56850a782864262852c7db1f9d428e36083890df542863158620a13f1a9c5e5509d872605fc7e94bc58a8e16da5e1cbc307822f1284dc59117961c0c5e447c787ca10aa3d8c4050f8e20643d850938aba424a84cc4e70a7e13f47fc8fcea12f3fc40e250958f8e20643a6509382e60662848c17703311a9634d86a50bcd423e3f287528e8720643a1508d8e96422e40e8792a1131b1c18486d700be185c106508782e63f4a220c4410b1919ae2d5866aa04316948105085835a07420f7c03903dd420e2d183c10a0d420621f8feaa0ff190c337507d8416413e362904ea0f7177c2e9805f041941e602180d2a0ef027c06650758c7a027c12e82388eb71d6c408878906bd0356222865281a3034400680d4a0e7156429d50719816301c18a8bbaa0df18f411a506983ce41a2836c63704dd41ae30b87ec8f171fec3c5506982660b6480d50678b3a1422832c0a5046d1ea63ec87a8a0c7034c830c45f08e2163282fc3e7085541765e88bcf069e2b4a82dc1330086057282cc6330ca5415e1f48026a0ab0ea427b83bca0a7153429d50518096140c0b1504f8c3e14ea7ffc04b1ffd413631b8664a09706cc0d88026a09304cc0ae50478bb619ba386c70d001141160ed82eb052d410e3018664a08319142c643db875e11bc1ed503f875217cc27b83be8ee71534284446d88da11742c6473f902a1dca38ec71d0e7d40f62c38478a077171c3f988150fd140e61d783daa06f01ac29d480d8c2218ba38ac7a70ff6203234bc7a70e2a203434b47f98412082c00a85d304751c6638c87f88ec720543b1503583c2013430481fc8fdf171c38c87eea067198c31dc6390c761632103c5e7004e081c2f380270d9606041855031803a08b4159502f83c2181c34681ff001e0ac223ec1e1205a07ec2e485cb08f940b6005800d041a174c11b502b8c7a08da814c12d05291dde38a8776a04f1d943c35025875e013430483d6a0470ebc026860907b140862a785088ecb20543b2400583be08641758004885b07840fb4005885a001414c447d841a005411b447788fa15d423b501f8fee1ca63ec8728a03b1c9c3d2c8110f49406e34682b2a0330784026860903f5405e408875a8fdb019410647118e221fb42e350158c8608da335c59d0a9616fa334c6690b9619aa809c72d1bc720743a54a0f8a3a1d3c40987d09413282426284b7141d28266f18a0f094a28226f1c4bf096633a2507ca0f0956281a6ebcddf1bae09cc6f1501181561632807c0a50c7a08ea806c5ab0aa6136c2df500b8b5613a42a5853a9fdb16b47f64417882e102429d50098c8619c26bfcd7f1afa14ea803c645046d401631f866ca0071ba437385e6a0033f840eb860f835a009a216c60f0409109e2168523084d3ffe1d785030c0a0f6a31fc6410c7e16327fec55b03353fee2ad819c9ff31f747fbc8190f8d1f260d680ac8e8b1f2440987449feb16540df85b50e8620643ee4ff3887e127a38dc71b0f813fc628d86fa9fdf16b41f28437099212627f6c3e509393fae1f285ab099e12627f4c6e50ded3f9e6eb8de10432379233ac643047519ce33a85d30ce53f963a5881d0e753f8e2ae819c86871bec0cfc7530fca20920cac19f0a4e06521a0c3430b160d027f0c1790356075a7efc6550cb6179a7eecfdd164a0d3457b4fdd869e0d6c6144fdb897e3f6605a81069faf06847e84fd58cae19742f34fd3835e07427e8c36f1f993f3e29f85910b6d3f360b781c49f97131c7e4c5470b753f1e2c984bd1f8b151c2d940a1813a02842c64fc382660ac27e0c1d903dd) (ReplayFast.packedGroup 6 0x30346168087033930662ca86df034e0e0c608d0bb181f144c2888342981b151426086270b661f6c3ef881d1026206c3d986fb0a2e100c0368fe294db02d47034a698b5e0f9426890e091d7154489f48cf818e009a27dc4e709f507de38181f68ef71d3c409877b22611cc63d988130e6120061ef84028edf20143b7827e8e971ef4396473d8b36447a142c813100107de14288cd0e7a07dc4678a6d064205a4475874b103a1e4c533c377074523ae0d083770389238609d87c18a9e1f02467c1f7050a1cf42ca835911d614f428985110a7e151c2a28c2f14d6299c2d28bc314d20ddc88d84bb103a14163ed85b883ef0a1439e81a1119a07dc47783591826233c60e831506df3f441b7908c83ef157439e88cd11d614fc2a28359185e41c460c86c702ee23846088c0d0dae13a42d287c11786055c2828c0f03ee104c20d84170976358c685821d1b2941c6475853f119a0a1439e8359185e16542ae81a106ee292c83890b31836450e18a83a2a0e341c41d14c2f8d521a9c60848eb850a23ac39e4c19853a233c605c1e105bd23b6378847691d716542db87db103a206c3a581a106ee450a3bcc3b707f91cf614281a1119a23b461a88eb0b2a30bc53281690a8e2f148a087db0fbe0d9440e88130e961cf47e6877918320c7c3638c0b0d5243f414e81b103660c1c16f82e1030244948a2c04902bd30be1428c350aba30bc40e874b10360e2c1428c338342450a617c5950fb616dc2dc8fcf0a8a30cc61686a70b4a2f0c25d8c2ea287071428d86fea2730b7c89c82e08e2f00243ec8716a28316540d090e6a27f1ad4859501583ca405289ec1690319142627485a50a1144ee273813b09f944e602481faa26f156c043812b0252026c06980470086109429b8196850b1c0c14247358f3e1cd289acdf11baa08546ee47bd903a1ef287ec6e5218940ae01d80cc8323079481541898322144c0c450db870e44c2841d1090f251e5e87687968f8313a43e042f98a26144417c4bc389d2436a5e0c0b5094e041a5b8c4e92105200e4028802947305ac87848a1878e14121e7c3cf009d1de60c6818f027604fc0a08075181630cc616877389d2169435a8772850b2334142877916e616544508a3906422f145b7c7e30fca1e6c5b6c375074522864668b7316de2da445088cf16ce0c6c1ba8b6c919f1574363829d0d520b8416f88cf0dad2dbe18a837116da28e40b590f106b204ec0a08b6717862dc25b6c5950aba0e8c3cd87e50fc616e47e785b309762dc45b68b6f09d21a9c2d290da8f831a9c5e047798f821de437281af068e0d140f39123054e43f40bf86c7061543f60528065205a1fb42eb80268ef31f043bc8c1d06e243f23bcc6e5035e0d1c11285af119a1de418a83210636298483881730aba1aa40eb90b301ae306c7e787db103a1db41ba827c8ef3233417a913506e21de289aca61177b0dd45de47c186ca0e4c3e090fca2671e4c1d150ff8a8643fa87ec8cd183a4336360831511cb0e8c471d08b0dfd1f061c98365035e23343e0831506420c6c47188e514c241c42ae86a920fa27548598c1b1f9e1f6c3f1881d0fca206c40386ff0d761b5c31184c70d0142ce27485a521f941f60b985af039e06740cc80e922652ef68838ad08ef316543bc47c18b2a0d941d187930f3620743f2881b0fc61bfc28885b68ef31b0410183a30f261e6c40e87e50ef21f8c86682f8850b1b944668c3516d616540d782850f820d1417a8a6506320c7c60c829d18151f060d788cd06ca0e4c60c83190d8229942ae87c1177a275a7f3c8251c3f434c2dc4c319ec2088c7f347c1863229940b985af216644d2142cc35035e1b9414283470f82448c052817f0d8e23ac11b85d30fda0c2a3e0c8cd186a306417a8a650d820e1c1018e1e85eb16bc8434285919a06bc2d786e506ca0e4c60c86c10406387c53287c10b4e41f44eb8285226e30c425880e105e944de21b8d770b1941f60b988cd1832080c2d788eb039e03c407682090ce63b1270fc16b0a8e0be43bc881d0e76063409d813f0282302c6198bc38d522f0a3e0cc2f119a0e4c60c820306ca16bc475855d02e61f044eb828501a202d470f8d1920f91f060b981af0b5e073c06b80f11862128c36082f58f820bd289ac8eb11da0c440ce8199181644ce0a7910c85eb0bd417c82910a320d2424482250f860a043b8c79f0ee11f063be877b0fca204c3e08821090e15a4380513184060be2897c823225b20143b7512b8b4e1bda894c4e921f9449e1c18342a24b056c0a98026a24716bc0bf81af03ad44862d286f6a23f02d40df511d886e163288dc74b10360714182c56d0df50c0e181853906090d0e1a181c4a23305dc88bc551033144562bb85790689444e21b84e2a13b16bc84e5111838a423684683a2a21f021c7fd510d810201ec013510b89ce0edc27c5109903a1de23e7c81d0f9e1472883d0b10745428e2b690a28a131544284510585823aa23cec79f0f39440e41187bf900a1efa880c071031d43fe0a0818c9f9b0e147e650fd82b2142287dc38b0df916ce2a284c10b6543e60788feea1eb13b42c650b78142009a24ac53b092a19ca5e5c5190315233646687051795426e2fe81f8978f16bc5e350858b5e0e44842805b03a942162d78391217a42140d58026a043151426185b4979314c429c8bc7871e)) (q (ReplayFast.packedGroup 6 0x47863618690a3bf011c1ea51dd8a7206628edc58908f1476606f81c6a3af0f7c8a451d58b2214fc25a83b722d9474e0778026a2e345c427e51d187b2180423c51cfa3561bda81dd03b0ca547361548690a397182481c51c99e263afc10a8eaca38f14e40ce51c58f7e1f828e1c1730339470628c8484a37f128c8a451bd8ad6070a8ddc3e509bd46e631b8666a36f1d0c0df51b5816a467a8d9c5870ded46c63df88230dfd1ec61db85970f6213ea8d7c68f1f8546468c88822a35b120c88186f89797101420184f7179500263c58008a357161c23d51638352458a8d4c01702b9469e3df8750a34b36542c6513b8d2644ea8d1c6d70c46100a8d0c041007611da8cfc59b0e861eac0df856b08ad467602180cca3371b241508690a33315a437c5197879210928cacde3215a428e8518fcca32706bc14e9123068a0d043749064a3231efc243518f867e16328c6c365231706bc0eb5189803a05721ffc54f0f821a9c09d90d503160ed428c83fea30f192c33f518587ca1262731c0e11cc5460e228867ea30310ec23a517f80820f528bec5ff0cc945ee21c858c900b060440248ed97860f044765179871645028bbc1690342070a7fccff909f145d685785b6a2e713ec8b8cff70fba16da8b7c48922061bf28b6c4fb1fee1f742da47ad8f5a209233dc4830cf61c6e38d8806a2d705e40135169839e06bc1cb5099a13210a28b3c6bb0c461b5a8b2c3df0911458e36f837b068545862da8ff909f9457e0bc8138a2bb4094172515b8ea6275a8acc5fb07ad455e04f80d2a2ab013430481fea2a71f6c2dd51498862120a870c5951f89436e14e8302a13314d436b5085a1aa43740ad83d6a0df012c1eb50318d4e1b5a816c437093140a635d86d6a0030e1c37f4c378d8e1b5a576c3e50845239e02d80610931207618c91489033023c01e80410a15205e01e80410a0d20560c0881380c214ea1e5c3cb21a9204661b8aec901704ec285480582f6009a3fdc6cf11cd1fe62a890e08fd705fc84247e98b5e40023f2c6c121b51f662c8909883df17d40f747d783ca1fe23eac1e520dd1f4e00f903083bf077c81447d183ca40b214cc1df05310a5e0ef82968537077c14d429583be0a52115c1dd04550eee1d483ba877b0ea41de43bf87520efa0f6c1d903d907c60ec81f089fb139c27e44f989ce13e20f5c1d903d51eb63f287ac8e8f1f943a347b58fca1ed2387c8110e1d1ede40b87b68f77205c40547a3902e1e8a3acc8170eb11ee640287ba8e672014399451d90261472389c8190e251eae40c87b88edb20743b647918f221eaa21ac7d908691e163fd87848e731fec39c45c7902a171a1f1c81507c51c3640a870c8b8f1fa42e347b78fd6171a2b7c7d50add1eb63eb856e8e271f4c2b7451d8fa2147221ac7b708690f8e3d683e280131c4c004470f8e1e0022893c6df0352449a102c1db04092f0e2a685a3178545460b981d09143169445050f78b5643da532c55b14c93f960f38fe4a07f00dc81f506583ca41923f6c1e30fd9403e0f2900ea037079c80d502f85ae40ba803c1e5200d3fce2d68ff28ceb079433a41ff83c207fa0fec1e103f90f4e1d783d287b30ebc1ec469189da1a4209cc4ef027107e60f081f883f707840fd420f83c6083a119c1e5046516fe2d585be841b078c106420b83c6082a104c1e304111436274850c8a0f13a4283450b89d2142a221c3b308850f561d783d487af0ebc1eb44998b5a12621f8c3b107e108ee0f2823a846b079411a423983ca08e211bc1e5046d126e2d6849a892f16b424b449d8b5a127224fc5ad093d0ace0f382b2856b079c15a42b183ce0ac2156c1e705590abe0f382ae9f87079c7e1514f82ee3f8a0eac5af03a9073e2d781ce9fa716bc7e941d18b5e07420e9c5af03a5421e2a99086a2470e4c891507583ca41d2835c1e320d511f6129847c9fc316bc7f0514d808202220ebc5af03ad452e1f3853aa29305ac2a3818f21de3f128a3c43708f144fe85a8026a23f00ec044511b89ae1092450c4e90d62228288cc5ad07ca14ea870c199033a054488650b58b5e42d285dc40f0a7542ce1c9817f060d426e21780af08f1239e2ac86d10836103c4738d7ea11b13dc6c64c3783ee30da843c5ab0b3e13542df47b3863228e2142c681050a1eca838c5fd0c5d3f460bb819a985303a40768026984b06847e64c178b56421a5b7c1592231275e0b481c48fc7078484d41f793ae1f8c46681f7069e305c5b74c23a1160e8a60bc34f14c60c845de47e393ae1f8c0fb834f16df1c0c61448e98b4240323f1c55d13ae07dc4668b6f062a0c6c1a787e291cf13dc6c6853a8fc7239c4748c1718121b1c354913f0dae309c3118fcf0fc61f944038c230c5a18ac6128d958dc61b842f34c258d0219f425d864b22563092611d13f184e3f3c3f187e5100e1aa436386d70c46308c260868096df275c0fb834f16de0d646044b6fa27e309c5b78fce9ac715e42c586f69843204c3d94b6ba1de06223cfc549031d1d263cf874894cb05cc04381969037207440d86fa8eeb20443ba49d796d607dc61089d714ca342e5688c358fb630be40e881b185b1b7c61649d793ae2dae3818c3493af07dc61086df119a16545b589d7098e16e43ed881d103630b61c086fc981b1b7c1be86c10df52dae60c8b6b02e6165436f855d0702) (ReplayFast.packedGroup 6 0x1b4085534f8016003407e533fa67e08da9a6c2d506894d2e1198235001a4cfa9a4c1e703ca0d2291bc09f246d4d1e32485e6a23f046488f534580be02229a1c5d3046d4d0687483a2a57b011495e533f8b9607ea99ec53f25294cee04f8232a673432436b53378bfa4cd602281faa643107c04753198c2e082a980c6870535346e68d824b1ab94bfe00a82369b2f17f46b3c03f03f535861258d669a130a741cd4d019a02358468482211b2d359e1288d669a9735041cf85af1a8a4ccc1d08d4b26024c841cc931908fa0b7c37892fea66716ac3854d79883e02326b6cd791ada08646c25017a02e07c2998cba5076e2e7a997c05f041d431630d820a9acb01941044d0d8afe15f48624d019a02088c10e8d649a03343410f8d00a5f300f40464d059aba35e4108821d25f235b49948d04a65b017c106532b80be0822994c05f264f185c106532587160e1c5ab51638d82458a991c3f309b94c862d7833507314c7e96b86fc9aaf16b43398d56a63b1514667531b86ee0dc41b58b84a02f405c05c53198afe15f429885330b5e0d14184839aa62f16448fd53158b9608ea989c05f2623186c10652ff8afa16ac2b892ff0e154c3e2d685af261b016c07e53018b5e0e6c9808398a61719642f35309814a19d2983c1a10b2a06fa193c785064d4c163ed9208a60315fc2be9300a607131c2dd52098a7e4822980c29d06914bfe35486f6a5fb16b433952fb8c361fb20f5c03303d54be66bc8d85043e357297bc2211bc13f0616f850305b900b60168fc0a5eb18f412b9064a5e700cc7e0472380ee1e4439152f1827e0c7c87852ef8aae43da976c68d05614a7601d810d253933a625d8ce8a5d712942558cea99d312bc2608ce8a5d318dc3314f2d80ba064c79652e78a9e169435390d48f9303cc3e451a58b4e4692972c41b0bf601041ec50998ab24262971c545095216d2970c1310146009a96fc5450b754b7654c8bc3153542262878519211216d296dc17f0722075296cc4af25ae1be428885170b6a471424152d7904620943df90d30906143c2da52d5a3ae1b048d852d38aa202040ab8196a5a31514260881aa59f08d411d809f04e141163439044a59b01042fd841b07ad4b2e31e860304b6199a964c259008a034a7b4c203070e3da2963c8030fc14b162d285a7207137166e28ec104263aba796c03d011d38ae17281330569387670e824504963cb270ece2b047e3872961c10f023a1262960c00d003a057a95fc00b002e057a95ec60303f5458629f9160a5771cd43f352b9816a042a95bc60703f14ad66fe823f1bf14ace050919ca563080c75d52af803a058a956d0d502c54aae0218162a553012c01352a7890e4a962af85b4a547164c2da52a18b2612ec2da529f81ea03cc013529d8136033a94dc09f019d4a66024850ca52f012402685068ce3175c2ee8670a52b48642db529398de194460a51b7a36e1d32948c74d016a166c8db528f8ad2120a946c8230f7e475a944d0d525124372945d0dd21aa04cc944c04b02b94a1e2bb8579068d4a161c4875318494a0e827820ea50314dc0be849924ff10fc0134b718a9a2dc293ec043008e141a614d26d185146be1a391af068130a6614860fa4da07540e9817d0c1d490e0229242a4f7026c07d5279895e206a93bc6df103549d676d832f1d8d49ce2c38472a4e306bc0e9526f87da03bc24c5255a4de0b0c92a526f9cda0b3c753526d835605e40e851718b2245c28afc1ab22bd49ae0bc8bc6a4d306ac2c65267891e137a932c03b019d498e25192618862121a92fc68f056145ae0be916aa3af12dc8eb525d87be120a92dc4b7229149660d089d6a4af110c2c65221a442072a92ac2c11cc9405e80b8726a4a7099c8078270a4a3494411f824b1c49494670a82451e513dfe71882451efd493e024924d8c0e07fa049c1690126275a925c04b207149262b085b6a48f1bfc85785b4883b1074206853a8c2b1854309853aa477164427e47b1896e1ec2552c53f0a8615045525239a47248ea922c6c11037206c2da5239858a48e2921c60304ca07fa920c0f1039d06360b5818ca47748ec77b523f876e13ea803c345200e0d0291ec00d046d48ee1608eb4a4730b44753523784ba06423bfc77f104d48d626385b8a42b48542115233827e43c290fc13f243d47fe0b791fe9037206c3ed416580de06220b0c165001e0582918c14121e148be8e28488a2b70e2c8ad522d8e122042915cc25211e20941c486c10dfd42560e2909509f948a602280cca44f01bc0845225814a009a8c9c3912325410e31e9042a4471ecc4665221a34e122290fc3130319487604f8236a4373f3c90cd1950fb5485e884873aa23f017c88f5215808240e2909c3b30b1948468698fcea41f0ed423a520d8fce482e39a8108a19f0e2c86752098b2216d2903c70515f1481606e8108a407188c3405201886e11ea8ffc385219d47f632380ab046d428e2938525071a42a23bec77d21e6423c41090a2a1fb06bc87e5145853a43f417082df026245128fdc1a907061b7c60851f9808a07fa8dec0df237a121a8fbcc0d15d52076037881ca3eb1e443b051f38c020f5a8f8c1ad01e6073a8f7c1a103890fc61f8853aa2c705bc8b151ed8d82147441051c1a382070a8f5c0dd038d47a686985b6a3cf05dc0ce51e587ca125a8f1d1b50fb9))) (q (q (ReplayFast.packedGroup 6 0x13449d2547f86e60722a3ec4af18e151ee21d80aca42713ac909547993f612c466654778982131c4fd547588f611dc21b84e0a8e7130c25489fea7230a9c9c85471940a23ac500546f886e126aa36c6610ded140e23b84790a0646caa35c59109f144762d6911c879b0f3428351bd81be46f28c3c4370992461c23c51bda37a1464244546981ba4de2a33c43709924792952c7511bc61efc3ed92a5090951960e3827d28c744b43a850f58bce400c87a54618ac616d28e0c43101be47027e2c1c3237a158c3de87db1f89517e3a88de30f7e1f6c953545d895e333285bc52d02ea42daa2dc3eb0a7546c68d89148a8b3400462353b3809610928e3c5932765149629291c6a8af0d544085455828213f2a29c37f18f55146008802302b9513e86e850d0a9a4092a26c4c10976332aa25c601207151260248162a88f128409354458c9644aa3e4c04b0f9151062609440a88713042dd54418fb64b7a9d0c093227a158c9d0543f87be4b7c3ed87bd237d47a68f4879aa87b169c0648661280d50ee8cd8fdf0ded4f6e9ed8a90a87303f433b80e71ca538c60a78e30a86f156c0ab804e861b079c0f1830ca58f4b1c3405435834204fc04946a18d424732a19c1f304cd2986512835b14c150c65e18a90a85f079c0f28340a80b135ca0251218d6a4482a16c143160150ae937904aa8530e2c0e3513182de0e148984fcd8c0217fc86a477b82de0e143bd8fcca84f12ac1ef80e70e355096021815ea8471f0c3aa81c2a843180433252b1a79e4ac2816c4cd2059507e2e98664a83b05bc0e5541b8bbe1992a0cd03508f5505e1e68474a82b016c013541382d205bc5455411969e2cf41db8b44a7d732e49f58cbe9c6306c471851d1a3a211d2a07c4d90cd5171e2e38808a67f011404f8259267d50362618108a027404c0e3540b80f6031409354098b9e009aa03c437099a11e293ec22d0691019603280f6809f0f2440b927d252e013aa02c0c90255500e26585bea803136c33553ff813604aa9fec359164d1c6e340871b09114fee1b981c6a7f31b2c8a5538d87ca13449c64779896e1de29f7d02527de0f5a9fbc64708854fd61da806d27e14fce28b9148a7e3154c1f284cf0849415e1d89056a7df180413453ed8e5a042290ac4cf07ca154c90a87c6a7a320149e89118a7d70edc66353b5a76a09c2809d013020d4fa6269926ea7cf0ed422a53e589a619aa684c3491a120d1a358c6b10cba1bda7f6c4d11fd9469e25280e70396469c93045158a2a45229f1c04527593d1e1678f46a77f17249df4f738bae0ec42ee83b31ee54f8604d93df80b603da9eec30b06061b2415951cb809a472a9edc3b7152515be28e856ea7b301240fe53d7809207fa715ce2b05bd4f562e585cd0dd54f4e09982b2a7a31b2c3648fd4a79f08241058069209d4f361068069060d4f2e8569000a79302ac11d53c787d2414a9e2c1e103ca099a103c1e7054e081a9e1c3a51df145662099158a783180c0fe53bf8ba6198a9dec05b01114ee69dc8f00a777181c12f9334a77339dc0c38dc6a76f098433445218a4216329dac5cd0bb6198a9d9c43109464b5c37f53b181c249820ffc60303fd474e07591d2a75f08b41a353ad8c0e07f29d5c3ed093d4ea62d683e520a54e9e63e807113c946ee21491bb084d4e961f2935c9ff312d41db8ff90b694e8e24d849f07ca138a9d0d0ef17894e7e2b681c68f8f154c26787c6a73b06a41b491108f6f1b2c1f5900a8c9b193c32687b6a7373be41968ecaa733027c01353979e6a08fc7bd5395876213ac29d53938ca219fa062c0bf018a009a718c2a3272137de71884f71bed4e460b88138a3bb14948ee538f83ce078c184538d885610942fd9038a717016c01d808ca713224c44a802690f321ec43c8026a70f498438d868091571bfc8819260915322a44558026a70b231c4658026a70713448c253578aa6133c2df52f789a616fc2918527093216240e7523f8b2e48fa975c5952529487e0b5921e8f6315043d84fa98c7a3ea28b0c4af25d5411610f92f6857f0afc82250018d82400221ac59122c10f8e0bc81ce875b0eb421a43ab87560f8a3e4c60526ad10fe21f87c8a593027c9645381807e10b287ec0a5046507be1c990fc83b307640f7516d8a7e16448b6537f82e62f1a9acc54b26b1493e16d924e91431534450528fa51e1bf293fc49d09360fb493f505389d2414a92ec4a924b94df60d785af0dca169c2c6537b835e073a9bcc07102114dde0b9819d216a443296cc6df25b14dd61b3837912454dce36092d0a6df152c2ce90d4a26b0ecc2ee83b10bae134c9b74f4d9e9a44d410d82211e4d48861c49220a6cb135c9b253718dbe257a9b7c66f092d3dce337849e9e9b37c47b982131e994db61c19096a6d7146c0e241e983d2093470e5369867216329b3d2cf04d142562cc9094a3b30e0c8ec47b98f721f829b2c3af0762021c2ad8424a6c7153c28353618aba13ac1d886c702ee14ea84ac147034242527d4c2570ccd3cee79d82b905823d1279dcf3b05923ea29afc967076e25ba9aec0eb087e126292dc3df0b3615241db814109f61f143de925aa6b73ccc1648f92a6b3167428353578a060f629aad0af18194d4e0d08c10a1cf16e485f81c69ae715842b690e69abb357411f8d729b1335741268d8887b7011c30083daa6a3) (ReplayFast.packedGroup 6 0x18bc3639072a12b150c0b481a1028e024c1669094aa5f03c496d43ad837e1cf405883acaa5306b40e74f47871e0e4415a4e839d060b4c7a34fc382663f0c1c682b2a75f01fc042802720964ebaa93c5a70cc23fa28f0c5e720061a7c15291e0a5e717c412792f2aa3b05cc9bd519181c2464437c548b8f7a42b48a485170df1500e3638306a63f05dc18351318b3e500a50cc4bb0b71285e85c914f007a058a500c5c90c2e1ae436b49f5862244c24f5d4e903a92786a458825185926d650c89b50e0a28024e7c431263d26d64da89eb06e21b049bc88270f3a450c4e749bfa7961f6a4dac375142e1f6c4da936b137d26d6a8e89f5136a28640f7835913c1547661a8a1786ea54a4a8e8a170b6e1444a93952d8eaa54ae4139378aa53547450b85951369549e50c951d142e16dc28989b5069e0d648f789f513c207bc4df55258a2e122aa91d36b0f2554868bd85e6aa3f155ca73d4e7298542a636390a8aa3b1c0c50c551b80d60832a73d4e703a13fc62578a4ba9b21f6a182c7931fe2292c856851106093fee0ba807f1ff5303e607936d0fb5546638b876aaa2b039c72d53c38186032c01352f59dba4bd4754824d047e092c7808ecb246e380297ad5191c0209141288ecb1e024bd472495152785546602281fb0b96180c780824704a23b2c90e8e00aa2f0d3ca2b551584ee09e4765847d1d754d1e27584ed0b02160c9a34e7baa2a39bc1668e7aaa2b0b2c1698f04aa2717cc34c55118bf60f621fcc44b07f20eea38ac41307a5199e11e86668d3313dc82a87150d311a5e27b869720a9543e08e80d086570cac1978ecc9e7b18cc115477b83421dea747c015001a0232740ce81059e0b441608e8e9d033a0416182d31e793a0674082c51d11040e0818dfeaa1b00540068088aa170d3c6154e1d9c3a09441238e1285331a1c14c418d862e0632880c549220154262ad9057004e01fc2125507809611d2a82c38925a9540e02d927aaa0304540d581cea3831ef46f181a1238115962698564a9ff05d407681cea9fb021c2ad85a307822dc426b9437084a054482b80c1230122ae25288aa829304b40a454f9a9f246ec27154fb87ce10a216cc2d91f8553e62ac855509c553de00b801d01f553c600694f0a36312948d854f5826206d2a79c5910b2616545a054f1814a526a983c595260e1d0c3ee85b8a1cf0684873546583420e2ca3254ef810e0652a76c74b29d74aec08354cba9963a92a74c55d29cf06740cc805b007a4b82a04c1e1281207f2a72c03f29c717f40fe54e189de13a40b1437b835205bc1bd81caa9bf0b6c9ec5253a4a601249e081fd04da172ca6ec0a50475533e00680faa99b533ca6654db8a26146420151298aa244a2027c54d009d052e0dd814a8473191411c54d98f7a42b42b354d7840609fa9f9d0ad0f7a4fcc37c54d58c7a18e41a354d3a6c61ae205cc031037602e2a68c0950175533e126824b1c5d533679a82511c29532e772821f1db9532682783f0a98f191411a518782e63fea576c4c915d92f067f780d7230d1d2e2c984bd0b71120e3fe88070f7a434c2dc85bb0abe143c24144a78862129c07084870e962f02a56c13102b94de61ba86fea2d305cc8b494c2a5ef13149bc4a0f89864de237dc36d0745159e24484870a2e46622b2c0f125ee15d42bc84990a6e073a28ec5650df62084412851d211e159c0e545658ada159450781caa8431bfc881848aa72312c4a1087db295a4e42a62c1c9038e146428d856b0ada122c8818700a98705cc0ea4f6f870e080c7b754c184b607faa5fcfe720013a6607f9477098a3342741ce9905a23a0aa5ec2871dcd41f683e81ab26ed419631e9064a9774cb40ce54b982ee3fec04287eaa8d716542db53cd8606175436493cca8c3247ca2fc1770d8e4e3a607c1a90dbe303c2dd54238392071c2899460a8431ef46f191bca7931d44a2f87bf0a1e12229c8c5b90b76157ca1143cb8d56153c1e55261894a498291dc53f24754e2e0d89390a54b14fca3551cd8d92473291fc541247d4a06086938a87c706ac1f146478c8e4f221ffc5a507fd2f2e2a48bcaa44305bc910417982f24a028ecd42108e942261c181a901be12c48ec90892549192621c8648a96f1a9c5e154b585ae1a3435c54b38fb6433e1c590cea6db06a48568de30dbe4db2a4fc38b293d52c61bb936aa30f041c0579186a95f0d1c18594878c3641fa9cfc16f290d433e6f1939f219d508e2899422a73f03749cf54ad8ac616e2a11c0df2846121aa55c37301ba09fa3b7c0dd04061dbc3a854a9a32a1412a53c4c325bd529631583e70845528e18e83131921528625785b8a93f1f6c9b5cde3215a1bf437f856d26d5527630386b89fe30ddc3c9879b21d242b486992491fe1526e13693c104cd433e8568de307163fc486750bfa3fe42fc2dc5499a1de062aa4bc5ff0d7152563728346840f0aa4103549389de13b415845c78b8e1a52a48c6ff0a2e4a3aa3fc0e728fd522639d90ed1bc61f7ca444485a38a12123f2c3190fc94eae21b93aaa91f3fbc630545d89825172a46c5590dad52060379480903b131c40e4d73871635cc37e88252917434c8479489978a158c4eb43438a8e05a41c486c1252a35cc2b18342a90f1b041a154858a9e437aa41c55907ca132421554818632063a9f9c4a327e54f9e32593e6a74b)) (q (ReplayFast.packedGroup 6 0x20449bf8c2b02e60e0436f8c3d0dfa209486992e3221e30e2a5ec35318294a663609562a14b52c48524e739ce62be2916c29d21b60c1c36594ba9ce739cc3e151df81a2310c4788fcf0b6e16e46208545187253f48ef4e7381a2310c57c85951ce61f6c7e785b70b7231042a2815918722dc48efc4bb187539ce47988f12ae22dd41b98af91bc642b48f7851b26f1071e57c89d91ce62dd406e81a106e6071c6f183590fb630547e7874b188230ec8d8c1592b0d438e36093789ce72be473989d902e6157447988f126f6035c8718e31218606740aa815900b631040138fcf01e61f6c61e84b129b1438e3e18af89ce723cc47895710f870d6460a42f782d6151c2dd87db0fbe442487682f7058606322b3d23315f1154e259856681a3154c4ec80d12459154e57c85530aaa43dc61d84b707e652f43e18c3d09a619ac62083b71e224a648ef8e730376381a3e1c3df23ae4b548d887c30f7e307c28d8755104647bc37e8b750dbe16f684e8c2a81a32be407f85550aa61314ae1839f01a2132c87140d193b230ec06885bcab8727642df859f18762be40688a6cab8342b43de84b3292152f63848375102144de06b91228aa71c24a5e8553226e1c0c57c5137a26e570426790e2ab83421c89b80d10aae16fc2d089d92b8230ea2b3c3770acd44de84384db050e44daadfc173072e07422b3c56701be53122a9c553297b1c0c61c45538e12154c53785a126ae4034871c67305163ba22a9d0870e12154c806870301a230ec57c89d90b7b02d41458dfe8aa71c2484385a12b7e16f4ae1859d1882050461d85750aa652f461e84a51ce6010c871815ea97b0f949ae92c301a6010c73545538b4256fc40890870b7a30ec334859d0b1e15cc2a995c7297a0a1c2278dfeab8f31040a08543187619a478a8e071ce61144acc8f110f9a492c025871d0b92172c0af818d1e2e04bc60f866d2b8b1b1c88c55c3987603444ec95c1897e29b2adfc5a115f144f618e81432279532694b924ca06f40dca6450138342037480955bd8b5e55ac934c4ef24d13e46363853a85b31a3416c4ec19d82087c7504f6584060c4479182c11ec93d7e7c88f3104223d7aa87c5ad0a751f960b587e4a20b441477654818baa1b2c1598306a553021c8878ffb032a05c49545013816a404a953c3191eb13d5e26b84788f3f01d43cf4f519ea20cbc7ab529980960f5282ac547243d3b4e2a38e4582d65202407c20b1aca08242eb800b0c1d202695b929908591a662a3806f09620384084872d0e661ef43f092a687f306840494299a1de0632028c16302ba00162a890d48007091c765864b1c8a3a8c02883f307f23b3c2f790551db208f4ad88045266e0b340fd842d1da63b1c2e486991cd20b5476486870d2a202440787630e7e1ea40028eb72a1e0eec001802f053236e4173932eaa1f192c1fc8ecf047a56c476384450896543c7684699806e1a6282ac23d0c0e07ec02295b097f700dc82a43f99c8a3a8c147c23d203101467228ea30c9608f40288ed3266e56c2028c3f91b723914751823d20323b3c01785ef1d8e192c1fd95b11d96088c0288bfb0e0a0a3a747c5a325311a6680c8ecf0bde01149dd842d1db20adc34c43f99d8e3914751823d007e192cad8811907f1391632595b88e47005406643f99d1e0332028c0ff021e04747228ed100a21c8c1fc5301825a4c02ad8d5b11bfa091c70555bb9d46091c75855b9849a08fc76a55b7808247caadac24504963a8aad9c23d0cd156c612882451da956be76382451bfd56b611e80d0ab57406428545678eaa209c3a887bf01be159a8fad56f033e43ea0ecd1f503b156a675c8ea5042636eaad3c3df22dd563eac7923ea533013494c55a5a2d614ea902d0cf0e5a4812256c3df095a1222ad1c6df0df9292e5259208aa4b15a4a9255a18d82566aacfc59118ed1dc63b887c29ad735dc6ba82eb1ad55676370919aab374b8c3ed87bd215a46668cc925cab33050427d559786ee4502acac3e509a2564e2ac8424ab232eec568558f8f8a1ef48eb558d85060e9a8c7c33d231d51562cc9454ab171e5c0c4404f82b6013aac4c54f21a9561e3579484ab0b005406755838b3205040df5581a24a4372abfc5a50b1955f61cf870aaaf71d2c25e91e2aaf304ecabbc55d033555d62d8870aa2271aa4a93449fa226127aab9c0e129b155c62ae907caadf0374a1451298d5e44a2ab6c38b23dd55ae2ae9376aad31854317550182e642d4a80910caacf53ac2dc55658166042a8f5c37323d5558e1ba91c6aac315542df555f8ab244624e7c5930946273aaaec5890af2135c1e280c708e9556e1c086df0e01473e2d38661239d55662478672aaaf0e041c58b58a9bf181ca6f8341250e0b5c346903529a5519606e9464aa3f05cca8f55558c0e537aaa9c53b081e0672aa8c1e703c60c0aa91cad707160e1c55c909d15a9299ea918a66aa9f168c1e08472aa9b0e2c87d819f23dd552e0b8814f21855526928826710212dae5b585b6aa8f0a741c690db06820b7caa2c47d074d550e0d0836eaa8313b4159553f82ee0c2c0ce819900be4be2a9ec173039d1c6e070871a814f029c07d553b9bfe04046dd501da03a02f2a9cc1751025405e12785f1202d54de1248f28a83f1724a0f50b782e242da855c393215554d63098615082e54ce2a783d8aa63) (q (ReplayFast.packedGroup 6 0xad44478e1d0b5e05cc9ca86bb1cba20ec41681a70dbe0df43808353103e20c4a8589b509ce14fc389820f01f619dc72a84811035397619480250bc230bc17382b50bca21742ee80210bae006c10780fb0cee038472ace5d1cbe0bac72a4e1da946223c61785e510ba38748b18c2e9c3b230c41784b11fcd07a60f48e1c9fcf3f9c6064c2f8bca21742ee80210bae006c4bc88330cda03ec0708e5292f3355c9b04925875e004c0128021003623049739384911f47b444c85991315179661787db294621744c393050aba533c2579209244616cc96c85e50862223c0bb9211221e22ec60c888a911f24949b289268bcb303425792090bca16cc96b843112f2225444794fd111525e660c8979010e4d948c38705176125e61d7897925ce25f2a67c70513294c161d7897312ee4b9c4b78591260a258c9b28967296b10c496c530592e60ebc4bb92e712de164498290ad296a47ec45c54b58aba48446068922a60b25cc254930512dd528e4c393598e121c0c4bb5291928e25ba919c36b2b45488e2ca8988a3db16542c88988931b05ac8f68c0c930f0d3c44e898906d6568c4128703130d262e1d7899525ce26324c4c3af00260094010801b27124b9c44e4987a1a60d3c7e7889892d72464a5192331329251e1d78013004a4d649b789298d5e057242ed50f10b9242e3639290917f1b94a5a485d90ba262a448c54f0d8e4e5242ed4cf10ba488c4b589890a8e224456895970fbe22fc87695b9128e1b94a5a85a5130e05040c6892903de242aadcd223069e25aa620c54f1881533ea6789892a1f1c0c4c554cfa99e24a4a8789872b3b26fc7e7550f875e4b9c4c5550b8d5e4c1aa67c891244625ac9b08d4b12170d6448554b58b5e06bc90953078aa2570a948c5ab0aaa4e52922d5b92b75488e382898aa4231b1c2d7817f2729477e0d0929123dd47062c1857d0a7546062b885730c29457606380830255283e95d8a0ea267169486a51178c0e52d2880c04903f5437e0b1800b299d43060ac9116a0270c4c09f8e6ea00f302c89c4e73a00e08dc2ed82b09887185436b4c3b8e0a034261cc5a7223930ae08b8f168527034414987051021122636f85930976151c40d429386ea159c0688af7052605fc84e8aeb185a20948698489144230ac1a58ae6985723ac57a910f0b2216cc57744898a8e4a847e7944315e22bd4a5b8aee85272ba42448aeb181a208441290ed21a630ac510854705263f3c0c6944315ce2bd409d877315dd30ae5748489073e05cc4398875072e075461480d701e24b4c5798c1515e912268008823104e1efc3ce8c1f1442547406b80f115e612bc24484870a1e15a42af9244983f0c5c37d4c15895e292a149c6c1052630325bac6c115f30e1c8e34a6fa42220924ecc1cf0b1229a2479c4bf20251e5e1d18797220123c61b895c122651a8e1088f928b7b1a8cace45678e060342201d4552b32071e2f985c681a330e40e38a6f01a22dd48bc8af881a3034460f85bd15f2071c6858a6e81a30344621840316ea071c1a18a6e880730e40e38a6f08063054189816b0acd0a4e3bf829288072be44ec81c714de23cc478840318520d940688c4315a21f6c3f390ad0f3a30ac86888109873034462144039876056c2018c390a9a0f24620c6af0a15100e1f9854f0d5e100a61dcaf9038e29bc620814101a2488c6214c2b91e623c4614838f2a1d27660e38a6f01a2310c4ec8af915a21f7c8768ed31199100e86f915d0a150a4e0b582932181071e61d8b75038e20449bf8c2b1ce6307c0688c4308064d547e74e739ce6071c4084e7398762dd40b988f311e20e444f590bc987b554c36b4c3b880603446218e7313b21f0ea598fce880739cc4ec80d118861f0c5ba9181187612f43a587db080630f48e08af8880703446218e7313b21f0c5ba918118761d2c3ed8c41080630e42a884e9232a307c0bb95c4a3031f0c5ba8c41080630e457c80d1188616545b8815102ae04ec2d183c11ce6276447988f123be16e498387db015e378c3de9181099246f461e51df9ce6276406884c718851f0e6208403187215440b98af90f864dfc615950b1876477c5b8550b834e03446218e7313b21d2c3ee87430e7a52f609d81988f8720446208af9297a1f0a8c0d1812a1152f60688c431ce6276457c8173080630e40ac8b711ffa30ec03684bd0e964aec95c44039ce627640688c43294e100c46651df82b252f20e3c0d1188639cc57c81c72a15100e8ef8b7502e603446218e7313b21f7c61084c30a8a154427480730c4e100cade86c7183d570e0ac850aab7b1f9c3ce87db215a4864408937f2a1f3034615521986e2450a201c40310020f74a878c3ca3bf39cca5989d89ce739cc40895bd16ea477c60f8177243231042a88b6f15f230541a98c2b0d8e0e3418594bb0c360e2c7865219a4321a4c8ef8c1f02ee034462195cb0fba3fdcae1923aab9703447e78c42ab8704ec8615219a43239cc40891df183e570caa395c9871a05dcae3ca17054e500a90cce731022477c60f95c32a8e30541c6817701a2310c90c8c390aa24b4c8f3842d074e047c2608efd05923ab2ae1cc2b01a2310cade8b7518322be290cc55b010e479c60f91df95f256f45ba80d11886165490c91deab7b05cc47988f12b8603c40e785790b12162cade55c381a2310c57c85951ce6) (ReplayFast.packedGroup 6 0x83c381822712be20d438185552422217442b893910d223c618b88f0906b1c0c41f4671841e19c438482271282215c42c883900260094010801b110e251c4b7815f028220d2338c4a912e612a41138957071e06bc1078021003603ec0e9420f8952089c2ee85d7003619c49ac895712e606bc1c790bd126219dc1078f6f11b519c6254822710ba17742eb89430ce219b42aa92110e0624e43818013004a25144a3815f10d222743818e79028226424a2c55524220dc4360839f22d2035c4554671844e12a42ee85d70036255c84e89310cee083c33888da8e7743fc5a9873a92870ecc275894312ae260c9be89949287155448dc70321ee261242fc55521ed19c618a82031ed912a642e84a90ce2217c11389451c3a128c2c9843125ae22f437f8371123648442ac943f1285387642e822709462504448870526e12516254867110be21742518593117a471c1b2927101ae1416a6c8504917b128c2c985110a2e16d48e2914890bf22f442f492781ae547245ec4af10b9217e113894510ba17742eb866d117a259c1ba885f297e16e449387db2246373e06b94d890bf16c42c78561117e217a45ec38f213a3c341c389268ce312a4338885d10c312bc417467190ba22f443088b9094619c44924c2f843e373a4e7d2df116352c43ed48918b2610c496b948b0df21f6c28885b490af05cc010801b10ad210e2ac8428905f039c1c593c9298919c690487db0f7a46fc28b95628953210c25483af107e4b9c4da8671105e21740738c148ce319c425483b309d64df441f48438b622174258888f108616e2441c6c12331215e07d937a908755cc3ed483581f621740708e408ce312a4113885d106a12c4338894310861f7c876888310ae273c44888b0939f1564908891b1da62352441c85d044e12a441a84b110861f6c3de8de3075e257c973894f237a570452588b106ca035ca614843875e48244a792e712bd19c62d8822710ba20d425883f309c2089c41a885d0042006c07d86711cc512a6113884309521c144af44a99086089c4e7885710ba250461788831252253c254923106422352254c88302d222c49088559128612a487087db215a1ef428d9198985f210c113891b1106210c11389cf10ae0c5c0b589292462253a4e7c9790b62089c421888f26ca246c42e82272b42250a460c36523dd22ee1b8928e9153039ca1448438b62210c447885d095e227ea4f85b890a30e2c9b548438b62214444788a910ba004c012886d113e210c49488c102be05042ee85d70cda39e244fd365229e22ec036889f0a8a12a497187df184220063138800925716c4447933d131122a6454885d0b62223c1d78c2f1272273c9738923214a24aa617d1950fb652824e7c705127122a6428885d00260094010801b1152273c43088b8939f16c44478371139e4d9445d83df09524b8c3ed87bd215a4a3a4e7c86d108624a40b5831724622302494c3af002600942a785a321aa24a44b5497d874248c24b5c5a326c5214642e85dd0bae19dc84e83b309d64df44b5889d12fa248c9bf838f10a249c456880d71fe1261e25794d892fb0ecc275937d12d625dc1c783871e1925ae84e83b309d64df42d8888f113a24e44b5886926ca56844be496b92720e7c2d8816b062e25ac87892310276561c4c8418d82820632451c3871cc122460b480df09624f247e244818b4a0ebc00980250902141a42fc995139e2612424c173221d120624090d48bcb12bca1f44818d6a0572140c0e10211089e1408481044e1c14434422790ba528c24082270bca12c42a385bb0fb642b4606936d0502218438280ff0026006c49c92110ab2022c424885e90c31c14465485f89c2370a140c98712ee1794240898710b2151c113885d09620ebc973896f0b22482484487db117242b46068923242215644b18281110d216e29f8ff8909321a4038897c8bcb261ca5185e4908f1abc5e1482986563bba2f2d4cf12e50a061d784a90bca4b9c4bb42278902528c4c3885d0dbe089c4b988590a8e0a0445c882912461b041be888f24f120a62d7897302fe4844448855912c612a444385e592de151c1d781a702823fd48b68435015e4d7c3498977239e545a140c481130e089c42c83830352275c3aa88272b45089e24094a310ba17742eb86770bca20a443088a30b5e089c06b828102fe4844448855910be216c2548a4a85030e0419485e1004a175c00d82b510a2083c360955b104644b41408847065e3d9a140c281108f080c42342278bba0ca4010823b0bc200942eb801b25b60ad4428820f1caa089c7c08f5505d63e12113c22704ea21241418f629147175c2ee86770652008411d848110ba006c42180fd01ce395c11388490506396a414c5d70bba19dc010885d2946006c41480fd114527861978f8c914720a42ee8329004208ec76b8e53044e039c451883385063ba2414c38110520e4478648298652178401285d700360ad410788291e063bd41758ec490530e0436f8013004a008400d89310dfa20948698ad110f1179641485e5105d20a6a51883b090220a4418c38113c1179624085d70bba19dc1c085e50b5e20a4009802502fe0e44448882d136a057c0a08e9a8bcb528c41d8481105220cc360955b104a434c416885d095e4382240d4a3065221741d785dd0bc2009401085d7003615742f28c2f05ce))))) (q (q (q (ReplayFast.packedGroup 6 0x392269dcd3b1d520b3c7374d3b85920b2c7324bcf80a2094c38294de80a339ec5e6813304a640d4024928700a11bce15686f3179a097c1308253206a282494391ab068d2f365e682d1059a3aa25e6cf0505923ad24e1c5a728d91bce379857905761a34382927913865122504c5890af2097ca0c46f3855a1bcc129949529bd1bce4e5944913861bcc50482c91a8644743398f02941334ec88e86731d65272ea2486ed13870e2c5b2437f87162d8a15dc2ad222a0d041bf825704a6095492a923905764c949e689c3068a161c376847b0c0a1f241e086b8938716240d8905108f50dee26384bb13950aee15682830682094c116837b068a162491c925506fe50bc992830300ca3c8415d48298c363a2215dc3031ffe0aea1bdd23924aa3ffc1bf942f0b0e4c9418180651e420aee38494030da21b4c0c08805041a00f430d94fb29f24e8c5048ead1dfa0aec77842ad85060deca2982ad1052234641d8e7b2036003ca1c483b80924f4c2e681fc9053555c1bfcef905723bba156c28306f6514c12981e124da232c40782ad06562f5ca21883a865720a4195832d1d910dee4e188d1179e0dfca408bcd06f62d54407883b9df24dc441d437b81ba0deca45c755104e4002a40cbcf11962d54a3fc1a928ab1b7c8fa437f979e0de41bf8bcd11962d52a29d4492aae232ca2154499df20b2475548cba4da05fc0ea88cb29021fb2a21c381070e2f5aa1fc387149d45be0408194a2a3168cac44f9389ae198423b4f339f26087479950df81c245ba4f5c17313d645427bdd4f721bd38be2c48579018e133407884750082048a120cf351ef609047175037a06e0c22a1dc1611c5a0b7a98dc23723fa08d40d9858c85e73a8475582f31d4d0e1698d943b06f20e145ca543ba8a62e1a892c65b08f52dc68928b708c7f14ac31f90eaa8730b5c9d654298bde00d41dd5415814a03ea9feca5b0e0629729fdc26120311a6e34d8690a7ef169c23c53e1821e49ea9d0c5a322394e1e2a7853a928b2514703538584d6471a9b8c2eb1d794da674193d32471152e2a59288a353002c8d45365819211e293cd55524f14d8e0a3813f153d46260069188a27f53fc89f535983c2182481193f90bcd4cf6a9a862ea643050c597530586a632ca980c5fb0bf2435296bc0c922f94af626389ee941f283c95e52d382ee443a95ec59520414a461a78c5a832f44340cb5279a06a181ca69522384ce494406851d9a3b219a28f6c34b27f941b627795409b530b3416587d89b4341b46d08da88e2b17ec38a4da3882a45fa69acd351b5613dc6d151cd8b0213a42b991cb2046104c23c51c78d4623328e2c6370bfe1bc4332506d889a41b28dfc52b0dad46f616b86d6a33306ec0c38a1ea32b13a42779448a30f181c36b51718082512a8aec3f3012144d62b9851f023e16fa885c52b0a3e1b5a881c267119943fe2c084e90ae647441ea47858f0a0c92275c03b09d613bc04d9414a1fb34bc0c38d028a43147c29050e7a1ce09441238e24a1cf38bc1228f7aa1c34094aaa90d49b4311446d050898b92172c337506d889e368a821c1f504dd03de00d802101ed405e2a0910a99d733ac25f84bb141533ae50384c719d512462d68529092216327fcc581092d3fd61d1908b0df93f1666983b719c93a26337907f20d93a0e74182cb05920b347444f8586764da27c0c70b0da21bda716c13302bd37de6fb8e2c9ee70ddc533430586ee0c127b3c0372a253d860199016829700c40a54c0f813653c21b4c369181d083e29f820e9eb3135c8ae485b8a8656622fac59310b500e62fa80389eab096c82142c7858e4c027a0c10d27c12fee2a194548dcf17cc5fd43bf8dce0efa790cf7301bd3bd689a80de9da7097c99b4e7984ca4af2731c0ab27ed0f2e2d183ca9cc3169ca1d43ff8a920ffa281c5a50a05397e25293869cbb151c9d046a18a8a510a1dfc6c90d4100e601c83be9cb71be488184ac9caf12f4a764e558e5a1ccc6f187e12845394e86992349c8305cc9698c289c3b1b9c8e64de18c661ea43fb865298633d0410d8f22879b168c1e646978be61a5a5a9cb5318623d645a9cb531bc2086c7c94b538432085c6f249858da21a8e4c286a31e5e086479949859e423d6410f8f608d47085435149838b5e163429681d092cf07940068021014a183a119d0fd0465251678a84511e2100b62f8802c9287142c2d4491b810a065a119c1d3035a08ca485c12726420482465c17f27b9230e2ca90e691470e3c078927090bb15748e1483ba4da0ab4777483581ce4fea33bc1692a9919c686a82db0a0d12a616a82d70a19083e0a0917081f3169445f40df841e037c25487031195037e25487090ce212a406f85a112ed037e33884a9041e21742ee80210bae006c33b866d106a03e441c80df1ca520d62d5883526c24034977892312c654144b34835a522216444384f1002600940a0815f1cf119de38484a88ce312a442e8553106a21741bb84a90ce2242c0b3947f0aaa1d443aa87bf104e1bfc28b928f094a246a338c4a90ce21c0c49c467190ba039c1cf820f0042006c07e85dd0bae19dc1cd88a2895312a410788c310ba177401085d7003650e2113c377184a1b043a9420f8952089c42e83b309d6083c3388957107622644ca937d094e260a42bc0031dcd1cee1b886c1062e05ac39d46718ce2) (ReplayFast.packedGroup 6 0x4aba0f5c60723f106e6296852b060d03568c494ad24ad02c601683a68137185c02bd32d229d01460288ec11d7501460288eff04223aba028c21504323aa2016c051074a026c06a802d015e06e402b818506f6355c38283812a4606ec0f5942f138e4a1c1a0829d0b0e162c37493250162074c0e881ed0ce65564337843f0bae45ac0f9826f277e541c73482731ccd07b676b82731d8907aeaab94430d8e05fc85e8709061607542c289c90fda187c83941bd898e48347e541b9805a026c06a8057030a0dec080827904ee3adc76b93131b7100b604d80d500ae06141bd8051056e08f41cf81b905ce06f413c82771d9637f475b832504be098c88f87831d463b546dc8759005906f60de870911a106f626394eb1f9506e61d29325288649c406b83870582041c384873317c61f847e540d581360e0412a825300a20adc11e839f01aa3aa40f58e0081ab0954129825703ca026c028823d03720e9415b8e0b1bf217c40f6875d01aa0b9c17780b11bf506e6129825701360e9402881b92aae510c4b382e70cea035478e8eb30eba4bca0dcc2530136015c0c2837b074a014415b823d073e06e486d932524e206f40f5c75b03d506f675082ef05823accaac8eac8373095412981e501360e9402882b7047a20a405882e701aa1d740f58eb281ab0adc1cf87848163203c992409b80ae06141bd83a500a20adc141823d073e026c19480b104ae094c12a8f0b1d56380c3ad92f281630ca40c282b71d9a0d0414e80b11c0603546df932b1d7a06e49de81bc83733b347018097047a07cc01e820504dd035608081051c963c1caac8f0c816308f412f82631d560bc4785409b874a3be40288057030a0dec6ab82b7050608f40dc8f0b0162380c12f82551d563b342f8863303da1d8438c82291b7e01c40c38e7100860ab4725809b01aa033a156c5f103da1d5c3b28ecd01ae09d404c8f211e1a3af479e81e3218a186c19580dd0c1e083471682ff06024f1c5ae42298076447c9de8ebd037b09d472540b1874a06e47858d4700a2015c0c2837b056e0a0c11e839f015e02c41148ecd012e0d8c0de878d1ce21ca40188ad7017a0cc41998c2d08a611243d6422985060e9402b818506f608a433a8f0c845354340528228816306ec73880b5016202bc785823d037a094c75585f125e61d8438c86530c6208eca6e950d0453392c0808dbe837b3c2c15b823d04de3b3416a832b06be409c79e41b9874a014402b818506f60adc11e839f04c2098c12b8eab1c063b340f580970eba1d7c3c5820502760ab40de81b906be351c1998229185a207c78687430e2619cc23f83ac855b0adc1cf8362840b0adc7018eab03d61d7c39480331ce20b940dd85ff0de202f422292e91e19015e1d28051056e08f41cf805704c2098c1028ef91d56380c0f583270eb908161d28051139a0ab41028323a1460c8a102c3a52aa2555c2f089ea80af0e94028828300ae2734aa882ad040a156c1919557297217861c088d4864705dc91642ad87020e2c528909d146d08161d29551040a0e041d2955711aa27aa102c1772146436ca9f861d2975015e14183a5055a0e7c02882b71df20c8c3c085e10f061d647858d4900ae19e47868f090ce64224308862f0e0a1564367911902ee297202bc5e11e0e3c34aac82051c96266402b8ebd2626453a102c23d2ab2392c02b8ebd262636fc080802d1c06097c75540578ec609d402b82048bc31d8c4e28f0d218a3af41608f072ab2392c06d8275040b0814766860d20fd0b0625f84c7098a2f745f1908717b50ab615682c085e317c43ad81ec85830e9417389cd1df20a0c78690c51d7a0bc416089a3250a26ea160cf0d0ce62efc869908f23fe0b045b184c70e961a847838b5f09922d72160c70716c90ab61d282e7139a3be493682c106f62114800880f10463c3475e912d0ce60bac77782ad056a49c406b955904fa3c1c11284c7098a4a1c52d935714a90b061d2926d1df20b9c9bf817303aa359475e82eb1dde079c15a85e105812736a1f932526fe510a4e5c159032927265f68a5117d2283c56b49c786820d1c14e81af264923461bf8381213a2fb2379c673211248521bdc28313320a0c1bd870913a10dee14189a30a8e0a0c2ca88d106f612bc26089cd13923fbc06b85b70fb6378c85691771376400437948d18b2a151c14185b50fb6378c46889bb07164962468c5470b2a16d43ed90ad050652fc379cc2d138a42744e342c1874a27aa15dc2c10de60aec73d800f25d91bce1608fc305b217349ec8bcc85e70b041798bcd20d234ea179c8d105830bcc15c82c105920b3475395551ded0bce776910505860b1473795551e0901461d2805085833bb41658e6c857739ec9d68d3a855b1754823405180a21c145ea40658682497c1a34051855a0194936909d0576094c1a092ed00a10aee1568065213a50bc40781af05ea49b4194828328922f3469d92ed235e44541a2825704aa50fc2c389cb20a2548c23d82bb05e60c4c1608eec8577271405a8bdc80cb0ab415d86f3179e5124141806504aa272c721838b137602d455c4e43a8920e2c5af49cb9c020b246fc406585760ab45e794491c923a8c03282731d41019615682bb179e51247248ea300ca09dc7214065855a0aec5e780510506019405189cb068d39261648ecb04e63c0c75d92fb04ee)) (q (ReplayFast.packedGroup 6 0x330273fd36d0fb64c0c2898511224d39be043940499832d1ca1e8af4929b0bdc4bf894d198139b607880de9ccf16bca2f93612ae133061a78ce51982515a732c55d0dae066c994830a998330d42ca85b31cc6333c66089b49cc7165491a4cc18cc20324a1e84d727ee337421792d8929b25fc17b8cc1129939562ef8026998333044da8e498b2a131c721cc350b7138966528595098e3f9a660c705198230645db4cc19c4a330271ecf5f0f01389642e9093007a0ca414180c91c4a38b64c789912ae138960b18dfba4a60f8a660c355187532ee043862e929b0bdc65d8d0b129932ee17b8d0b183525361a78a9e92930d3c64642f792fe0bdc4a4894c996b131c39687db0ffa529c91a8b3917d3163c5e0494d9646309c5978be902ee15744a689b5098e32d456585af035e448c1c98b4f0d8e2cbc2d386e51bf532d61b980dd1caa0424036914e929b2c8c5f4894d16462d3c6138b2f03822fa44498979160e0d5c57a943d10c22d1a5f4cb15184e2cbc80088270f3a0db48a18ae0929b4274565494997d225344a4859505ee25fc65d8b99198232bc65a85b90fb61f8485688031bb30dd437f835b0dfa1a0433f86bd0d7e1b742f4903a998332ec5a08b98996b131c26084af136a32d487c8cc09683253c4a5859513d60e446409001104a434c2d98cb510922d0265dc595197637646404e1f81ce45926ecc38b26d61f6c2dc85b3098e32d496989b4997716546128de30fb6253c4a585b90b66128426384af196a26d4660808707ca4e94954959297d30bdc4bf8cbb17ba2fa4aba8dd928be42744bc8b7e9bf7029c29d828d1aee0e846bd4dd9a13a2e925f4d57517d237648898d489bb316544b6896f174a55c46ec42f984060c548a187930f36442486982f90b6d2fa66fd8e1f17d235261ad81f697d316546a48be9136935262ca943d1a91387e5d28c8d0b2a400441290d30b66333c4248dd99bb226d270ace1f0f3509ae064865f04d527262fe918692f325e44e44dfd86b231da6fdcc7706b233925f4c35917d137665548c8c9a930d64626947d297d32ee65d82f69a8f03742638cf78166559a65dccbb071a33d60bb90a92b8d271e2ca89c699af032ca194cbb8e0a4dfc5db870518d748ac6524be99552313217bc97f05ee2fa45918b4f184e32ec583909d14622cbc2a38acb02d20ddc8748c6a9977169c66b4c6b965e0c741d14c278e0a2d3a5f4cbe918d632ec4bf8cc7195e2b443ed90ad19ea315c35485a706ea0d6c37e8c270db251b267ac359195d32ee6358be905ee32ec67b90ab02c242ac1c98ce506ea33d463b4cf785ee2fa46358cbb19ee565c5db4cf7a2f22e9265dc97f213a32ea67ac13f063a3a4265dc5a71976335e14e86a91fd2549c32d9006997745e45d28b7f86b22dfa635c70518d6331a64bc06d290531ae17b909d17d21c14611d179176d2fa617b8a93213a2fa260dc70515692fa65228bdd87164dac3ed946b0a2614445d7c75323dd0bde17b8bae919f03044674bdb8fce1e7437d4bcf976e3f5c6724baf994a2d3c5af8ab4955b11941384313862628c42ca94bf150d0c4e26384af136a228c55642f792fe1c1417b8313175e2cbc58a8a5586e20c5c2a38a54975f0c4c5af8c81191a1aa4a93835b18352d7e4df8ad094d70dc43c2431394622a4c54f835b222629aa17bc70512fe2d7c5d78b07165e2c5418986c106e20bdc1ab84c7095e2bd44da943d168d2ebe3828b5f175e32345dfc35918992ebe56887e70f3a1f7c8769055183e318a5afca31153e0d6453b4b5d937e4c0a5a0c9b51553131ca5f4a0fa1da41524e6cc351f9525fe5548cd712fe32ec1a78b40938f131ca5985b892ff2d045548cd7139a283c5d790ab192e271c67a8b4112fe335c554c70519ed29564e283a3130315848f4497f8b62273467a8595141e2ebc4c0897f06e21e14a5f8aa9098e55c44da4a0f9682283c9158c96941f271c67a8c19197633dcacb8aa903820e7c4c0897f139227361ac8c6a93931b1c2ae81770dca0a74354830905c20b7c36b861702aa17f48f081fb0cae08bc37b85791a11271e3818cf6938b427c18b8c22892320a424849bb8ca22ffa4ccc999049a094470d49999c7a092c7a548d5842a3762468d1572999232e7318f84908b4ceca664829a04a19c2400c15722dd1eb684e88ca8a93152403a880089234a5c87093ad289d07662cf911c814f019c294858d0922029a01cc1d900711e364ad889b069e25d23c5c75d18cd1e1656887838fce1e748684781a4a2440a3b1c35317cd1d8602294e28ebb4a44585475ba6c64c8451444b5896a4b7a3acd26f086e17fa3abc54716d51c6606f85ad24251c1e73f82d31e711ba67bb823f1e61187612091c68c1b359499581208bff002c00a80d28bc308fc1678e8a8b2f1b941a444979d4a08fc763445387620ecc24b80de8893112479a82471e5111261269396887f2b340738b48875b1b94a63437ba47a07ea1b1c597202d0cce9ed8a8e85e30e04178433189d255fa193cc1315ce302460c8b66864b004401181628603005c005816285ff000c78042f187162e6a160d5512a5e037c61442ad80063b52127c0a9039d090ea6490d4836b04dc0da42418482090c1279536848738541218e2484e7003c09b906284c74b842c64229a09e18543514205803a003c06641ed801a) (ReplayFast.packedGroup 6 0x15548558a4906ee154c55891311e690fe6071957d031a1554278814107f21dac0b0849506b23b041bb81690aa6477c639913118dd125636385550b560e4c891817f06ea3a6c69984948ed7038c0c682b7215623241cf911f051a3b721fcc3f90e2f0d644f143f98a86050485589c106ee0fe419089d2831b063431aca8b06e24004413879d1e05187ea1d82e4831b150c1ac873b06ea06341d181c786422f920c6c7930f2a42b47fb9118828b3f3c3ee8ff70a7e1f640e384fa81c7038c0c6957d25de05140bb90b9229e443c09d806d069e32fc5f79103197105160a2834f173a2fbc79c8c84828b0e7c81692ef1dea55c40f1814522d109060b9855d0d8e399c85c8a17109213bc0999036831b038c764834f0a860504071957d0aaa06345ce837707f207161908bee831b159466190f70ce63c147488cbe82db157487b8ef5073e15948b48c1701ae35941b2814506b2314463788ab18e505162ae95711092470c2e885d903c207942ef81132502198c3178241270904f631786a281c755f42aa8ef5031a1b1c071817728be4bbc0ce90b9221e020403d813b00da0d6486880e517aa31a48818c6e81cb412c0bb829d1c620c24013932d045a187c8e0834881c755f40c686c71dea1554194859909ce23140d0837706b20d6c86888c910c6219c4328eb5053a4dac3a087c50ffa237c46e813b028a04f416e81f301ca059c28d816d06124de4100881f104644b413f827b01c61c5c3b5822b0dba18d438940e583420ca40e2954d0ea21b6436e912d12660c24100827f04f603940719519045524ce0c08805209649f246ec59911ba06fa46fc3770a261444a9681c491bb02bc27d84fd076a1a4c36b86230cfa1a043258451094211dc55548c986ee06842cc81410a8605a4049925906421d3446e88df1fee456c884954c918b063484e859914922314464854306ea0d6488f844f96da3fd43c987950dba1b6c8568ff708061afc37f418daafa0e7c0c692ef1266326c1ba8c2b07363b7c78686732112434426992e92ac23c1c7859287089e09547014c2ba5de326c2b291690ce6328477484a5185524ceabe818d126624de8008825104e423c3ce9016926715541cf856522d219cc774811323850636abe85550b32063449989371516150c1ba917717260684a09909522b64dac882d54d0d7e1af43e29104a2ef15943398ca121ee326c92d84a5224e32520c6c6c106e21bfc410882721da1e748a18a5d0a860632893c4db1e2d447e524832116c944662cc90e3126624dc54583750dfe1bf4884c6bf0d7a441636e8402a207189c3d850e98c4e1012870c65f261543461ad85669c3f12ac70f50c58b3e132c8a3424f8cea4c24127446981c2535a22dc45b08d216323b0c2690ec209b21f8c01702e20fc285fc26927c609b284dc34f06b22de2839d3fd062a2a22831c8f318dd415609d81bb26a255da823c315061e2f4a81dc13b00da55da816c39f06b21e2a469c55d20fa470c2e885d903c6078465d8051069e234a813c35918a1405e1b68fd722862d927c2c585039d3d7e2bc81ce9e97047c23b4f39862a550a79aca49133e23cc5554f31869e0d645394f29869e27e2784c34f14f93c166618cb92b1e32fa781d14314b93bfe1a78cc89def03c48164eef8c4e1a02776c34f1529152625585489dab0d6453c4ec9869e2a5a760c35917053af61ac8c7892fb05a44be91409d7712ec3404eb7869e2e7275ac35914f53aae8f880f5004d3a9e65181ef18e922ae36088aa8a2b10c4252859b034e30b436f8514895b03842564cc7869e331a712c0d724e132060f7912301ae03c456887db0f7a498c1ac8c70890f12cc070867f090e041c325909a929325246404c77814e14ea17bc705169e1c1417b4c6b8ab60c4e043938c85ef0bdc189937f176e31ac18982f72b924dfc5db832318d52d0694d826893d74ffc09449918ca203424c7c15522dd1fae9b089ea85ef0bdc75383130e122d0466242f78e0a0bdc75383130e1226d4849885d007a26444c78cfd0fd6389217bc70506263a9c17b897f1322263c6168353104a31dc869907d0a7a155c9508cfc9d5352cc3a54ea78e0a331c5db8709183233f2751c00b2b093a861c588f29d23136c2528f168a2b207c41187130f7e145272bc03f04cd0c4e384831298471b7c33b43138e0a0c4c5a74165863e0592597c0b51cad0c4e3828e91165e308c67e831319fa3a4456887db215a40046524e91965e4274611cab5184633f2597cb2f169a28c42a38b23169a0bdc4bf8c1b986a4a82597c705198e306c6858b2e9c8b391490b87e4996b0a0c38d4c278342456a191c38d06452cbe3828cfc8e370e441d3436987be1c6a17bc44505ee1c143848cfc85ef25fc17b894d06d1225626390be86d31b7c1b48e9114623a8458a86c1181a209485690d3184e2cbc65a89b511262254ab88ea6996b131c65a923526062d1c2af850f23593a867488a3106d21b7c7508b2f06d630b441290ad21a63a8c4da8e671d4f0d2c5834ea3898e32d49818b470a1e437a750c3691d2228c44498895072227aa748ce91139a26d2748ce911d422cbc1b586df1fea0c845704ea186d205fc36f8893112a0e4496d952f1852074406b8b472aba0e0425795a716713a4658a8a551983309c5974369959639fc4da8c27165e0da45a784af069a))) (q (q (ReplayFast.packedGroup 6 0x255c3a489f70e1a04ecabb8fdd0dc20b8441e8bed051a0a8436386d70ff6036465b871719791c3607181db06ea0d3c03c874913ee255c4a981730d52352c2ae839f1fba1b8441e86c70b7a1b5c31180d9197a12fc34087fd100e42b43a383338dfa15b439e40d98d52270c33085830dc618542f3828d03ea4d9a03cc1730d52352c2ae839f0dca07bc0d7934906b603644988c1d2ae2549c4f68c99016a12fc1998079027655dc0368be3051a042c38b872d192642b43fd902926f10cce3ff881f0d02459c9bc4079897e02d41ad83750e861cf42b686fd1fea208c399880302161a04111807881b30d6c37281af269205cc354839f2002207c41188270e66200c3ce9219066601e409d957700da07dca938bfd13a212fc95c40798dca06bc9a483331fee1d0c3548185073e07dc4e8871d016a12fc7ed91b5247e1cf4085868101b2036c1d483b5077201e40d1806d0c46426438f897b0e191c76354952717f9113e11283351c4a09f2199c8db2ae1076e0ed8333089e3b547e787e70f3a0dd41d190a51b5228ea227c33303b616640a0844f1f9e25f43ed87dd215a3fdc42d83a906ea4de437e83590d7e1af436e88a50289113e2a1859906b224444868b8102d2309ca58910486670e7c0ed80e309e21aa422783330dca1c747e787db215a4004852884b14791c76071839f03b6113c19986e50d5213c4425883f1511113e15b81db0b32050438e844f1f9e25f43ed90ad069e22bc456837526f21bf435f86bd0dba0512227c44f0e3b038c354839f03b613c4372873b06ea212c38e897d2b222d5c28d83212461212e363829d05c20b7c024815f036205ec684830908fa521c774471d8e76218a201c3f90611076e0ed871d1e621c740ed85990a861f347e787db0fba42b47fb834f10b60ea41ba93790dfa0d6435f86bd0dba23ec20141db835e038c372871d0b32076c4298ed51f9e1f6c3f390ad0f3a0dd49bc83a306b61bf435d86bf0d7a36a452f86dd109a212c5388145072605fca5781bb068e3e5c12a8e3690a70d64360837114f229bc37f41db8e3a16642a1873b10a63f3c3ed87dd0eda42b47fb885b07520dd49bc86fd06b2076a429c359213a313a38ec865118a0cce38e80e30d520adc2cc84f11e121b1c7768fcf0fb61f743f090ad0f56200c1ba8c2d26f20d6c37e885510a61afc35e8a630ad21b6436e89c3028a2a440dd84bb1d76115c311948d0665231643282b70b32150c2278fcf0fb61f743b690ad1fee216c1d4837526f21bf40edc6bf0d7a1b740ed8402889f150c15b859906ea0d3c4a88955089e2fb2455d3f91fa9219e06491ce8e3b1cec1a7871d1529219607181ef107e1aa44328a891f9e1f6c3f08a61215a200ca9393791506293c35d8ebb0c46189c36b85591501219607181ef107e0adc2cc814106ea218c7e795910fb61f7435f86bd0eda42b47fb86fd10b61b741d4814503b7076c0ee827a90c70dd42a182b70b3224bc4968be3089f0c84227483f8e764004412882721a61e747e790730df5186630c9004907b0d3c64146e18b321b041b886e10a7e1e6626392468dc30dc417386a91a9615742cc834f12a6255c37089c3197a02d425f8bed22861e4c3ca8799215a1d0c399909f257215b40369579037d1b8635485830dc61b8471581f51b2a43ac62147cd869e0d6462c47cb815e0ed422891cf19791d264a989572ae107160aa81c48e8b05d403d819c8e5f0edc22b469b86b22e02152c6e50d860a9434d471d9f9e1f9c3ce8371228629420e2c1f305c906362d390d8820b1aa48a240e3831a55f40718105069e13c41cf89f9205a071436381770e3a2e741cc81a12ade0c2c3a88201225a52aa38ec17712b6257c2aa9093229e552c09d815500da1c7465f84bf094e4ae4661872f23e246d40138ffb27d51c761ba859f2262558466184a101c257049f641c592b6257c64283970d82547c9428b9c820b0d3c2cc8a9713f225644ae81410a860dd41ac81c526f21bf408286bf0d7a15b436e873d0e8a100a0e2c8270f3a07141d1410582820d641ba85430b324de437e851b0d7e1af42b686dd08061f2c3e688030e3a1d246ec818b020a560a398cf852a711256a948026831b0634abe85550b56038c1cf84950e6220f476081a106ee154c1ac90d1122e245463990632ade3a848678a67086e1d443aa87fd225a209c6ec84c5295640049bc8c6918a21aec7f583e502ee0a345ea8c0f0a76085c9ef8d02907b0e7ca8e909d051a359475c902706b2080c5ea473181c655f40c684950aaa16ac1cf861b051a24dc41e83770aa61cc40d085ab17ca0e6c6508f8f1af63a8406e91f5279e519464d8e590db23d6c11281d9042e06cc9ef8dd6907b15542d58b930e631b1c0bb829d061234fc1fc4717897e15040398627076e4ae439884048c3738c42aa839f2156305ca8e817321260d948e1815500da186c843929d051a37fc76e80b517fe0c5464d461b81ae186c39690ad2b824004650893512723aaa30dcfdb0212128426295610b3e33b224ac7170aaa16ac1cf8495138248ac4f786c702ee0a74184828d07f216146c5861b20fe160c684476ba2760b7224ace31107e20f4855951d02e6424c4f780d702aa40047558823142a1efc9308a130b3e421cab08a0d094245921fcc53b209e546a0c6c0e32afa06341fc8eb5133e) (ReplayFast.packedGroup 6 0x31a20e3c5af0aaa1c0c2ce81af10be229c335940109d23bd42b286af105242149b785d107a230a446590d127de047413740d99192329206ac5af00f203640e380d505f211743fd834f10ca05cc85a8855115b0d64622486588ba035479847fb88ba4b9c1d780d5073e0b9c1a7835914e623f43c2c3971c81117697383af01aa23ac1898f0911d603541b8834f219a2942221c8eb1dd90be606c80d5205a036406a88531d9103562a784e90b5e06bc17c86e501f2169435387c125ce1634025859b08864a249459451025e0d641ad85971fd2297c1178fcd08ba035487593a907ad110e3e092e7009606bc37280f902e653fc0a890b52692009a17cc35905f2214c84e8bd518a24864360814485f3110c2ca8eb521560dd454582f914b9110e75e8853156d071e03c80d9073e071c1a7835908861e145688a6b0fce1e743fd837507460c8482e47fb95a21f9c3ce81850a9e1204189837507460c845eb4785830a153c2218481069e1f3418988c91905110e1a78eff15a21f9c3ce851b17dd0c4e97386a70b4a153c27485af0d8e05fc61b8615271e17ec20b8d951cc242120e3c18500f203642a784e90b5e06bc22181c70dca03e42d286a70f824b9c3c2934925124a2c37b804b025e0d142cb8fcd08da18ec8f988cb21d64ea20e3c35915a21f6c85687bd038e1fec89180d701e20c4a3fdca6b18a1071e8558bbd062e071a2cdc0f90f09110e0d7818500f203642a784e90b5e166c1ac835b1d7a243c4898c130dca169435387c125ce549c2c686f725124624025865d0cae04bc8f990eb2752110a2cdc07901b242ac4c587850b36329a3c2c6af035e13a42d786e510ca16943fd459b862e30143f2908316d903661cf80d90f0a25242cd834f1296253c1208a928b37166c56887e70f3a03641a7851b17d51e1606c8785069e0d644a5894f152655c462b478594aa166e3b580d9915a25fc2cd80d90f0a427454381bf193a22f645e95628f0b427465140d98b3603643c288ad12fe0d6463a8c811899166e06c88ad12fe1b04464835918ea29dc0df8af918e103663c286e5035e0adc0f7934901b2166c75388db950e2b443f3879d0a362f822cdc7850dca06bc9a480d9115a25fc2cd88c91566234e25d94be91930c5c462c3710d821bee47186fa8f0b37f48558ca50f0a38b455a478586e21e1467e48ad915a11144a688af86b231d2456c445129a33f4354952706b630fa453c4e91f9a40ca452c173216a16bc0d786e5037e53fc2c68e550885219637281af269216bc2d281af09d21f04973804b0d4e153c1528fe923e618ec7e690eb0bce218e31586d690ab517c9b087f890a705cc860484d8932037a405c3b5101520fe18b832117c51ffe18b8a388ff74b9c2368fe88f97135ca52476b869e33123a4cbc30c5d1d1e31d86648e830a740bb84028e770c84037958b16d91cc63b582de8e3b0fe4185471786ca42a2370d04717c60c6c627467d82e616bc8f88eab0e62009a25cc4b900e64ae228dc32116d90c4e639837506264de2071c20f0d261b5a03cc0e30e0601e20edcc77224506fe078951c828b422c9bc407981c616640ed855d00f205141ba81bf1f9e42943ed8359114e2294856937920021bf435f86bd16ee1b740bb867c837f0d643e6855d1702068446f94b106b61d043e287fd182648ac62786c702ee52f40df444f845a526a0dfc59909fa06fc27d86930dae549c3118c6d089a1a020a2c07903b615742cc84f102e6113c1ba87cd1f9e0d3c3ed87e706b223ec48090ad0e6a23f447f937920021bf435f86bd188a1b740a28241027606ec4ee819b098e4d42120c1730b5e15749bb824103564902227c07903b6157407186e5035e0dd428d8fcf0fb60d643b690ad26f2400437e86bb0d7e1af436e86e1072642cc22783468dc305cc2cc88f511f219f6a5e81448a3742741ac8375189e4004413879d208e0e8a189d5250df901e60ed80e30b320e7c15b86a900f23f3c3ed90ad0626146c1cc834f06ea4de480090a50dfa1aec35f86bd170a22bc45686dd028a05dc09d8e648a370c4c03c8fcf0fc2200c3ed90ad03b6038c354855d073e1c349bc900106b6429435d8b690dae549c3118ebb17150c4e03c8fcf0fc2200c3ed90ad03b6038c3548d4b0aba0e7c0b98313069e0dd49bc86fd0d761b6436b93950c46234c340867d1d76131c32589f30b4e3e02189c0791f9e1f8440187db215a076c07186a90aba1b940f781af269203649bc900106b61aec36b86231d761a0426389d52a4e27a206cc0d92a390bc6363931e81b339b4ab8407981c61aa40ed8599073e01e406c839905e20d3c5cd81a111be52c47ee87410f8a1ff428d813b037e13ec18980af076a27dc8e788f31979146e35482a119061b1c0bb8e64862716640df84fb0f960ed433f8867089a32f206cc39f06ea1c341cd80d9051a3b7a06cc39f0e1a0dd435484f10dc204ec06c9527038a06dc1508b9129621ff41899379104a423cab6816721850c4e64c855d0d76146c36b91a70c46327c34084b70626324a06cc39f06b60362370c39f0e1a1aa41ad80d92a4e0a84370470da8be25e2370c59919322e440d088df29621d043e287fd037e13ec226918285431b048009285104e1e7490c8b6281b323bc5b989792456307203cc1db01c61aa46a5855d073e05cc1a7807912a6)) (q (ReplayFast.packedGroup 6 0x549c7f4906f0c563f52150c7c128a24b9c1d7804b23122014a5686a70b4a153c945836f0f9a1f04973804b0d4e16942a784e9077e0a821b7c35906670d6c60942a1875e549c7f4859723e63f5412b81f79a824fe2082c1050542029c5bf4105814e22ba06cc0672afa01e405380d9020a07dc1a7836f066622b21b7c1a10b2a4b9c1da86a70b4a0ddc608856906660d6c1ac86e5180e549c62486f70976192c2dc87b908a90cce97581a111bd07de84d81f70dca165435385a506e20d641ad86f716ce19845be84bb06662d520fbc35916ed041634d81a10dc20d641b78c4e81b3029c4578595129a2dfc25d85b90fb6378c7eb8bbe814f352c35480d90b2a07dc363810509d2153c2d287c125ce2dbc61b8481260204ec0ad83ff08ba0d3cacb88b1014d11762ca834f16b228fc190854716d643c403a8167082e2e5a1ffc6a9053a0ffc803410581b207dc35481050aba30dc311894d0b2a12ec96385b8820b03641cf81f70b2a1aa408281a106ee47ecacb8c1115261b64425410596c2291431a836506d604145cc41f781b2117430d83770342165460886d92b2e47ec3e0815b11d6153c24092e70b4a1aa41cf835b03ee270c89091f31f9a195c37d8a7d109e0a947ea90eb10c51bee18283772952450c25d8a568c371f0409d88eb0d520dd41a786fb0ffe28fc372861a8df728f45ab863595a20c84883461b8b2a0e7c3ff8a3706b6450c0fb879b1386434c50c8a4288bb03642ca894d05422e3c5b084bb06e20cce70a914285430ddc2ca894d097616e43ed8de3215a30ca06cc6a9073e262c06c82a10a9e16943e092e716de30dc980815b066606841a7835b03ee0ddc1ff8a9517da05a4221c32122210ffe354829d1fd2549c16f865723e6078431591e08667291c5b183211dba0d3c1ad8b9b16e60a747f4826105bd0a8606c86a9073e0d3c66286e50e1a212a06cc33305420ddc0d088eb01b20ffc06c836f15110ffe0d0816922210a861508b9086672ed49158ca28627157435781592362542c0ca91dd08b90c362748815103103ee65391631991036641f907281ab055c1e640a78b721a8425d9431151d019e053870300cd033e1b889c480cf029c06a807900ce036406788532059036603c80d5014e019c07d80d90d8e05fc80583dd0aaa3ca41a78ec9205a1abc9b78c37076a188c2048cb900e21314142840081b33b241ba834f01b2321207dc07901aa029c067ccc700cf033c033951d0cd655641cf828d1dd1019e0678313128e16742748555073e0ccc363817f0726448c18681db2016500c19f806725161aac80187b701f649ec00681fd051a488a199ceb51192409a189d0ab0c6a1abc833813b0626232439d8be486270dd44f780d98d820c5c37d40cf819e26d430d8dfc819f2ad406c90ab1bf9029e06a8079105255f42218595014e157406786a711d60d3c189833306b2311436386d7098e48d431192c686671f0409d834f25ce0ed4353859506b20d6c60484c7246a1f6c3ee90ad236a427c3cb8c54862723ac1ac89dc819f029c22183331369029e22185af0ed613a42a785a50d4e1f04973848100960d3c189928b25124624a2894ad002e04bc0e783ff0d8e14ec07d80a707d61b8c6ca823b07963f3430480cf247207a41378c0887ff1f0409d83ff069e22b21ffc34f06b21ffc53943138f8204ec1a792e7076a153c24086a706261e5441e8a7d15a21f743ef8c2121da131c8da8c7f296e31f49d383fe907b0d3c2ca87ff06b6298c26392350fb61f7485691b5213e2a443cbc6d913851e564f287ff13351dae22189b5129a1d2c1a78a930fce1cd425e92b900de2faa221c7cd1316110c3b583131079110e46d876b069e110c0b583170f8204ec1b88797138a0e8c65b856d0f2a52dc3a1873d1979236e1a789f6918b406c18348658a9e1abcac0482981aa16bc03c81af2afa1b94414855d02e6219446284e90b4a1a9c3e092e70b3604ec1da81db11b616541ac8fe913b611b4263923523c6312246dc59b06b2313a0edc1af0b5e076a462c865105226d44628333929a12f43a587db0fba1f9c85687430e6a05cc1ba9055066523161ac8ea690cb20a40b9855d0dca06bc2d7886509d203e42d286a70f824b9c0ab93491fd23f34236863b23e643ac20b86d690cb20a40b989b510ca25343a587db0fba1f9c85687430e6a427c2b6873d129a12f482a4865918a0c5460048298dca06bc2d788651052427446d8ca290531b940d785af10522196274854f01f2169435387c125ce166c2c694512312012c944916b002e4dec07d80a7087a14ec8758fcd1fd120a61b889b5105225343a587e70f3a450c5358a5890532324559418f80de0c840c747fba162307a22ed2cd0dad076e36381da8793413c17cc4e90796168c8019520838f1b14875900322f505b61e4850a81ab01e406a816d10be15943818555198e50042ce81c705f240b41e8c6af210a4c0461b42f9990a328464d8c9506d64a34ad141c7869e330c65f83d1197105b642f85650e0642740e382f9280205b45588aab154e2a2c1e8c37125a90be60e3909d0e0605b455a41c7a13a1c0c1cf80d9038e409c2d785550e0616740d7885f114e19aca0084e90aca19cc77a86af210a4dbc2e883d11dd230a408e88cb20860a1a0e3d40110be15943818371038e0d646398c6f25aa) (q (ReplayFast.packedGroup 6 0x287a51ec6271b6d28ee6168a8c94731bf437f86df0d82321251bc623186d25962a18141031522364b28067111928565d280671595284e0338ac0935727c403389aa934326f403389a094232e7c0338ac4941b27ec03389ae940f233c23b4a01a41e0ffa4f9ca8d181a29fa2a4c35515190f3e06583ce850b189c1428548840b06845ca40b3816639ac1028dfe903313a440c46cba74a1b2a2cec3c52b25107636385550b5613a42ce83d10d5e19ac20e8c3693db174c2ea86ea93d3194471c49e5897627f24edc63d04ae266c7d486650b4e1f524e8c63d04b6180c1bd477382a61dca1d9c3b3112d22b608695028d2336543488fd4909b33a445643b380ce25c21d8c3b1076621323eac63d13a21f524eac41b008218bc87f8f2d06b508d61c6823493a31b9498d480d8bfa203498c49c584b24cea406c617264e01ac406499b8b92172c97f820c8e47002c3914991847a08da4c5c3f309c5204e02e881292fb00fc9d6497b847a033246fc03f11be107c270808d11c64eaa4bcd0350d6a472a216c1f9085a172c91e495f8a9e1564811495d8aee40f24acc57723551d6e3ad8a7492af15e48ed480d80d254c2320c6110ce619bc8448641230a20324aac4c519d5254e71582ae91df025c4774951841608242e4800b03f5253e104820b002a4d0a4a5c4e9270d25265728203163124e622888ee926f190c80493a5047524d600a800d011d24ce2d795a4925f0cfc34782b4925b00fc9a24917900a0c2248ac045009a11ea489c08d01221574a9c491187e60f5a487c18702912436129864306f5240604b8249017923fe32188fb84aa4872471c05b11c5237e20f88de91f300ec08d8d7891b7131c46d48f58c0609846b348ef806a40741dd48e3822a023246fc61120e1236e25d88da91bb047c27148db8982281a460c543227922c666c8ce3076e3342457c8af16360de4587489186ea2242457c36706da2c32456d16119de12dc67948ab896e2842448c3811635218e323904090b7264467c484f9bea381427b8e0e909717342ed8664907f1914375483da6622e82102c205284920ee03389bd016a2e82414c23d051520667e68746902b4e0421680490329203e68283f88fff133421b942b22391d4e1c5875311511fae1c580e728411f363288aaa8f7304cc95547b781821fe40b88175119d1e5e141875c8f2b1b04800877f13e91dae1c4939e8ebb0e341d3473b869e0672386c4372a9d1bee33193668dc30c2c15483c989d20f22364d21f18f50aa636482a9216507de1c895510b5e1faa03cc8a10a9a4fe403c404f853a16f4890804f0a9a07da365c80527511a7606f80f11e411a6e0a7829f22bd1a5e8f982708c6b0ed41ff4129a81604a203ccd9500f1041621b81052349186e25188908a9700dc34b449188a649fa240d1ed0eb911762d3912488ab03247c9444385aa20ea220c45128510ffe2cc885a81ab154406a43eda85e4eba1e6c55b2aa50efe2ea8a0086b71724a9a4359875e4aa21a7c533216d0c9e11e92f4860f1314a3441e383c6203a17cd53b1c8d089e0ad83cc83b305449c541b189b21674274843703b24fa40d888cf282e412a0fbc6e5126622aa0cbc31d031104162d686cb28b503662588504814f05cc85a819680f33f548904067814e019c03c80d9044e0414183869d0d4e2dbc2ce855506b240b417c89e325de40340fb8491064e2f5217cc3770d8e05dc80585ab26c2517c5b7855320c631cc3db83ed05f10c9e368805085f315542d582f8860f03643638079014e04140bb900b0b3a13a42aa85ab26de1b5c98084092ad1041603380a700f2036411381050d5e1a9c1bb83591d6a299c1908bd4820b01e4053806701b21b1c2ce84e90aaa16ac83381050a964a2c0978402820b089c3818377020a0d3c7648bef0642299a082d06726de012c4a386c70b3a13a42aa85ab053a43447e081e1020a1d54413840312660a8636c90fa820b387436384e9186e4c04150862f2006179c20b8181020a2012150c6150c2e059c46090da844f089c5b782a085f30be406a904a844f089c150c7031d81089e4a386c709d215542d587030d5e231c833815b06ea434475b829d223e3fd436c893308050416825844081b3029c03c806701b20414113859d22521c0c81341058e0616748948ec081b3029c06c87030342089ca098a8b06ee110c5f240d9814e1c0c0338b931192292203cc0a70e0601e403380a701b22edc0828cc7034205dc3638dfd053a0c2410081f7136a47aca3194aa83ef05dc36385550b56453c1fc91351a7d04165db8ab506ea299c1908c0281b3019c03c839f194a2f3c3aa86c12a55029eabe806700f2029c06c8105054207dc18383590f821a9c1a781a10a9e1b1c36b81770b2a4b9c02585a509d20e7c1df837718220d6c36c83270dee270c62a91f322b212ec20b83991b390efe1cf836f1a910cce20b933c860f07dc1ac834f16f20dbc1ad8b6683ef07dc1ac86c70f821a9c2d2854f2516514497383af009646244028307069e29cc1df835b14be549c7f491f310c63f52183d14106ca0c1a0fbc3590f82514497383af0096462440294ad0d4e16942a7928b09d20d3c5bc83bf06b63fa42cb8b671f9a095ca938fd503ee41ba150c105014e0a841ac83330f9a0dbe2a785a50d4e1b1c36b930128be4b9c1d787c1077e) (ReplayFast.packedGroup 6 0x240d18ad10fb602dc0d7838f213a228c5e381d302ce035c9e58ad10fb61524978898717bd15264c38c4a816f068c00480b716be002456887db215a0ee41a98c84877330b462241a387720e3c84e88a302fa068c54543b9801229ec1a98a96834b4f3c10584e9077d068e33987ec81b712bc28240659ce6019205bc3910f5902ce0338aa280f3019c672400980f2152440e80b3016e27cc0f78ad10fb642b4194823d056e166c354952720022b443ee8ff70e86019c48e892113ce3234644814107fe1cf459783b906be06940d180db001127ce03c80b30a92207456887db215a02dc354952720021aa42cd81ef15a21f8440187dd1fee1d0c3ed8067191a32240a083ff09764754643867f0c9611447f495830aea15b453493f31915207605b806715462a1c03cc0b700f22074685806716be31ea34bd0250d2d207603c85490d5202dc2ca8067103a28542d9853f14de2a7a40ec7db215a27ca03cc549016e16bc033817f0d8e4e3c5318079151a32bc568820f0fbe1f8461090ed100620745f34a6ba3aa32aa40ec9410d5229ac6548559186e188c316862b0d023654730881c94c71b1c27487c125ce29840ad83338bf60cca03cc17f0d8e4e3c685817f016602dc2d7859500ce2164616882521a628542d9853f153201e454f4a158b66298a504c69d1071207625d8caa8b8f1654033881d14fd15262d880b70e1509e60338a0881672b1456887db215a152450a81ef016e019c5b08ac515a21f6c856900100ce02dc5628ad10fbe43b461087dd1fee1f6c8568549142a166c14386e503de0adc48e8921191a083c0a083ff14d617cc64380b304f20d9437f86fd0d7a1afc36e85c684f30a1c0d7817d068e09e48fe8a688167019c40880b313cd09e63398c8b1f2e3d8c13c898696c340045ec4ac5942a1524543c1ef016e16540338a7f0b36207654f853f20020e1c3608825248e434c2608a628a93152403380b710221654543835518f62f9c40e89f1159652fa2a4ca1500ce02dc4088ac506ca15241aa8ad10fb61f8435490ad10061bf436c8b67098e2d825b3d3930cfe5114655454980ce1522562c0b7050e05fc50a8067102216bc543835500ce2f9c35486c70616299c5688caf0fbe083c0a08c2121da29ac5628559186e0fe499392bf1a5d2d8656589f0950f019c2a48810942b019c05b881106aa2a1a504c355196525567e392bb10a9229680c84a890ab12f495c47798a821de20bcc3b102f11f2e07f89548eb315643e547238eb21c8a38dc2f71429076e0bf81da8c7f22fc45241c78a56071a2dec3af26b10aee15b82ba84e70074139453182ee2152120d45f04810fc627783f08137026c98c44698a6218fa124c2491bc10efe36283be87a30e1c23443698a9e0f42193c4c506d10b061c882c085f7098450442f3856e0bca03cc4e90b7a01e205bc705016d0a4635782f6816f02dc06883270522078c56887db215a089c56887db215a40045f28ad10fc2200c26386810fb642b480087e70e6a01bc34c8627037a4ae46508c9501ae1c6a148c0d1064e16bc2ca958d06ca0e3c1488ad10fb642b451c429195162a5c36090010dbe4b444108823104a2a9c879912d21a61564545828314ba080ca6b827b01ae08945b085b52412144c17b82fb09d20a449e78f5096c3128425d812701922aaa193d0ab196a1b1c5b08ad1064e1f6c3f090ad100630b44fc84c70d02188c36b85591972189c5f74b61952e39244cf4a85a25e535a0becd65041205f48c549e984463c6a38dcfef19350c9e34986af041e0bda113d00113dd078e2ca82ef151502de05b822703c616545af82ef9552267a0f1ca8b15a21f9c39a8be513de4af40f14227847a16bc1c8817f23261b1c1858a6705ee3f3c3f3873506aa27e45f78a97098e078e0379564816f1c6c05b822711460e3c33981e3064e3c341778ec48fdb3dbc52e422786aa2a5c5f78319064d02de34e823d06aa32145e3926b11462f241c781af0a4e05f4a17927118520e9c06b8117044e4f843348c9b016e12ec4f44227a85e233c11382f70fda2b4410787dd0d263fdc36b83ff076a11dca6a90d68fdb3054542471b847a1c6c84e839105824b6ca97817f0466002c9f086c706161fb4a0f95b096b310dc266926f223a06b40d58e2f004d2d5e29f85471461246e2ad891a95f3000c7854acb9596130465443f589ce05041ff87cf07ea062a565c4af097632b487c8caa958b0d546544ac18dbe13042d992d10fbe1aec28b8c212345298e9508a62956b10dc266940724de233a559d58705ed0c161bb8304956345d46064aafa2f22a5a24ac1732a96125254ac17329cd25ce44c806712e52a4e6478067162d2a460bb90a8951f2e9c0338acc860b1e4c1828de3215a158c2b090969513527c7e74a8780ce32cc55190ab15a226fc6484a83a3f62b3a540d0b50d3a443253ec2f714f330d47e74a639536298c54c4a738a7e4c72538c0e7155d29be2dc84bb25b929ae03a84c10c4e2f2a533c4e90a9e0fe2531ce630b6a267425790f915392986357854f186d297e34f919a90171014405818a8987130c25e8cca82db15340b64a599916498464580e113cd246e0bb81551235243e015890e94af1b7c593475b89e2019c0a0875a94ab1b1c0bb8308949f06a458d4a459696019c6704a439752019c5674a3f8c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c861819d007a0c9435483c91ff605941f88e2b03c20ca406d8009072e0a3454a93751dbd0fc62ae8173033a430c01e954b0b5e4d84363945f186e19f41468495264e22b4a0a830905aa55221e4c32907920e5c2ae8173033a430c0ea805b25f10f262ae8173033a430c363803d0b5e4be4489805b1f090c9606d957484eb2f64643826b8b66130431392c6849f093c19480db0012019c13581e10bc6517c1a989030d5238aa135c24f001205cc06d859500ce09ac1208353188e3034360837d0dbe209496890d318ba09d463082a981e2276213ad2d9095e10c49048c5f296e318a120c173216a16bc2989361048109ae2ae83131cce1aa4ab8896f1092470c49189630a7e01b41be8ac0849f002406d832900ce1e341a9855d18ce25dc83e4227807e502206dc00902e6036c2ae822703c62174036810d074a00249bf81731cc6131c3f3920b1d723ba413a824f1d8d089e004885d021a05cc0ea80d700da398c263920c83c716bc6b28f85279d0696aaa903500924ab2086c705001206949bf810d0552278a0d2c10d0012036c0b990c105ee3f3c3ed90ad044d059627686c30792244a086c00901b605cc2ca810d04d643040f182f6821b00249bf82b710ba05cc08681cf03562a041a9895a821b16bc004855d01b605cc0d287450d3a42d4849885d007a04340a887f9281217442ec81e502c909ae42e937f02e6212413581d5039e0d940d58a8111fa241c47b86df26e509ae2d781730aba1d14849885d007a5384941869d216a2124078810d0ff2241c47b95a11211043642e810d02260454078869d02e62124849803d0aba4dfc2d785b1064a058ca7483f104d616a4282847707b2408ca8885cb0d4653743c045058aba525c9e0900f0a0a1b148c086d68a0b14142e58165997605921f8c55d0baa1b0c1f8426b864a04340898115007a53842a4826b19d2171c41f86470b19171e01e949b270238f2135d1d108ee191c1ec90232a2209ac30e4549a92e4f04807863b0a0a1b1462145058bce17dc0b243fd8d8a452a1e4c55d0d3e1b0c61e41e38a7e05cc860954b2126217401e855d26fe16c44248a810e0a1d1410481e70ba217640f081e50bbe178c1ec8cbb0e6238ac3378ff70fba48242508165039e15e42c4849b109a11d496b847282cb044c08686a30f01036e0fb8008816f0d74408400982ca078c1e4813f0a8e02dc03380db15a20d4c3ee87df21da487c4f38c7b098e0d74408800919221b9435392e713860ed48da8c888013019c06d81e307922b440b285470fbe43b490f800902c2323410786931cf5059605b80db213a078c1e4813f00ce2b441a987df13e243b40b28be6879302dc03380db133a398c3ed83c9215a400453f43c9816e036c033899d1cc61f6c856909d1475078e00480db00ce29d456887db03c642b4a2c41e381b6019c0048a7515a21f6c84e81d3a15a074a06dc70501b506f603781bc81b7036c1e4800903c60ff406d8ad10fbe43b409f81650a8e487c84e8be487fb2b443f088030fce1cd43ed90ad0b2a131c34090010c46314489180d701b24bdc59781bd18e631a464b8c6e8793078c05b80db15a21f7c87685470012278c90f89ef224605fc1c786c706160f244f1813f02c2274c97d831f1d2d0f261c783c887731b1c0d141e383c6131c1dc80db15a21f8440187db215a0ff4340862306a62b443ef90ed0a8e487c642817f0b5e1b1c185850514ce0bda282c35315a21f7c8768547243e3214363813f0b2a083c34986d70ab232e40388da90ead0ff61b2839114710ee60f180090772036a1e4c17f0d8e16bc0d143b9939a316a0f1c0db15a21f6c85680b70012078c154c35313f1078e61689dc83af13a49d040db8e0a036c05b81e281b7036c1c781af0b5e05fc89186c701ae0aa4aa8830b077221a40eb854f07922cbc55541d785ee14fc2ca81d7028e036c7e787dd1fee13ec1da87e110061f9c39a87d90d2600240b083b90d8e0e3c0bf830b2246035c05b84c71d060424340892d0c460fec84c8aa6877302dc4cf41d7801229ea0d1ca670615036e06d8705152d036e1a980090e0a29ea05bc1d701b62b443ef90ed0fb642b42a380b70012019c68581a328b204fc90f8c910dca019c0d78ad10fba3fdc3d585af0b2a0ee464580f107fa14146448549191a169419886a725ce3fa421793e68a93019c1ff923f076a321c2688fed07ca156432084228a0b169c77b852922390ff626084bb190e3fbc64443b995a21f8440187db215a1ef403384af130e524406b83650d02462c31185270a72038c8188c8c83472b443ef90ed0a8e019c36481a283af427400480b701b655d456887db215a019c0e9806706a62b2c0bf8ad10fc2200c3ef8c210fb642b43de8547001216bc36381d7195a0d74408943d19560ee465792e712964ea41da83dd19520ff43138be687730d4c09f8ad10fba3fdc2ca806707fe36a491f83b50eae32a4036959483af1b1c0bf85950a0a035ca4883650cfe3f840eb864b0af2162c46286f683a730b462940db80ce02dc2ca80db0b8e29fc800882521a616cc54c8aa3296e234c54d40db80ce02dc2ca81d307722a3489180d701e2036c54e43b982fe019c2ca8c2d0d8e20948698a150b6614fc54c8a9f296e4ea454d85151539074eaba80b78e0a02da0d1cad10fb642b480083b8816f) (ReplayFast.packedGroup 6 0x2e4a0dcc7051491038e17b853f0012165414e838d15221c142db87dd1fee1cc4524838d053a06e468686c721b6428c40680e28663057c16e4325aaaa25f40ca427586a62e0a0e9c55d0e8a517c50b86c72172007400780250266245c1df820c838f0bdc53e8705151206fe0048b9c8357519c3ac866e81f3094433f40b78cbe46841e74009816e002407c855b0356036c2ca8067037e0c940e385a50dca03fc27494b703b610d20e3c0090e9612f405a81d30fb906fe05b800901f2156c0d580db0b2a019c19285a5286e06fc22285a50dca13a43e081510c7e076c12794bf13cd06fe03385a5286e13a43e094b702a218fc4fe40b7835602dc0df81c7129a1d2c3ed90ad01b6019c32391370a91071e0e380b704ea12f47e787e110061f9c39a87dd1fee14fc0df80ff001203e42ad81ab01b616542d8806715521a043118b2f2572035c03691232376311c1da814709f5071e05b8275097a3f3c3f088030fce1cd43ed90ad038e06ac19286e5001203e42ad81af01b6165403386a9269205cc55486810c3a188c8c586d706ca1aec37f427581b606fc03381ab0012071c19280b70b2a2aa464481ef18be051c34f41c7816e036c2ca80670d9206fc05b81ab0b2a3f3c3ed87bd01b2036c0338cd5016a12f407f85950b62137c3398e3b15523a8c52c927b224506fe07c81ab035e036c0048067088a25347e787db215a0c9437285a7117e06fc2ce900128c106fe2ca80b701b211144a683250b4e03fc0d580db0012019c5548c8b03de1eb40a38c60816f03e4004817301b6019c05b910f106d03e60d581af001205cc06d85af0b2a019c0df81c704ea154425184c30b721f743d583250dca03e42d28331085e12e405a8457076a141c0a8815726924a7c9bd44b984ea00240d581bf038e128c03380db0b2a2aa40d18c8883a71a9c0e944a389d210dc9be8324886b2aa4644427580ce036c0d58009037e165453985b70fb642b425191230a9209d425c85b11d321f8440184e328b210d427c86930dc115268008c8c89f3051c8ea44e3837e06ac004827500ce165406d84a3224612e42d88e99064a05cc8c5836514e616dc3f088030fba1eac3ed90ad0d521b8405a92470dfa1b042b4872f191912e65548c868947036c0df81ab0012071c13a80d709f216540338a730b6e1f9c39a85b11d32128c07f84e30a420c943f088030a92191c21a86930dc2475425c814717a11b862ae8aa90d0228dc6444647965e25fa21ac067086a17d40a38c5e8a9306bc37293490d5238c40e2929e8a43175c2ee866f08a513e60338b2f199509d603380db037e071c0d58009064a1524222894d0b2a29cc0b984f92246462c1b292470d8209d227cc6e5035e169c88e84ef086e148445f85950b6e1f747fb800902e6036c06b84a32a4e1984349843509f20ed49a4813b08f64a7c01d819a8a9316c474c44a38b2a019c67b8810838f06fc06d80ff00ce15242d884e10ce63c5a0dfc1ab01b6002403381c7037e20dc4fd80b70dc2068c4f341c78356002406d859500ce51740e3896912c24b8ca8e8dcf0fb5071e25183250b4a06ac37280090aa213a406d806725ce1f040e3804b02a218fc4fd81db0c8d071e251800901aa0c9406f81ab035e036c03387c1038e05443c289fb0c8f1b844f344a38356036c0048067016e25a44b689271829074e2a88509226604ec1da919e8357074c06d8067064a06ac3238caf25ce1a9c3e083b50276128c6548bc32af632aa251c1d301b6019c1928647195e002435381ab0b2a40843ed87e1215a200c2514647835600240e980db00ce3f3c3ed87dd0fc242b47fb88030c8e314c0a3923b0d26128e2ae84c70945191e0d58fcf0012074c06d8067064a131c3f088030fb642b42ae86a9094740043408a3718f506ae0e980db00ce24f400480b709e2191a05bc781064a036c004859500ce06ac0d786e5094606fc50489b513be14fc0a380b70b3a1a7c4f386c1070e093c923469f8aba05cc89186c707260c2c07a87d90d264c9c36b459d87ca169c2648fef223a03d407984ef004e02142ce40b7828e00240df80db141a475400481bf01b6019c4fe81470fb21a4ca9380b689470c940d587810d3e019c06d89ff136a1cf44fe84a316ea292c89b89e68e7b019c06d89ff136a277c0a380090b2a169c3d689e70d821cf23d6c6e50aba448c0ed8f7b0ce634da34fc1ab0012036c03382412a3a0bd406b83650d3e30546458bf30f1b2a1480041ab801215743c081d301b605cc2ca8067128226ac6578c530482051cadf8c7b0af216142c581ab014e058c3c682a916b229ac654478d995a5684654955d16ea32aa3c2c173227d1e060e980db0012019c2f189f128e242acace89e68e7b14fc60a84af01ae491c1b292708dc316544df85b28d3f036c84e869e8d93036466e41a382e616bc36383930345071e2d781af0b460f2c0e3855d02e60e4c370469f80ce32344a68b7519b9191e0338a09135632bc12087848c3b42ac4918e3102e6035c07a80f3004e0554abb806d010a503464340d981c203622f1c55d0d3a41f22ecc3b704063d722e3c06714091526a3994788793408c3e482de849f131c4f241d3849e0f2419480db00ce0d4c4ef8e6303a61f6a1e4c24f079114c60f38c0a8a0b1b3c85d43f1968209c21e4c0090aba0ca406d81730b5e)) (q (ReplayFast.packedGroup 6 0x1564041940509ae183403e80870a42049c82580d703560eac8e982a302720b840b386930da22bb41da83c30392191a1e1c74d1fee4a945a883ff156d0eae1e18d57278a03f4339801d045a10ec0c1826d0cb243ac1d585730a52428487a43aba1d6156428281d3267106ae26b852101924f1403e904b2936303c117833b004e4c3c07e84ef035640d41d5445381be134422945418f96236c4558a0a898717bc49c44bd8b0615f430a8d94805b1c140164495985a2bf221ac551206a4a5c9d6800487fb15843b543f989921c321f6d48b23fd0f0e35681f50786197c316860a879b17440f081e50bbe50bc33183a504d10f266538ab707131b046134311961602c463c42f190c608ea177d2391fca3a0a13dcafb07122af20f1c2e502660b7a0e9c55907f905963f2877f147103ee84481f51f2a3d8c1088f36813703ec5dc402d82ca026c016875d15ca1c240e940db82d20bbc3a7409b8e12078c0b2809b04f616bc84e839102fe42f406d81d50b0a1b1c18583f920d64bec2ac809105e22adc678806f0c4e37c2178c9f714160e043138fba84f7078c13d81bf143633245dc81a728a909ee04d81e302ca09ec1e4806f06222ee42ca81bd12aa0bc406b8bb104d63fbc5d64311871a0c421e4cab714920fb43ed8e6286230e2c06e8dbf0986392a177d0ed12c909ee4cf8a1b22f227020f1c70903c60bbc0b2827b072205fc0ea80d7137206f45a8427b937209ec566947f1649078e1778165213a26e40378b5103c62b3a177c09b146905963848165180a059404d82ef00124c9452e914116c90bbe5728165813605946538b19151627bc03789550b2a002456887db219e06f406b8b8b0d322e341358fef171105960b2809b156e0c6417783871df10bbe18c83a51db907661c3878c82cb026c0b281b909d2153c0ec83190d2907662ca82ee82cb28d42a384348137026c016870902ca1d7434f41d3837e30120b2c09b005a0e9c60282bb15ca06e41898bd481371c2404d40f7a4c21dc413f409b83b205940fb80f703a606fc04d85c284f72b3c73f8b2683c7131c90241d996a205940fb80f703a6076404dcd57013634fc85c914f007a1b1c0bb855d07f2100c48983cd05aa1a8a0ecc6c9137239fc56741d3871a076467a41658dc2074c188831305ee074c6538a1b06221b042cc84e70626552c6ab8995132615741018387097a2ee49bf8173212621740f18cc902aa05940d386df056a1c0440f88231fee1c4c896842f07a2535c13d8cfb01ae089433e8495039e3d4429a86c51ff615e424c88dd19e20f24870854128ea097c39844bd870e1dbc6124311994e31e418885c30d824dfc25e41d38372036c18981d3172627bc95e80dd0e3f0e2c46141d38e3e165444a81d28e3f27043ca89e28dc32d4458c89b90aba131c8008823104a44b440190d3211e0f44340920923fe2d2c31382f7159e2cf4429937f02e6424c42e81e31ff62c2c8f8803d1fca0544a048f648a0b1414ab446c985e62bf234fcc05037e2b9234acd452561191e5dc81b9159d18fe0a187568c3b06fc2e1ccc906a631e2251cb0909462b322cec49909360fac83f40838106048409584d1269d115e22b8ae28a9316543ab450797a62934569917916a9138e2318aac89bf395ca4d44c3aa1a4f7a1a1cacf16320d0c51a44bd8ef62ee225cc38b2869128e3ca8b1688af287c55c834315a910d658c89b91c8a28d21f6d0cf133d07662a8879703b205dc8f383b90d8e15f41f6953e81ef03dc79043f582b21544357830385ca0c0c17043b19e82046c1d880c4879f099c138822f0cc50efe2a3816929322f121d5c46d04e10c0e16a95aa84530e3414e83031a1a13a43578a61101a0b7a0dfc00904522e740df8cbf0b2a12ec44f42758a8e130413a4229983208a213ac075101508a600481bf1762165425d8e42837f08a44e381b90b2a08a460c81bf13f2256ca7e83ab197106fe0df822980122e740dc85a300120efc8948274827b3414407822902790efe0048d0b14910eaea4f85b2837f306455741b98e0a02c20b5d2c70b6d02c60dc82f70b2a05ac0a3853f00ee16dc1ae80d10fc2200c3ec869306a600240df84c703a61a041c686c70c461b5c2ac8bad04d602c2178c0d91765026e1d281770d8e1574178830b217241a404d8c3682d70bdc03b87c302d506e617b87c300ed05ae0dc80091706165417b853f0b6e1f747fb816b001201dc2ca81d395522e4a0dcc2f70a7e16542db87db215a00246168b9c80ef0bdc544800900ee0bdc54481b8838f16cc5d641b98e0a014c17b81b9038e00242ca8b831726051c360853f070e4004923881f094212bc2608ff717662eb427d808707ca0ed4ac941c78a7e00242ca85b714921f7c8768b83243e2e4a0dcc2f700a6074c0b080091492083c3498e7b1705038e0aa80e3032905ae14e838d21b6431caa2873081c700fc01e82e480a7014c17b8a89001201de38289c080a7014c54482f680a7071c17b853f001216540718053077e01dc46386a90a6101de360855d0e8a552c4c78387248e128425784c10a42009c03b93a50e0a2eca03bc7051759014e0e380e3056e0bdc00481b9077e2b443ee8ff707fe1f7c87681410a7e05ac0c5802f0f66083c2f987db09ce1b041fa87cf00a601dc38f87210f461eec1dd86950b862dd41d543bf8e0a) (ReplayFast.packedGroup 6 0x5946024167963228d45728949254d04f60168283278a563434e838f212655acab88dfa82734dcc57d4129834246dc92c40fd959e35cc51a409b90a25102041c8510f89014e8bc8b82807300b414183a701060e7404d803900a61c2407e82bb0d5e14c409481bf03962ee2094cb5114c2056c0a9854f1aae04a409c8015004202fc48592e1014a09b4453858f15062c9a094c3690b1e04a459341398d8e415c3159053100a1774337845281fb00b414183a701060e7404d8d570072014c1b2870901924f1409c833b037e03f209cc6c709d2153c0ad86af1252168c1e58a6122a22f0c317830d0ba6175430a812b02421bac0c0845904c503f601682830e120d9406480b70351020e09c8083005a0a0c1d3838d00721c2407e4139805a020c14183a7071a00e4029813b06ca0c948a08b930f662d9204dc0390e12026c30e816682530a7c51585450755026e0168283074e0e3401c87090106026c07ec389156d026e041802d05060e9c1c6803906ca0c9456891410fbe2e0c5078b9281071c245a88039005a0a0c1d3838d068500e6029809b02a2056427484f101061574016874505061c241d3823d073a1b1ca2f817723ce4b4c1d89253024e03f422285a3079613340d28673027a138c8a890690806369401c8d6881fb00b414184dd0b5a100c7e184432769026e01682830106026c0df87090b86263caa58d5705ee1574029813b074e0e74a2f91e726c24b4c036864719e2301431387b1284e33e467d91d3099a04a2062c67317565454677409b8e122d4417b8083005a0a0c1d38591073a4b4c572826b1679020e2ae802d0e8a014c1418709010605640a881570136060c07e83cd132a031207ec55d0e8a03249e2816f0272133460780fc8307055c0a8815909e200b414183a70aba1d141b28183079a03142908f210942035c4618924830716540648e6f278a04e406b816f094213344618bb31fe2071a0b7d3c50a4204ac013822d09bd03ee2ca93528137014c0418159005a0a0c1d3838d0aba1d1438480fb0136128c57140fb89e200b414183cd131203160ab815102b2009c062844e8137014c041815702a200b414183a7071a15743a28365019239bc9e2813901ae2b3c44e8b19167a474c360816f0a8a2d2c1ef851c810700b414183a7071a15743a283650e12020c058809b2a96263c1048993194e26546029001004e03141018f6301f6060c11692e904d9060e412908f10461efc0648e6f278a04e406b8183172224c464991d31c3e327a0c1c1ab0342507209cc0c90306048204dc083016200b414183a7071a1c241888647194e1e546024083805a0a0c1d3838d0aba1d1438480832a96263c104809b159a226444b8b1715c6009c062904b0406076411680d701ce3d8c09380ad091a2d2204dc55d005a0a0c1d380832a960bdc1c6874506ca164429f889b113a2c6411380c50d82035ca239246810700b414183a7071a1c24188864716321e545724053805a0a0c1d3870900a6153c09c8083037e170c6ab95870d5e142c17082e5204a026c27486c714c20bf420b4083810604e4384816796a228d45938831159d020e041813980a6153c0168283074e1c241c6813906722d441e195870d5e142c17290dd204a15d40b3838997720e24653416782ce291a1e1cab718f2404c653433980a604e40168283074e0e341b28339064a2b448a087db27962e4a192ca8b2456292209cc02d0506153c189916f032a06643a28139010e05c41e683b10d2e142c3558325079d0ce60168283074e0e341a1802d05060e9c1c680530a9e0c4c8b7819503321d1409c8087265605c41e683b129361a5c572822d0a1650244c2405380a60ce415dc709016e0aec38480b716a10eae60d8a2c867700b4064828303520aee32381cb9992308c55b41a994662b345928169035230b4412908f0396035c07382bb024d0a7e61a8bc482f713bc0bd829f08050ce60298082857713345a440b785ee16440df8b2723f6191a041c02d05060e9c85c839c80a700b414183a70e120e3405b808300a62d441e4864682cf0ce406b938314e1014e01680ff00a62d5c0b38646810702dc01682830e12020c1e683a7071a0bdcaa594ef131e430c0ca83d50a6e4cac08a8cf1180a33e42ec8ca6822b01b417b80ff00a614fc08a92090fbe30845728b3d282243a208ac4a119d214849ae910c816f00b41418709074e0e3415d8310810700b414183a7071a0bdc38480ff010602dc08a8aa50c8e059c1e48b5082cf0bdc02981668673296c0ec8a8a81b7036c92c4115816e020c016828301924f141d3838d0e1203fc2ae954b131e06543a2818301ae045429091d30c8e089c02981a119e233ec65383df09564882113cae503b22c620d5c1d916c5060e0648f21221a412c116947a82cf164494a8b18816f04e401680c905060e9c1c683650e12183432381ab016e04840958b53099a4d3ca7195a8816f00b41418709074e0d941c681390106191c0d580c90c1a24d40b3811500b64c3c986808f086e003c01f804108ea060c05b86a30ae61b54ab441ab85ee115c28380b1212a2ada0b3c02d050603240938167099a19ca0b3c833005904e6016828301924f141d3855d22de06540cc8745293605c4116833b0672089c886871904e2119c2904083805a0a0c06493c5074e0e3417b83650e12))) (q (q (ReplayFast.packedGroup 6 0x2bf458086df06fa04e2009c0130bba175c3378ee88027148400981171e41004e06680b10026216403388408037050c0cb4013819a02c41d78013004a008400d818901be04fc14c9389031e1564045888b00e2370436984f71b91063e066818901be04fc14c80250036004c01093890a86221c19c83130fbe1f9c876879d068621b40b4818f10e10d0e9088c1f10f50ce6066818901be04fc381889c853313c44c4413f82760ebc0338141027e25bc6208904831320b4033883881bf033405880df075e004c01285d70b9e006c0448299110e21c4190806f031243b43ef8313128e4fc40af888b0c5e28f2189c973111e151c26385b48533006c00980b10112033403388d900de0a644b9888f00120efc45c4299819a02c406f83af002600944a393f102be258c6d984c526be132c6da40cd819a173c016801303f503362ee802d0b9e1c14332802d00260084066829881630ce438483390e0a0ce401680d1113a2654058831306ba246219cc33912ee0ce4033889c86731c0c1d792e701be16b49b0897306720d0c03388b91246486c4b743438e060ce44b980df0b5a4d8400980250042006c43c892b10d90ce6381897301be16b49b08013004a008400d800910f2221c4c483711f9e1f9c3ce914310e10a662ee8021046e07a2149d0e704db09b4068426fa9e616e212ec25d22ad07a613781e901a10a2e35689c905c907de14c8fce81b314fc2c885b70fce1e7406c416f8a7e16443fd85b681c30c8429f859117b616da06ccda9074501961c7806481a303440338c3b10210346903881106ea30ec1a180e11022034425d84c101b22bc45778abb296e429419c40d981b212bc25d84c115e62bc487c8aee81c3036443a887301c205bc55d81f72ae228820fbc5470b761f6c85686fd0dfe1b7c36080d115d607bc574416f82de038406888eb0672527c90440e181b221d443980e115d207dc55d882f15e60a2c29e853f0a8a0ce457786c70a8e1b2c26883e5144202048cb428ba93e16ea0fbc29301b1038606c80e105262aea070cae70d821df44fa88cc81b307dc1a88abb01c22bbc4d2856715ee02dc40894a70fb642b406c828b06ea30b437e8aeb0db206bc891839301e63e5c80a834686a3038457789a50ace2bdca5994a681c3269407087db06a2433c55d43518ace2bdc4d280d907ca0d442d6838902e6252c19c853f070e2d7457443878ab2159c57b838701c21f9c39a87e1100603641c4835107ca16b40b9853b134a15cc2638bc1051636043ed90ad1b16499c8918c2d15d50e262ac8387102203843f3879d01b20f941a885ad1442307c574817f0a760a2c69f43878ace2bdc4d280b715d203843ed8de3215a47fc55d83871442151c5ae4387a6fe47da1a8c6c703ef2ba44df80e18ace2bdc4d284c72412529c3a5833901a22bbca5b8af081b32bcc4d280d91442159c57b939101c1067e87d819f298903860fb8aba81b312cc070838715ee0364a6c872d0ffa0d4472d86f923222bbc41184310f7e2bc42cf84d5090d0d461a88abb01b2145c36090df15d20dd41c0817f10222f1c57543878962151ca6c915281b315842b380d915ed0d469c883438ace2bda0fbc9a5068620449bf81f715d62ba46068823225a0f444664343934a159c57b833b89620dd406c85610abe437c28b919086730bdc408806715e90cc620584190a75090e82e824300ce1d8a192ccd900ce2d0a191c067167d0c460338b1d06962c02186c5a50d610bf64b8800911090b06481806710ed0aee46b806710dd0a7e632835319610a461ae835106ae2c6a141c0c108764fda13acb5b00ce2ae2131cd1b1b12357419a907484872b641a58ad684533e847ce86791f4906f60ab87c0830f0e2c561417b82f609341258e0a82f737e41288eb0820f091474584f71ee903f67658e69030e36e207cce131c4e087c71440b78e0a16c407e80f900a602dc0bf8391037e0bdc083952f25b62d2c06b8c14820f06fc51a8ae5137206f406b81d481fb03e417b859100a606fc59381f7150503e602981bf164e03e45b78a3515ca00b42a786af14c20c0c311815b01fa26e41608acf23f605a41c1936d0b1e164ca4487af21aa2d1413a83c1167903f65b789cd146903e6593802d01a20d4458540dd9d4a093477340538e0a427406e80fd005a034402986c7071a00b414e90a3218e436c686822913361f440bd81fb0661014e1ae805281bb03743ae802d01a200b4191881502ee0e34363914f19ea0ee4185811f023215c42bd8d1520f647646b040dd871a037414e90c721b6551c1d3869308fa0b7409d87d905210376382824301ba098c51a40dd9372131c01680d126fe2b3c86780dd0e5a1ff407c810684c742746b98ace84871c1401680d10486165400489e31a8e2e0a121c35d01a1072ea0f85f71975071ea669077089106ce42284488357406433841a9a2aa090a0d2c02d0511060eada92b48303151c2a28a2a82df35cc510416587961d22029c00900a629ea09ec381070e2c32016c7050059043637882de807306cc1168596800b168c002402d8e1200b414180392b1a0d941c8838f02de060409e816501fe043458c8a35164e2d143608488827b00b434e885d027a55ac94e83e2830317440f085df0df505be0168283007256341b28391071e032409e860d02ce00240b2cab7194e) (ReplayFast.packedGroup 6 0xba40dd8a248a670944779451d8a3a3e7a292c84f048a3b3c73484f71db1041e7bf81071bed14861228e208a3b091c7bc438d871a431caa290da8627031c189450b805a03740684065805a42740d7806489e31b1c1d5830a84fb12f43848057071613c455b827d0ac219da13ec0570e122adc92c8751225a00b4068835d18f2142c09480af048a09f406b80e719f6133421b946f0b3a422482695b08a1704ec0a08ab289e31c245a844bd8e122d440bec70900ae2adc3848c05005a03441ae870902fa0c6463c8bb9194e0d548558cc882fb00b4068870917720d54664909d071e05f47b48ca68027004c25e44df80261e1226ec0132785132e009929e8963004c55a44a380261a42246c0130ffd12260098916890f004c499404f8026013a053c013014d041600981048363004c0d84469802619f2072c01301c9119e00990e088a7004c432444f8026233a224c01321d5110e00984688863004c5b844178026474a1fac01322d50f4600991e0879f004ca8443b3802639821d8c01327a1081e00982068757004c4024359802646921a7c01320950c4e0098c288607004c307421580261fe20e9c0131b29072e00990c882b3004c352413980261fa208ac0131fbd03e60098fd4818b004c2f340278026009a03bc07715b5015e382805680ef53f456e40578e12015c5728115005a031409c807701f219a203bc801027215443a2807681f3004c2d180d50aa21d14016904b00ee355c40c40c58e12031203bc0f900ae2b9402b870900ee0454009802d01a215443db85a3299a06ac40a4077805a034407f815900ee0fd440a88d1089105663848057180903e607c870900ae045402b8ae4822b06e460240f9802603e402b802d01a21c244e58b6f0aa205648608087023e046434f83030a6e05c482586b7004e359c9ae82dd046e07a4497884d0b460d3a07cc013005a205407c8119032a04540a88027013e0e1a08ac119032a058c0b88fe281f300b4068881502f5031634f8057805a034402b80c50aba453c3a2819d0a4a06541048171062608540e981150e0a004c01680d1049608fc1d588cf039603e486b863d1b5e087471341158026074c01680d1018a15743a28195229e08240ce81710a4a0c4c10a87050756233c08a824506b218f48be90d706850eae2e8941a86b3373478f82171e55074e01680d1018a15743a28195229e08240ce81710a4a0c4c0e98215873a0d64021821504a23d0c79282171ba50e76126839d1bda08446ed439d843a084c7b5435980260e741d582171e860ec412383591e550eae0098f2504a2091c08a83591e3d0e760098dd304a2091c08a8dcd06b307949cc43139392440210ac115049a36c410e8e34822b36b470882171c2d031602b80c5022a23d401687050625072e10f82151c410456062802d0e0a072a07cce1b1c66348c692823f042203e44ed8e22818b1c2401680d100ae04640bd805702260204043811f005a078480c8d672702365c06285c90c0e4c1c996855d0e0a2724aa590890a6a12444268359022a0eaa1accfbd1ee208647d74313a83e4cb40284237862609341288e188237004c08c80c70e75031608c8f4a80af004c02b802d102a263c0fd85fd06b22d4c04390190c0e4c1c30185cb03c20e9c1b2870921120e7425095010236238c14982370aba272429a86bb1fe60ecc06286271f410ece17b8bbb24110e7600983a7005a015c40a898f03f61c241d985fd06b22d4c043807b1ada406430393070c06078406887050aba552cab889c9073a4434295853526ba0f3442685a911960f0a1e6c013140d0f261238f7487873e6c1238f768767015c0168815131e07ec2fe835916a6180c2e583a7046a4224149811b04510d6602b802d102a263c0fd85c9265a453c4a84057805a034402b8143299a027c11b85cb0ba6027c0f2855d0e8a0834351862f1976443c1ac8195076641e202bc02d0e0a507c1e186a300ae082a1e1c0130cd2507c86b81cb0bee18bc2ae85df033a135c7fd8f5902e227ac01341b3805a06cc06843bf82ba05840259132876714dc293911a876309341288e16875f2e840338ac68757216c5a8802d0713019c6734387805a4914068437f87e618ba1a7c0130a6614b42c6834f015607a21bed45d19a212ac66f4351a8ee3a6450143438aba1b5a19ccd7d211a34ba0e6d271130607347e943139e92092c71c42c184a2381a14cc6511935014e992805306fd079e01681d38e0a19a20cbc01303a61a9201ec03d2765008e0018f14803f1b1c1cb40118272007c4ba801f0272004448f8197004625b4442853f00124bac45a40238272007c48181e103ce1a9c91c40118272007c48181e1004600440f3831284d3019c43f413f9f9e43bc460401f84d20a6409f8067032e04e40f080230022007c0f3801910d60b0443c8313a8be057492a42c186ee0c148a182ba8533019c0f281e705820a6443f42c182720d2c1604299835e165a0cbc139032e063c3818974832f065c0c7426980ce226a0cbc0670e06226a0c7c139076506260f281e1278a4944068414384d21124068413f858204e601680d10bbe07940f085d10e0a199492240dfaa4e0342067cc1f1302033a066c57724e502c600981e52449022e83493d30d1e1bda012c705004901c66ee8f6d043a3c9a012c70318ca019c584402195f6)) (q (ReplayFast.packedGroup 6 0x17141154543869e0d2226fcd831b0a16321aac29102fa0d541a68afe85bb0a7416e44bd82ee1b1c2ae871c889f1b1c1a1442f991e002458743df940600244d643dd8bf627521e6ce0704963ab21dfcf8d1f2a0af4746408f87e6023a1cbc4b719a10e2679982211e5d02f601a802d207e13dc3c8872b017a0de6033894d19c5093e1b0824f06a10d8625d84bf1405093e1bc836128ce093a1bcccd928ce0d82189c4bb095e0c8c189436186c2337c2598a0286c3131c25789fe83f30df403381f8862712ec2578cd4850b019c586415182a2009a141d23310461efc92e4227a96e2c1a0cbcfcf160d063629f854714ed05f657e806718a5059e1b0806706bd04f66588067164904461bc8cb081c30e245a840a78bde416200dc01b099a03c421b8ef724de16741f18763089e14dc7af401b803600b438281e100ae029c0e084bd016e1cc407083130ce6044493880d7044d044609e86591c6e09147c340e1874a059a053c01b03820024382817c80370efc38181e10222003c02480a7032e0efc0268045031a006c033800906fa2a846688cdf050a2fda00dc3bf0222065c02692e7008a06340fc801b09be2cc45968b29241230541ef87db01ae1ef48568883251e2c3c891889080370f3431183bf02220134022818d25ce065c024839703f2078400780a707ba006c35482830fb61f9c3de90ad0f3a10bc07084e78a4e14e436b40e189ce2b6c59c832101c248cc1d18b110e2e2c72273c62715be0f7c8b29233251e035c8c68ad6885f28fc51540a78aba029a00dc4e7031a07e4217801b1461139e580862715a510be0fc83570e321a4c8538b4716720a14570401ba4121f7c87687dd1fee1f6c3de85a70cfe192c23d8959085e1bdc349923b254a006ca168a2a803749741fd8a2f00362c121eec3cd032e2cec3138ae2879b0efc088804d008a06349738197072e07e4340439783f21ff43de90ad072e2cc45a48b3b24660f7ca6c88bb164a035c8918a92872f201c86987fd0f7a48245a38b39054b16cc2af925c850707e40f085e3050628c49048a32850707e43be81f916922cec1428ae283f307e45a484ab167507e626084af166d065e1df8111009a4b9c022818d007e0124007800d0016169c0f084d7201a299422a8577079a1d84213864b0c0610bc311862b2b2604540fc83dd054a297c0cb877f069a176459084af0cf5065e033800909be32c45508a9309ce150c4c64111877e0e5c0cb828f0221065e26b85a703c216bc2e180c90e960a0c4ae858108720fd40cb85ce877f217c3854397872e07842d383bf0b8603243bd8959275a1bda3bfc4df16362cc4596859125b11df60c085ba877f0e5c088c1e1077e1dec33485a702211dee2d386a902231bdc6b180cd12b20444060877187ea073a26fccc10012338a1dfc60303f50e5e0f085af204613a4a0785a30e161a9c4af94850ee2005400e843b018203a40d6947b26fa137c2c686ef09620a3c12983bf0ce60eb449a8209072e1dec6f48f971ec6085ca21477b8ce63e523b8d023281e1c2c0f083f50ee20a3c2e180c912ba448481a47718d4e257c2d1860903c2118c147903522421b0c00986d6853f019c004829e8edf174c21c83588ed711244a54763818206b4a3d475d80ce0024673427984f21d7459947618b5e49a4227c1e1004e113c3b045778b0e15dc0228761809a11d23aec34d164d1d66863822d07551b0e36186c50767074c07c86f6875b0f2c357854f09d205fc53080130c2a0eca11ec23d0759034688980d0807300e40684757847a2022186c30d01a11d2e9b280d0835708f40d541a9847a06a20e3c23d038d137626e80d087e30fc40684749847a2292271c4e301a100b601680d08e8f08f4a0f4745847a40aa216c23d0859128e25180d08e7b08f43ea4235847a08d239dc23d26691cc611e89508e5f08f44a74723847a212a390c23d2339013e02780d086df0dbc06840e581ca0342233c46701a11c6643380d08e2708f43a341c5838a03420c8c23d03210dee11e837a8e1b1d840684701a17e034237dc23d0e4517fe11e85fe8df3335c06846e1847a4aca0f5c23d03d51b2e11e922885f70bec06846c9a87a034222ac45501a109ce11e8272846708f411946b7847a435a358c23d26751aae74480d08d4b08f48e2469f847a419234ec23d23711a6611e8d668d2f08f48aa4695847a44e2348d1cf01a11a3e11e87e28cfb08f495b4239847a08e2338c23d23f919a611e924c8ccb08f48be43b1876203420ffc23d03fd198611e93d68cbf08f46cb465d847a4cda32cc23d2695195e11e90148ca308f49494647847a493a316c23d21c9187611e90788c1f1f4c068460d847a40ba07cc0f901a1179e32c80d08bbb195c068426584ca0342130c26101a107ce0f980d084b30964068425f84be0342065c0cb01a1096e12d80d084a7094c068425784ae034212ac25501a108be11780d08bb308f47ee423184620342061c0c301a107e611e81f883f708f40fd4287847a0a1a144c23d0511034e11e80d284e309c406845d78cba03420fac1f501a1099e13380d08ba308f433240bf817e0342116c22d01a1173e4e180d08b87198406845a99fee2802064c0c901a115c6a9480268acf112436b453d9a7a08fc6ad45358b421bda299c29d05bd0ba6299819504a23c0473b93b91e16) (q (ReplayFast.packedGroup 6 0x5ec6aa8d4d1a5a33fc2f7802b07761ea43fb80a682f7353427484ef007e237c0af8d531a5a17ac0bd81a904be34fa0d4cd4d088a16042b9847b1a26096c69e81bb11dd06962c085290ae6147c2398475084a108c32f8264831b344c6a18d2d03760b2c1b3417b905234fa0b2c4bb098e26c2032c10705ed015e1118c2e80a70e1c029803d005a1a9402b4053807a00b41c3826702da014c29e8d5d074e0194370858b0dde02dc9ea833705be0a9202bc0571ef902de0b6863b0e26199c377906080cb0b941524057847e3cda029c05305ca00f41338057008650ec382802d070e00f413380b72b65014e02b803d070e00b40b2838700a601920b6c6f508e256ca0b2c2670c5a058405bc46f22a1019602b8709005a1c14ad98c79290a02dc0dc818d2b3e089a029c057007a099c15b923920b63a0a01ec02d000600f49228705005a0694ad98003007a060c08e810f039a19cc283802c807b069400183a5005a0794029926d12ce08cc5e3877f00ca06444c8865724e2149c29b85cb0ba6045c087823703522664368862f007a0b92029c705034a1c2402b8003005a014cad98747032218f400a86b70ba2199410683cb25823a0c172827e80a7000c016817b0e0a0694384805700060e940168119013e23fc35888fb0b96174c101862f0da2014c0b2816d018e50ec74182e518f23c3405b81b904f505b62ff861d041a3a0c1728651073a3ac20b2c16501a618740b64203805a1ac402b802d00a619ec680872f041a01a405b83b921524afc69d8c7880a7014c78641cd886e51bc31b849909360fac33741bfa1121a720d4c679073d006e16a93d2800700b414480570e0a06a41d281cd037e28d41d281a9039a06fc05b8003005a0a243848057040609dc00d845684ef02dc18c801b1ae62afa101c02d016e1cc40df8705005a0a3c13b8e79092a4e6c101827d15ad080e016849527361c1473c81bf016e0a3c101827da9be4a1c286852484072c3410185211ea509de17f802c839b000c01682890e0a09f2001c1a9074a000a0dfc705005a06e40df92870e920d02001c705005a56cc144800315f20ab4ad88277021e39420d4c3a5005a19c423b81a5051e1c1432c842d05520e340d482e90c1a0cfc14c8fd3039a149c4a14299805a069432c842d071a0e9402b933f0e0a11dc965847d0e960a6499289bb1e150a6614c855e85d30e940d281a9005a4cfc32c842d071a11dc96582e10c0e1a6448682e8835300b402b8659009215e40fd91150b962644960854f035115e602482d5209111de0168671074a0694147933f13a21964216847708f625641c684cd0af2168c88a934d05ee18343c2800d03f6172480487808f0b00b4338847b0b460bdc32b8781805a213c1288f1c8eff3f4c4b383f48b77353469684f71ab10ba61748e0c8abf3c04761855f0b76084432f8eb08a4b149417b477b9da208fc75647639026022214cc7cd06320a623a5c74b1e01157e2af8f008e97094470045bb9e023b0c10b8dc68abf3b0c10c8f188a0f3b5c11f8eb2896b56b44bd8471013a02843778712892b180c02481fa873f38fc1258f4e86cf008457f42ab85ee318a154c709050d0a9642b8ec7048a08fc6ff92431d490a0e0c8800d298109fe0288506844f2af494a8afa83ab0dc41d187930f3642b48699249213d065e190879e8043019c0108abd03aa065c58084c1139d065e0ea8067044e1f6c0cb806703aa089c3ed876f160652dc58542278042019ca588abc83ab019c58580670e062c22010c06703aa2bec0108a23044e2c242a3827f0ff616ea13fc4bb098e13042578b0304fe269a010c06700420094585427f960243e458242018ffa201c3de90d305490086033827f134e05cc0ea8afb0022400441188250f7e434c1008b05253200842578b0326f6482406b8b070e9653f4580427f80ce075457d82271612131c5548b5d20020cec2c785930a8a208c5828b0316021ccc4018bc0844f019c3818b0a840305cc033856505522c2425a8b0080430e7c0be806715f6303441290d30dbe0044257861b24122c0c58394fd00422c042af828283ab0e7c84e817d00ce0d9c0bf822703aa035c9368495104644b413f820127b9089e033839305562c043b18b09073e05f436f8495104a434c3bd8b050c3612bc5819209044e1c2a3bdc06707260aac58087631612125441290d31046200c39983e50ede2c0c77b89a7098e2fa491a476f8b2628623b1c39f0ec50aae1cf839305561d8e381878a896b47c40088067294e12d44d38b0301e2133421b81cf07c649bc71780268557019c58486a100ce0e4c3ed90ad0929078e0f182aa8ec3172c3b745678a62159a3abc2b726d1061e1ba8186850312cc14041aba59e050a0d4c1ab03511d263a487568e9712ac8b242bd857a243a11ac23500591c764c8802c84cf494413345318a620042027c4e9009d04162d681048947175c251427389de09ca34ac5310d29067e073819e84e353341384719999a019c59b47179a7a091c6c346cb967a019c669444b81421b2a126c44b1e5609347c1444b847e091c7a140b180b602c2081cee30206391a177cee31dce112c77042aba6d20bbc15592388cf7371433d839d0436088c791467b873a37146e882191b9517666ff824b1d4917162e184768aef002456c42958eca1cfc14a8297000e) (ReplayFast.packedGroup 6 0x6e88584e90002472c0f084ed003600ac024401b805200dc02c8001239a271400091cd1da6160c2b986f70a3e00a4276803700b213a4972801b1fa21c5c0168d7721fa02cc51a405980020a7481a4037805213a400091cb0b0614b4a4982d522164b947fe802b005a173c01b93fb04be4732024c62b08cd00de6bb90fd14ba2a2c18a8aa280570a3c0004029800200a414784e9239616142c1802d0b9e00ac6c68d771aea361c166825b013100ae295851f27f600aa014c001051e192c014802d0b0615cc37b80010b0a00dc6ba910b239a096469e834900b100de000852b0a3e00ae12f802a805300b42b9864b000213a48e585810052097c7ab828c8053019c2c185730dee0004295851f1aea00a4015d1cd0dad00a62c2858304b234f41a48007865e2c9a000c5850b0600040bd82b7000e0b54014802d0056012401b8d771afa35d403c84511a32096404ccd3d06920cbc6598bef02ce0c5414a878680f3336c0338b4480ab2fe40338ae48093160c0bd800700520b6c2b986f703c213b407c862b221500de0158029006e012469e403782f6001c16a803705ce00ac01481f505b60adc0008d8d1aea361c343832f04ca0a5c68c8777012e1da411586310cc500de015802900aa34f401b82651b0d01661978cb280ab00ac014804984b6361a01bc00102f6001c16a8029005600dc112826d0a52147c98c8429277e4cba01bc02d1aea160c2c2822506920cbc01b80671ad62c3201bcd6b18f500ae0bd802903ea001c16a82db009200041f981e10b0a160c295852d0ae6097c12982611a7a0d2437b802b00aa0c2401b8d991b22349c6b8832f05d631fc5eb8da1042e107c687405589d213bc28f8617268e4c4c98c91e702bd00de295852d061200dc02c802f1a3a015468b40599b1e35bc02ac32f05d6321201bcd1f005e364a015c5290a3e108c214811f000600a628f817b000e0b6c16a91bf0bfa1a52003c0070c0e00a439d8029000200dc68c802b04a234f49658d86806f00a400386070002344c12881a51aa900a60bd802d000e14b401b8ffd05ae0adc2c2858300aa00a49dd8d3d069235dc6978d751a0643f41978a8d14a2019c18a80790579015629680371ffa000402a825304b635dc6978d7d1b0e346487e8451037628b202ac58502f6001c29680371ffa0b5c2c18d3d0692015413080a680ab35dc6978d751a3243f419781bb144d00de0bd800705ae0adc2c2858300aa23d46bb8d2f1afa35d401b805904b6099469e83491a320cbc0dd80b480b3001c303869880ab001c303869902f6001c16b82b700020fcc01680551a7a094c0148d771a5e35f46ba8d871a3206ec018845108822b7459587a706421ce40a4405587e605ec00382d7056e07842c2858309ca07741128349014e4eec2758d771a5e35f46ba8d871a5604b401b83a9065e17bc04c8f3d0ece1dd43d2870f03be0a6c1de83bb00b20154176868909ea13cc223856f036e02d60168b1b15ae0c8418a814900f30a5439b402f8bde11441248440800f00bc00380010a52147c769825f08520464ad6402f800e00a419c802f1cf21c5a017c02d0b0613a42b9826500f100a600092c8800f05ec1f9802f035202f46818d191b1a0adc27480291a5e35f437381bb0f4e1e4466080b50e721cac591814b029a0d3400380b900de2b8205ec00109d206a44bf851f0a5200bc21485fd017a369c6948451034a36aa05ec17b0a3e14a4017842900020adc1f981b9017a17f40d241b99a223d9c69040798dee01e45a741a98a3e14a401784290bfa00041f982030372000428f8529005e10a42fe8339034a02f60d482530179080e19c8d29034a06a41018d34834b3ea413082451a7900be0bd83f3005e23d415b8d8d1a5e3d9c6be40b5865213a466082b71a3236346978d7d0dce00c43d087a70e7e1ce4163814d1aea0a746bb8317162900be000858309d215cc37b81a9005a00bc03381a519ca336c0dc85830ae61bdc274806719ca0ce405a8da1023e2812017c5830ae61bdc2748b4f03520fcc69a82030372160c2b986f7000206a45a2802d1b4200bc19c42039b4e34a422085ef08a2092419c82531a7906a62c185730dee06a41138d3504060944694422789d22d3a0d4c5830ae61bdc27481a504060bdc0d442039a6a09440dccd1109ee34820d4c4e900f105ee28f817b007e14ac4e481fc834b34e40dd8d2882f70694016851f0a5210a4368919509d205ec01085bb18c5069628f85290d1e10a20bdc17b1a720b2c6cd417b859a0b4c69840bd9a7a029e1f98d131aaa353469680970376130a017c11f0519000e016828c800300040d284d70b0215cc017847b0006180c0158d3d0c7a0dea017c1a508d6000426b8003267e1c5a001c003105100ae1228d18800300ac8ca85810ae6000423d85c309d213b4015949704b634f40d284d5088a13a46898d4d1ab234b404b80bc805716042b9800108f609840f084ed08ce096c01681a509aa135c1f985290a5a147c37c802b218618ac0bd8428805713a4277852b0a5a147c0af82db033a237c1a14001888a0fcc0f084ef0a5a1374015807f2aee096469e825f04ca13a427785290a5614b428f92ab05aa361c6bf85ef0c66029c3f987f50eca1e941dd8001005e08ac1978d068057096469e8265005a069426a84d7088a0fcc27484ef284a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc570405581ca019c02a822715ca041c072806704da05ec800882521a63f3c350876f04c5015608385af01ca019c136817b0576427412d8055185a209412190d31f9e1dbc57083ad15b9098e56e80fb95b652dc57040e5820e09cc5298ad904da03945ad817b04c6041c1c580fb0ad216540bb86c710a21f6c7e785b717ea143c28885450fd62fc49d48bf284e7041c136817b01ca35cc5ad426d820e09b4033870317f109b63818ae4807700ec01f827084cb041c3ae8b32849b041c1264055820e0152123c1070d9508d61ba83a31fea1e6c2b08e52844f041c56a806717b108960bb8171056107360838b2b00120c920dfc417092207340df41f982e2053c0cd411b820e513425d84c10469045608381f8821b041c38540b7820e09e204ec44d037613ea029c1070729010e73c8856805b379c1238dde804b0094002827700a60432012c0050d5209dc32d802d0dde009405b809c804b00b40218024813b00940164043800a1aa4298827708de4b9c00286a90cb619542248043068650941724043805a001413b811508de4b9c23587030dde1aa42d386d505ca5094021809d0e42009c08d86fb03f21ba204ec09d018220a208ac6550cb6112423792e708d61bbc3548d570b4e089431582e5022a509402184ed01420f3a112c5590686109c211803b044a030482b40b79aae13bc11380b6849b33440048b28844f355c098827305c5060e2ac862b20bd00961438266800b1c0c01681830e0a00b400286e506a90016002802d044e050c01280110b4e1bdc36986a7023609340b0827a800b089c0638025005a196c37886ef08de09946ae853d016e09b40028e8284cb1c1422f846b0dde089c0128011005a169c1ab835d05222cc41328b2d095e1dea132c0c7258614a42464227804a00b42d3827d0de21bbc13282270bc21c1a113c22704cd09f60a182658e0a0992012c705005a009441480250e061c140168267028611ac374802118ca131c4ef4025805a125c016827d021e4914382802d08d600943bd427d830600b213dc2cb05923a1c1238e7c84ef4914016426d84e604c47404025804a008426084af291e3172132c8290059098e56c922b17b1096e5f3806715ad09667d88fb30cf23ed2034c3ef0a7601a43104251859e0b2c79f402d8b8607a401680c9051a050a125c367004200246324249a5ca561c966423f80ce2cea11cc3f30f9108de32e8258846b019c59a42338e0626e2113cd5d0a7a1b8204ec09f013a357429e906080070a24001421f8f16120410f403d807a0a1a112d50d0e8902e605c822484070e2410142259b8a089446a8dd0844b0884618416388da512a0aec3f526f500160ae800502c5087e9828b32840b17542e681d30b9d07fe2ab819c829300840a441e7856a0ac411681f3004d06ceaaf8581270504461c288af00ce0024088842e82bf011430184b4820f057c083803d005a08140af8107005a027c38e85cb0e75057e01e802d10ae041c73c8496820f00f401695af005a00f469f8d4100ca17647aa802d0dea1cf2032cee704a237fa029c0651cf2014a032c705005a014c147806500a60b5401681e702be06cc01e802d05ee3d5408341b38b4612a2032c1e700a600b40af81ff1d1e198434b803d00ca0a0c016415f8c8e1a3416b86f1293a1a5c4b54053807a00b40d9805304ce09c431e86f10cc9014e0d9868d007a00b410f86f1074e098c91b8053071e3d1c0af8272843f00f42854205a46e03720d9c1b30e0a00b4391803d074e087c029863d0409087e1c7839112a508161d38335046a254a0d9c03d028606cc19a803d074d06ce01e81b28173371410f80b8840737ac8228dd083bf12ec1cb41b986ea0e04658414583722c6c1b682030a2205140dc81df1635080e0dc8b1b06da4c0c3f3879d03bf450c56b41dda952158c1fe41b98e0a2c9a0dbca2900122a820abc157034e08120abca4f158505460ab81508357084c6f741a982624aaa0d2ca8f09760eba0cfc1eb052502a60549010831b01b42a4417b97ee019c571415f8c721baa035c06b00d23e449e7414d9fd2022a0a5c18d136a052c0a6817b13bd052e0a589bd135a48ac4f3414d829a057c50189ad0b2a052c4de91fb13e206344da8a05056e4b9c353836f0d2e2f320c6c9ad02be280c0048a89137905ee5b7814d940a01243818a03029605320b3c38b033d057e3818a048297052c2e389ac829b35cc4de414b8e060f7a0a4c70318cd04b6372823881f31bb437540e58aee2fda05ec5910c7d02e610c82231b9502d668c824b1ab5029e05381aa81671efc24540a78c8618dc0a140999eee0cbc7c440799136019c4ba40598fb61dba024c99f132e019c382899c806f2f0c37883f880571574363828b02ee55dca2f829d05ba295401f869900be0392014c0671422429459d401b83d6097a003c2f7195d000600d86d10036000427491cb0b020124003802b0b864fdc35493e2800f0004147800109d20124014800707b600dc6c140078036000430484ed09d21ae416d85852396012401491170b0616042b9847904b634f41a48d2f1a3235d40dd80068093006c274800123961054232852d00920b6c7fe8d4319fe354c6898d2d04464662024c00109de41440008697005a13a48e58465031900de6c086791b0d00a627491cb0b0215cc9fd825f08f1) (ReplayFast.packedGroup 6 0x16c408641bf860a06fa101c55b0051015e10180571e66379213bcabf00ce09da1e5c2f90793019c50e43bd8b2245ca096c09f02590e5e214802886270c4c19284a505d30ba40338b48872b48dc01242f9836e09b212ec1d3225504b6096810c82db1bd405a41278b4e04b437b4103824e040c01b412182420be401b40438086125a050c25d01a605b4ad98d5d0a7a1bbc050439387923e621b1c3e30ae10d86363955e822b00a402a8627022a3c4a185c21700a90c262c182f084670fec01440b584ce346c05a873c83471b642e7416780da1f1c014414ba42a0d8c01440cf82d2151c190934080930f9401440378296019c119814b00ce26e40a58067136e01241ca885102ce42943ed89b3136a1dbc35089b1006e00a2024c14b00ce0d840248021215626a44db859b2b3a26d2024c361035e1b940a58067136e01240b980cf13521b1c1c9830b068e521c0d1837506123eb2067c14b0d820dc418788e5029501261b0814b00ce26dc0248547213a033c4d4436182960e5c1b083b9869600821b0c3970296019c4db8361136a1b7c1b58fcf0fb642b437e436186c2355c0a58067136e23ac2d280490a8e0ee44d88593156226a40bf86c714c20da4973840912950ee60a586b506c2355c033882b178600a41dc87db215a30341d689a88773052c03386a1136d0d860a58067136e0e548fd936d262e164c3ed89b51362211c3508028861336a44da42ed86c20c442638308840f08bc116820685770bb40338ac8857328b403382ba82330b3415c82cb1f7e3eac8348e9e8223050c08c81e8820f041c088424b820e092a0efc10703bd069608381a48373041c0dc4149820e05220abc10702ad0de60838378836f041c0db414b820e052a03cc10700f10ebe083842e86cf041c1b34355820e0d5209ec10702790ea608383ae874f041c547429f820e0a7a1b0c10706c10c4e083831282fb041c0be40e1820e0382127c107049d0d460838350803f041c00f4325820e0c920c3c107030d0e960838a92873f041c522439d820e290a1cdc1070eb50e660838fc4872f041c4d54395820e26821c8c10711190e3e083883a871b041c4484389820e22c21c3c1071079087e083821e870b041c7c0437d820e45a21bdc1071a110dde083933286af041c45b434d820e22ca1a4c10717ed0cfe08388848673041c45a4337820e25c2197c10719210c660838cd4862f041c62f4315820e3222188c10719b10c2608389fc85ff041c59642fd820e318217bc10715390bb60838ba285d7041c64542e9820e337a171c10719c50b6e0838ce6858f041c67242bd820e336a15dc10715350ad60838aa28563041c55042ad820e29fa154c10716350a96083893e8537041c49d4299820e31ea14ac10719550a460838a8c851f041c49e428d820e2cc2145c107161d0a260838b2a850f041c5144283820e2cca13fc10718c909f6083839884f7041c5614279820e2e9a13bc107170d09d60838b9484e7041c5bd426d820e2902131c1070735091e0838cb2844f1564a9941d789d2000481141d5820e0bf20e4c0870051070e0838b2100ce32b20dfd21900a905ee37f86fd0a2249220b3c37301ce12bc9e481c9106a508c28c856b090902ce0b3856d0165056e843802882a706842ca93c90386144c28c922f0b6902ce073816711521d4c2b487510a2e02ca09fc6a300a903ee24f849c81cb3bbc02a40e3862a015206ac7831f9100a612380290e0605ea014c0e301aa00a418840e381aa00a40338b1d186a0354071806700522c7407d80e51112091c3548547030a1df47e785b71f96128408d8b390b1e26bca4281530d92056c0df84b081f712bc91990af1f91038e08380d50052019c09f8a2b14220c4408380d50b6215740338029163a0dac36f8889048e23acaa586a90bc62ce48e180e3141a164429f84c71562206c58886bb08d203ea09fc13f020e00a412380d500ce2c741b38a2b262e089a09fc2f30053091c381810703ae03540338367048e04fc01485a50d4e4b9c3e08fe9009647cc1ab80de827f04fc06a8067213a06bca9e8b1101ae06060ec8054827f041c06a806702f6075c1b38a2b03020c7409f8a11213a0754588413f81aa0c740bd824700ce0ddc09f8e5d11c22ce20ebc10701aa019c1318a2b04da28440eb8d7302f509b6123870301aa019c1318a2b213a2c44123817b0b3605bc59c4263820e03540338889048e23ac59c8263213a0bd458883650d82075c0bd853f0b22178c3cc8a0c84c7091c47587030051096e03692048053041c06a806700522ce2126d14300a9090e3ac90a8847f0e8c4c08ff483af03540338703167903560838cd30e06041c1268a1102f62ca43858c1919521b94083817b049a28445948c19195216544b0917910a22a643ed85b91f9e12841be83510236333c21b81d701aa49bc1a7422791d62ce20edc37501b105ee083823f19a103ee03380e5167605ec07d87da82f7019c59d8115167a019c0bd8b1d24122ce444485af01ca1b7c30d8b35075a0c420bdd209167213a42dc877d167a163c120855d0dca076a07dc067215a261c91980d722462c72072c1070e3101de190805584da041c0bd80e500ce015413a80771346433c75487db15ba3f3ca5380fb15c901de083805504ea09b4072806702f60aec6b98851143e1f6c852876f0d42)) (q (ReplayFast.packedGroup 6 0x4b3401680210bba175c8b8855100c9008600c8041005a008404383f1010e000a010c0210076004400c92cd22fe169428485510b7e064c0a8821500be01542a091c88043010420a8da307ae16942e68fe90eae0d9c0108149049605f413f8c1904e500ee00c92cd0076044404380a5015645fc335859d022900ee016804100060fc200cd2cd008200b401d809f003200f481c83d51b4617242e585cd0c0a0584048950d02c204449d2822d0c1e3a041b38021126e0aac18b82fd0736129474e4091812223a402a94cb00aa0444089823b265a3fa42ba81672391024601b926503d2028474183670042059404840a19ac616ac2d085351fd20c2201ec03b013e028408885a500321a9c37b8fe90afa1b8c11d803d0ab224d2050c019229a46a43e0409194da0c5a01ec5a509d2358c86e918905e1006604f803b008200b400c83d722fe0c34372804107ae172c49a80910476044200cc03b0082006481c86b30c3d006604f91210dca1b8c2c386b50ee62284274840b083210546ab803b259a010400c811103ca02c40e984990ce630dc22487d70c4100663718041007a00648a6409fab6e45c4966854d005a175c2ee80658d4e159a01ec4490ec500ee016803b0bba40948e5854d0c124b344bc8566807740940208609258a472c96686a70a9a1bdc3718566805b00b401e8065013e09c401d81fb00ca00f404f82710c0e019401e80c1013f00b401e80650076027c0e3870301c6019410f86f7025a031a032c02d028200f40b69237005a027c01e80e303220094235846f08be355c0af865f000200a42c285831afa36041fb84de805b0194016809f01420e54ad640a1805a00f406e4065805a00f407180b504e10116377895c805b011401e802d2b5d0116016803d02421a7c032402d813e56b404f8037007a355c016846b02be00046c084c5005100b66ab81eb013e00f40718717005a1bb4225402d81c61bdc022802d005202845e19099008a0784304823d0306074a016c1eb007a027c01b802d08ca13141e1402d83d600f4016839307f6197428e4191813e56b20b1c04d069e058a0a0c6030d31049e1c280d38c56074a060c1cf052502862fe81fa813f00f404f8857013e0644050803d02810286069809f0322028406086a9024d034e04f80c7807a215a050c191007a031c04f80c101a6028409340d3813e00f40718143033e3fa41aa40a18cd2037204fc191013e02841238024814302840c8803d01a6011424b40a1832200f400680c10142091e73c8191807a019401e80e3032256bc69f873c832300f46a0409f813e064211ec465207108ce11386d6843f1aa433e41eb81c608f491b86f70d5207aa0ffc3230631073e071823d0ded06c60f081e5004905e617f84af0519038e01e86f501c601920b2c03705da12fc03381650649059e9c18312823700a408d84b70649052e27381ce82834b2406e4129884e08ca071c6f501ba169c964885681b7098c14e827c80f3038c033807905b609941ce80db013600a206dc0e300ce01e416d8265073a036ca4f946a81b7038c033807905b609941ce9179056a036c19781770d8e0684288853f0ea6052c16340db81c6019c03c826524560e7203cc0e300ce050415e8079073e036c253803681b701e41cf867301c6019c0a082bd094a449c09440798252133c03c91e50aea4d5a03cc129099e05042aa80792112036c8408feb0aea16042c38589087a110c337955f0c56417c02e86f3102e114c0bc83ab004e087c13181350689036e8448129099e050406d866b0de5036e06b8129099e0f942d580e300ce18ac02a81d9065e4d5c3358573058e54c40bf8177073a0ad41c580da8283421c094c0e300ce01e40b3839f03fe1594269839d049a091c12d859f086e4bbc15a838b24b204a43aa82c7104e0a840d841298282166492c81290e9a02bc2d4425b82ce0e7c0ff84d301c64f9403382bd073200a425b8f1721120f4c788424d82ce0e7c0ff8565073a134c01480e300ce0ca41c1824d057a12dc9f2839904fa3edc7dc908907a509360b3839f03fe15941ce86df01c6019c9778677056907fe0ff80e300ce42b4616824720020cbc428909d073907fe01b8029098a07fa0b3c0290956038c0338167006e217c15e91d70f7a07fe3fe80e482cf0c9c313805482974ea41cf40db8342275c3a68ff701b64fd41ff40e38506059c01b814b1632038c1ce909d079e1e4c2408e6700aa146c51a40e381c602cc1cf414b85060dc4871814b104d059e071839f0506154c1ce816716320dc447895c1146a1cb40b98fe300da0a020b3c0e3073e0a0c2a9839d09664274593923310461efc33984ad27620cec78b8029168a13545a8414b8f3a0932071c10d0506052c01b85ad0aca134c1ce95611ee615cc2aa80e30d8e01540b3832104fa12f451a416785060154190831b146a1d041b340e385060e747b980e31631052e1828b5102962c641f683df0739052e2aa9131168a12fc1e7872d0ffa1a04311814b02ee05fc51a839d240a0c1c0b3414b85060dd41e7879307461ff43e2855522622d1425f814b06ce087c18e909d146a0e7412d81fe879f42b44288c2d079d052e2aa9131168a107425f8b4f0d02188c61b86930d5a052a1efc28306ea0b9c4649001146a208c1be912d01ae0f6ea6b8054879f0e7484e8b26860b) (ReplayFast.packedGroup 6 0x54e1e280288297135c014414989a200a20a3c40b005105062048028825b101c0144127878e00a2092c62b0051046e2078028822b10840144111881a00a2082c41b005103ee20f802881eb1044014407d80fa00a203fc07f00510216042802881e70fa401440e787ce00a2072c5590051038e18a80671625037615680671449034e1e4826c81a30a540338b1e816b0a440338a2681670a1414c40a7942609d2050c2f700ce28ba04fc29b00ce21f2049c269051d024615280671101020e0d88104809f075c2de4009805a1b0a000c07900ce0004004804f04e6024c041806700020024027833901220aec050809d005a1b9418685a509d24b9c3e0854f0d4e462402580df1fd20ec41eb409d805a0dba041c00100121c6c03c802d0106019c0008009009e09cc0a380a504f21f6434980df01270d4c13a408380ce0004004804f04e6051c05282790a7e165404882bb014202d427c83bd0fb200a41da869307ca06940b58623089e210c6d4818d0795013e03380010012013c13a80a504f2020c68583ca809f028403c802d0012024400082bb0b5a019c19c86e5013e024c2d2804f06d1024e052800100f21b9404f80b5012615b4050829d065200b4033800904f2020c1e58ad10fba3fdc3a18547056e165404882bb05ce1c6c10783ff2b061a141c3835f071e02743c484d10eea0a5c778409f80f200b405280670012000413c808307962b443ee8ff70b8644ac890869317f61c6a049c0a1053a01e401680a500ce0024000827901060f2c56887db215a0ce435482df0dfa07cc04f408380f20294000800901061c6c03382791f9e1f6c856853f0b2a028401686a9089e30b4311827501a206940b5408396de0282000c0010a22144c1c58bae8003028404986c717ba05dc05380a500ce034c13f835d06a601e409e836f0106019c13f82e3028e16641a9813d00f20d7427e84fb0d2602cc16880df0712557c0008d5e81a70294086838b17ba06840528067005a1aa4069803711e647d40d1831081a7028404986a9089e188c01681c500ce02945ee8b6f05c605dc05386c918d60c44014811b071221443d787c5080a40ec91f40b380ce0b3413f409380f2029403380b307160ac40b491ef0eaa209c3a790ed066e028436381a1005a1bfc6168511027a034c13f829d01a21aa401c853305c200f40f9805502764b9c244809303164afc993931113d1034e25c80c7863e0152059d179014e01e401688510fb6398c3b780370d920ae2053c091014a2f74174409f86ca090a004c0a50142002484e829e801302cc0338079001202840f7813d185a208c40180c7013e0d44340867f0c46192c3548d630295027e063809f001201e405081ef027a30b4411880301660244174817f1fde059433f864b0006029c0008360818f027c033800900f202840f7813d185a208c401881f0e86069c059802d03aa024417480d701e603d42478493018e037415880d302ca170c9fb8431015e560c17140dd8d36246c26540d380ce002409e8c2d10461ccc05980370562489c02a40c780ce00a41a880e4813f019c0048079014207bc09e8c2d1046200c39980b3006e0244174824f018e035c04f800900ce519c7ec8310818f019c0048079014207bc09e8c2d1046200c059824f0d02188c04882e902fe000c6c586c72abe1aa407d8523186d02ce00480a101220ba40789123037204f403395a31046200c03c802d0d920c440bf86c7036600a40ef80e48123024423f867300063ba2048c0b30012019c0488357069a12bc052847f014219cc0638029021a00b406983a90c3614543b784830dba1b6c33f87db0d02193c3de91490a320f8432687ef0fe21e3c014862925a6019c17c92f106bd034e016800909ae11540648e3b11da0ed40dd916d0e35031e05980910012019c1ab834d095e165405285e525c60804acd87db0d7e1af43de925d086619fc34086250e221fd408680c1805a194a059c0a5014202cc84e813d00f2029403380a1016600b412081b70b5e0cdc19485150702568c14f8311103e0eb435480c91fee0b8c31a86908167019c05280b304f102d603381cd075102ae01484db006d01c603880ab1baa085c7a240ab842206aa035c06b0419028605280ab001202840339001104243cc1a487e503b206dc06b837c8157028405583a72002209486980b50ede0ea205ac067074e400441290d315a209b473180370b2a16cc0148339088a53f47e78378815748ac050c067014a0e941d780a104ee0c5402cc85100b1028603383a5075e09dc04882eb014201e401686c91fde00dc06b84c70e3d029638180788143028413b802900f2026c38183a48143019c03c8703075d027e0728028812312bc0738152810f00b41d9403da3961a9c81a91cb009a1824962944f007a40940f0802d05aa021c37b86c30c56128a043d025007a18240f080d2807b078430491cb009a4b14812854d007901460928036807b00b435386c30dad00868e590250a9a013430492c503c200b413086a70e061b0c09386d68033010400c80210c12472c96288eb086900ee128803b05923a12010c04100423ffc30287c1207100ee1288e928043006401088eb22e200ec2b985830ded00ee00c80210076064c172403b8032010401088eb07aa106403f8d57259a0cc402a8d570d8e4a0c02840218032))) (q (q (ReplayFast.packedGroup 6 0x206aa5802702aa02040ca40138d5200b40db81a31c561b8c0fa80130acd023e2ba91b2806705d40a2402b8056001a017c4631221008e000828c80333bf4011805500323ab410880a68047015400c8ead1b86087477e401980323b44021802f005a008c12288f51c0e3b4c047846f276d00be02180191da2354412f82611c0e3c5401980b11e2617f4a7280b51e2200bc1bf86111e2d02d61ee8248816300cc02a8efd0432029e75f93131e2d00ce021825f1c0e370c0198e4d1dfa029c789822300a9029e835830b1d7d023e7898dc302523c4200cc08f014e0f3400c8257008500660538ead011e00646e18e070066393402a821304423afc8358f128067035c08081228033029c04782711e2a381c7568033079a000c0898e4d01621d7c39494d1003201e2058c0a71d5a17c40478e0700660f340f882c91df9006622280191289029e05382530085029e047802d05823d5478a409780020a22047c04311fe3c5a02dc00106cd010e02a803581a2023c0538dbb1a8200d40a182930bfa010c47c80b100ba34fc282404380b6029c368804280b700d47734043814e36ec0478035028617f4774861106fe0414021870d056e02d475c8ec71dba3bac77082ef0c6617b47b386531cd61fcc16a873f24ea0afc76d4035806a39e40674035814e17dc6dd808f04ce00fc6ab8d3f006a016c095837f011a157402e861480b7023c69f80a704ce53946ab82b7007e06242fb81150236041407d8ee10206016c0448ee90c2218dc0e580c508923bac341853b0a96064c73540359bfe023c13380a70bee36ec04b80fb006a3b8a04bc0a706fe18447744035811e3b1c04b80a729ca010c0828ee1089a00d405d87270e4a1e943b283bb0b8217cc1158eeb05ae49d2047c08f1b76034605a8eb9042e3b72047c08f019f3b7405a8eb904223a92047c0b11a7e023a058c6d5014d023e05394e51aae00fc05a80b1011e033c84882d514a9033e053803f29ca17f46ab80b1011e02dc32f837f0baa184c30a88130326074c06c408f814e023c36788128163029c6ab8237007e17f407d81030162034409780ce81a3029ca72803f046e03ec08180b101a204d406cc6d105c103460538d570bfa033e28280a6816f053c0b88198816b029c05a8d3f1a82203205ac0a70c2e3a9476e821d265a36ea059c001030d02be7f48078814f3b9476e82231b76086475c805f26223ba204fc32b0682001a048c049029205b203ac183003200a2033c3ab0289001e00380a5027a0814033805500ea1a8426086270fbe308487694db032d019e052813d0122070c25780668123012404f80a70122029409e80af01ca029410280b7016605fc2d78f90815f16046a78499098e03c204fc205014a001c09e8373019d02462508067814a04f40038fc90fc2200c3f3879d0fb642b410280670122027c1ba86fd14ae02bc1d186d901a20c740d186a902f902be1ba86fd0a361b6c9bc86810cfe1afc2f4864d2195001e00380a50279001e00380b48127113c31184c70d021ff440390ad21a605ea003c001055216c405b80b3229e0854049800716de081a049c07900da08540fb84c70a7e16442da87df1842024c120810b01a1024e29f859103ee131c2da87e70e6a1f6c10a806d00fe021405788550552042406b80932962029a049c53f0b2207dc26385b50fc2200c0bb809302720d9406c817d0d021aa411e40af83ee14fc2c884c70b6a1f9c39a821500da02bc068410b8fce1cd4057c10b015e42e409d81cc842b16c410a80b2848315142fa83b70d26101411ec623089d051e409853b011a051a10fc04902921272067c0cf00a9001e5918067000d085605b820483ef000415480a5016e02cc0fb914e841f00b406481a683ef07dc103c2f302f907de0fb820580020aa20fbc0a503ed0806074836283ef072402a813d016e02cc0338b6f1646164413541ef81d2009a0b7c60503190516079853a816f04f40a28079027a019c0f78b23016e05bc05a40b7827a019c0f78b230b2214fc1029093027a019c0f78b23016e04ec0fb80b5040203240e6c7d9039a1a4c1da81aa83ef14fc0fb420180ce07bc591813d0b2214fc1008205a52a029a100c06703de2c8c068813b027a47540fdc1c90406470a0f5c5a511d607aa0f7c0790b4a0b9c46480b511d605f40f5c7c10d4e3f9421a9238828b019c0a240ff80921262046c0ff0119079e07f898a833f03fc0cf408981fe0222095c0ff22b9000e07f8002806f04ac01b4123824600da0a5c14b006d05260a4803680fb01f401b41c9839200da064c0c9006d077e26c803683b3133401b4117822e00da08ec11d006d043e0878036823f047c01b40ed81da00da077c0ef006d03c6078803681d303a401b40bf817e00da03dc07b006d0206040803681d703ac01b4113822600da0eac335040d074e0f281e6839f14bc30c41b183620d62032c54f00c9073629f83bc8087010cad741c78342097207cc68b01f107162ef87608377068428141b9808e08f20dbc02d040906ce01685c4835700b434841a783424fda06fc02d01bd02de01680b6834700b42e74039805a00e20d0c02d0b8502361f9808c833f0fcc270419187e60f4a0c6c3f307b1062e1f983d4805310ac0144183884600a20b6c425005105ae264802882cf104c0144165882a00a20afc3c10051) (ReplayFast.packedGroup 6 0x32402681e100620fd40d680e928f500c602182610052032402681e1006600c408f811312ae1dc2018c029008600dc0648261009e078402680330c120174aaa8031004e03b43b880512b0e063202ecd5700ba018602681d70665017602686090465013e29c804f022e255c00f81d0809f0784026801f060500ce00a82008063555416b915e8053000c021402180523c2c7388ecd1c063c3c018802080530e8419680fd0021009636b81410a75004e6ab804d0c12075c0f0802500c6004c0398165039201fc014814f032600cc26e81470876018423c402983c2004c039807f005213740b890c28053004c0398105005247741a14029802601cc0e4806302ca00a401b800705ae00cc21d81a708f22744130805d01310116200850f0809004e009802980e6056a009c0132aaa0652009c0290b1601cc01b81e1002614e40ba817109ba043402281670685004e0af810d0c1201340128d5703ae07840db81c5009e004a014c609009a00940f08085019211940fc802909b902160318609009a00940eb808502ea066caaa81a3021902166ab81e103f2009c21d858d01460654090955504c21bdc03c405182960144130895680e7182402691b10319018e2d3807880bb131c07040338c12013401280b700c500a6304804d004a355c0eb805d006603cc367802880c71824026802503c2009c0ba819d010a43040c64037806e010a02ec055009a18240c684c500e6370c2318062806f000c01b808b009a182402e846300fb052c0c68063a24201e202ec0c900ba048a030c5e7089100de02a8037022e00d201bc05d019201844ab8261006d018602e808b1aae01340eb81e108da018403183470a860a8c0f780da80c70324129803680c3355c026860903ae0784076806301de0dec129822f01760d6c1e8405d80aa017408f803480bb01f46ab804d0c120784046834f00ba0184060408d8192355c05a81e103ae0134045807d0b4602c4236808d0175030606481e112ae179c3b540b183b2447421b88e7069d01f6064808b1aae013430481d703c20634972814b00fa0d3c0b1808d0176431461c810c811b03240f0811304a60deca3d815c81171b9403c40218bda01e43198021088a030480f808a8003000421f408b80022402044c0010719020e0008f6080d3000419f406780020bfa02fc001169900ee0008892803b0004519401b80020a2a00bc001198100460008286801f000413d400580020d9c00785a7034200440028017037606cc8a381ed060240d402580270266019a00bc001000a0d9c00785a70342005c0d1814d0036033200bc001000a00b406594e106ce169c35386ed27c61ee40d4911d00cd0016000805506ce003c38185a7034200140d98045228e40d41c28673007605e418d8258800b003c0d0800527c640d406681a2800b00041b3800f034200b40028e8304aa1b441149487027d003e000802d001e005c00e836700aa017c129955512fa1b441df948716a5017e000808300d201541b3801d002e003c01687030da2019c0b5862700be09549ad408380020d9c00781d900cd01a6007800124aa0d9a033c6731e75017e2d381a1033e08e4900403f825e009a012c2030aa2063200ec017003a037c4e2903503550076000800f24720d9a00dd0352471005e00085a70342009400d808f122a005c007802d03fa538c81a845d04be0d9c02a86271f460b147c5401b8002005c012800f0b4e0684016955527c640d4380847b05f60d9c02a84370b2e189c368867302323a541618fa6802f0394012800f0b4e068400b80df0b2e16240414017800e05ac00781a1002e068c04786e30b4e06840128915005a07f481a85c908ba19b412f89e11ef9005e376816b0342004400b81590ce6192200bc6d1004a039c00b804d007e0e5a00bd3ad0049003e00e80e5001e1bb400e802d0036001400b806900ce09546a0845b292641b4065868d0c1e004415384dd01e60cd427881d500be17e41cb4069803600740a581a1000609c200bc01b000a003c376801d005a054c3028459025a1b3400b949303aa41b200bc001005a1a34002860f0b4e00442438069002e0cd497e81871b3d005e00085a70342022c00b40698b1a463c0da401b8162006c046800f0c0e00740b5814b0d1a00442bd84590872031407386cd0da219cc29d839700d2089401f80888163003c2d381a1010502362d381a10b02075c23d401b801e1bb400e816b005a006c0338d4108b619cc6c540678196030c00885850afe04dc97684dd0d8e019a00ec00f0b4e068400e8589026e406c19e8005010724549d6401d801e007437286e301f1007600786a7001e00740b08133142e0b6200ec00106ce007469682cb1a85007600786d1187219cc02a86271e35005e69d8366801f00042d381a1002206dc06f814d0566003c1b3801d01ca005c0fe8756803b00440db80df056604d42d381a1034615f4157906d1ac600b400e816b0d8e14ec088812d01ce073c0d581c70c16097c774401d8b4e06840a690dd002206dc06f82b3026a003c157906d1ac61c0c0168017010606340d5819f0191005e0008367001e007400b80df011a17f40f1408d80020d9c01680b10c1201540d580c9011a01cc3138df305a636da058c1a30dc6037c11d8004810b021405840bb8ce608a2058c07f004d029e0ba807b1fc5)) (q (ReplayFast.packedGroup 6 0xbc09d80550c4e01140368194804b00b41d3802500a9006e00d805a804b00941354043805207ea016c029002e07ec1d3802d0575005e0a4800e800301240528001003a2184050400180aa005c0e08001293e0042000c02900020ba402580430432086c31381c91b79012600580790052029400781490942000c973801700aa026c02f80338c4e3bbc3fe8807215a1ed437f851700910026019800880a323240044005801222f4002404b81ee0012024c7790009011e7fa80088087397c002403fa73a002201ed1d7000900be8ea8004805711440024027876e0012012c5930009008e1908008803f12dc002401b8696002200bc3730011003e002800f0052010c03c85ad0092039403a81250036044c07580ef021e024401e8023002e1b443678531003e0094025803e804701e401e800b0d55006e03c804901ca01d4320821e802f14a47fc40118ede0012007c4b700310026002802b0dbe029401185930012003c1c0805118210026002802b014a008c0168067005e01242d684bb0b2601e40348027002205cc023801b00a61b0493b853f002e169435392e71296049c0044047804e00440b9800500560294011802d00ce00bc02485ad097630b441290d30d8e252c9048016805f001401580a50046164c61a85b2805b00142c994b480570014052802300560164007402b805e029401380112a7a008406b8181075d009e03c8703004e003c6b98022804f001405280230976151c95187db215a40046168021075d001e0478018800b01ac002800700f201fc0158073001a00b4076802702a21f02013c007005a03c4052808b005601cc023802701ae0234041807d24121f6c3b683da805b001c023808d005601cc0b980a52a7a01042c4805d26aa00b202ec007008e00ac0398173008201e4475805d00b5011e003802b00e605cc052808300fe01e40108c2d104a434c023953d0b1200b40de836300f6453a016c08300fa020490485b3094200b2023c07f001a035c07680f100e242e460a815100f900ae05280830a8e01dc01940078056001c6b9808680670dd411f40078066021c039808d000e2a2403e400780f2001c47583b8806706fc043400d801a05cc019402d81fe022a002c07900560014031802d06e203540398061046a52fc1878081008e016a030cfe706960204475805a805b018c0ee808680570294041400580f200143818082800b023403c800500e600ac1b58a7900fa1a9c049402b80c6001c04287e1100601f4015813b0fb21a4c901844e8057001c03e802b03b6016a002c065014a01e4002802d0006023403092e700fa0154190806f010602f402d406181ca1aa461b80fb00c20152002c00503cd023e002932280eb001403a403d800a00f2046c00501c5022e0028312811300140d24087800a0ea2042c00504dd020e002832481030014a79407f800a0e4203ec00512fd01ce00282b880e300140ff406b800a025a032c01900c7001425f84c7014a0c92030c32100de36f2003c09d000d017619481ea80af14cc00340538652041a028c32902ad013e2a18006807300e4003404d86520222023c59b000d01069bd8006806f448c00340318dca001a017c1af000d004e14e8006800b00a4009802f005a001406480030d5206aa017c01303be043200ac0a70101004e00981a100f1004e03c820f000a1aa4047400b805a01e2001c015001602ac0b38165002601540018056804f0d9408382f506e60db413b4021a13a001a005c0550016000c009801502ca059c02b400b801600540b28167002602e402a400b80aa00540b3816501ea004c005802109d2340461b93ce8043002c00a814b02ca03d4009801f0096492ca1d85c923ce082a005c0150296004c3028fff004240e40dc800b001a009c69d86a900b5009e10682090ba617549df86b903d20b7411d4021802a052c7ff8026803f3a0c172805a802b00540528013003e011c017846309c601540018627022e0084002810c80430b943688e4f00420254704402f803e0104005801300aa189c0178715032217241068dc4805f029400a80278f82043200fc013002a34ec02d801f05c900867048eaf1e3239d41678082802b004c01784e3000600c4013801300960084017846503d208b411884e3002a076408f8055006e17ec993837f0c2201c201bc04b004211940f48015006200dc2e4818d00ca13a41bb89ed015100de02a9009041a3d32017c031004e012c01080a50026062c488915909d213fc2e481e7264616b405f802f04e100c602584610a02062a017c11f00aa189c0358dc4804f08e40258021015e004c0258021014a00bc0f3846503d2079411d86750b9619140c684e9033e447409894f5004e132c9d5402f80960084009802f08ca04744889315028500be02580210472004c0f481e50476172c2e985db010e01e2010c601005d007e357816e802740d4009803d00f1004e05280290192004c01b8d57009a18240eb81e10086098412980310042089c00f804f00c246f413e809e809f09f43628449013e10e408681b50361007e6ab804d0c12075c113804f02960634ac382d5013e007c2018052809f10ec0284021809a078401083ab0876013c056811700a3083c03c404f809a18242c5807d12ad008629c8527000e014c04f939b05ae0b5401082490dad00c602182530052) (q (ReplayFast.packedGroup 3 0x2c002800100f2016c063800325ce058400786f11cf5003e00580031e023b7477d802b023a3802006c4a1001e022a003c023007d00160c28001800e029400e80290002005c00280a08003001c00080d30052029400e86a10fb61ef401e80a101e242b46169001006e0372003c001014a01e4005800d000e0e9c00a86a10fb61ef4044803d0576003c00192e70e3602cc0198054802b003400383a70052005c00282ba800f00a40b9804101e2001c021400d805a0094014801b031e00340c780290029006e005807902e600a4003800f004e47c400192e70076005600a801a800f007c00340278d421f7c610801f004e) (ReplayFast.packedGroup 2 0x29402a80010046000c00085470011000e000800300a20e92001c0030042015402686df0002008c02340038006001402a800102d2001a002c3a7000630d4008400380f2002c006801900064b9c00780790016001436380310d52004c02b853100720b840f98055257e122401a847d009d003e014800d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32003 : (runProg 6 (evenMask 217) (s32003,get4 s32003 0) p32003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h62 h63 h64 h78 h80 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32003 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,Z4862,Z936,Z936⟩,⟨Z1860,(R Z5403 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2554 113),(R (R (R Z6922 u16 16) u80 80) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z178,(R Z4147 u78 78),Z178,Z178⟩,⟨(R (R u23 Z1174 23) u55 55),Z4993,(R (R u23 Z1174 23) u55 55),(R (R u23 Z1174 23) u55 55)⟩,⟨Z2000,Z5657,Z2000,Z2000⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),Z7191,(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z354,Z4428,Z354,Z354⟩,⟨Z1401,(R Z5118 u78 78),Z1401,Z1401⟩,⟨Z2199,Z5972,Z2199,Z2199⟩,⟨(R u63 (R (R Z3237 u47 47) u55 55) 63),(R (R (R Z7358 u16 16) u80 80) u92 92),(R u63 (R (R Z3237 u47 47) u55 55) 63),(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩⟩,⟨⟨(R u107 Z558 107),Z4628,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5242,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2322 109),(R Z6470 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3581,(R Z7585 u55 55),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R Z4906 u78 78),Z1005,Z1005⟩,⟨Z1883,Z5454,Z1883,Z1883⟩,⟨Z2626,(R Z6949 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z4194,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1284,Z5016,Z1284,Z1284⟩,⟨Z2049,(R Z5691 u62 62),Z2049,Z2049⟩,⟨Z2978,(R (R Z7293 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z400 u80 80),Z4475,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1430,(R Z5141 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2227 107),Z6074,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3352,(R Z7399 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u45 Z622 45),(R Z4751 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1626 30),Z5269,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2358 109),Z6630,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3632,(R (R Z7679 u24 24) u55 55),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,Z4927,Z1101,Z1101⟩,⟨(R u109 Z1936 109),(R Z5497 u62 62),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z4232,Z277,Z277⟩,⟨(R u30 Z1312 30),(R Z5062 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u56 Z2066 56),Z5732,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7315 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z472,Z4516,Z472,Z472⟩,⟨(R Z1513 u94 94),(R Z5166 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2244 43),(R (R (R Z6248 u16 16) u24 24) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3451,(R Z7448 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z724,(R Z4782 u62 62),Z724,Z724⟩,⟨Z1768,(R Z5317 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2491 49),(R (R Z6772 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1134,Z4954,Z1134,Z1134⟩,⟨Z1980,Z5610,Z1980,Z1980⟩,⟨Z2780,(R Z7149 u55 55),Z2780,Z2780⟩⟩,⟨⟨(R u23 Z310 23),Z4318,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5082 u78 78) u84 84),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2100 u120 120),(R Z5772 u62 62),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u109 Z3137 109),(R (R (R Z7336 u16 16) u24 24) u80 80),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z508 u78 78),Z4554,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z5202 u84 84),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2300 45),(R Z6312 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3496,(R Z7507 u24 24),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4832,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),(R Z5357 u84 84),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R (R Z6819 u24 24) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z983 u84 84) u87 87),Z4869,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1866,Z5432,Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4154 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z4997,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2021 u47 47) u55 55),Z5664,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R u49 Z2911 49),Z7200,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4442,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),(R Z5122 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2204,(R Z5992 u92 92),Z2204,Z2204⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7372 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4656,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u63 Z1591 63),Z5249,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2326 109),(R Z6480 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3601,(R Z7637 u24 24),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3976,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1057 23),(R Z4911 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1887,Z5459,Z1887,Z1887⟩,⟨(R Z2652 u60 60),Z6966,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z4206,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,Z5030,Z1293,Z1293⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,⟨(R u124 Z2985 124),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4488,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1466,(R Z5148 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z6094,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3378,(R Z7411 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R u45 Z634 45),(R Z4756 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5275 u62 62),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2381 u78 78),Z6658,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3639,(R (R Z7694 u55 55) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z4935 u62 62),Z1105,Z1105⟩,⟨Z1953,Z5590,Z1953,Z1953⟩,⟨Z2731,(R (R (R Z7058 u16 16) u80 80) u92 92),Z2731,Z2731⟩⟩,⟨⟨Z289,(R Z4247 u62 62),Z289,Z289⟩,⟨(R u30 Z1318 30),(R Z5066 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2076,(R Z5745 u62 62),Z2076,Z2076⟩,⟨(R u107 Z3041 107),(R (R Z7321 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z480,Z4529,Z480,Z480⟩,⟨(R Z1517 u94 94),(R Z5173 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2251 43),(R (R Z6262 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3458,Z7475,Z3458,Z3458⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4790 u84 84),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1772,(R Z5322 u84 84),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R (R Z6777 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4116 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u94 94),Z4958,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1984,(R Z5623 u62 62),Z1984,Z1984⟩,⟨(R Z2784 u120 120),(R (R Z7175 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z328,Z4328,Z328,Z328⟩,⟨Z1361,(R Z5090 u78 78),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3151 109),(R (R (R (R Z7340 u16 16) u24 24) u55 55) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u43 Z519 43),Z4562,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1575,Z5210,Z1575,Z1575⟩,⟨(R u45 Z2309 45),(R Z6340 u55 55),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3522,(R Z7523 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z883,Z4841,Z883,Z883⟩,⟨(R u107 Z1819 107),(R Z5364 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R (R Z6826 u24 24) u55 55),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z991,Z4878,Z991,Z991⟩,⟨Z1874,Z5437,Z1874,Z1874⟩,⟨(R u113 Z2602 113),Z6932,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4164 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1254,Z5004,Z1254,Z1254⟩,⟨Z2035,(R Z5670 u62 62),Z2035,Z2035⟩,⟨Z2942,(R Z7249 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z383,Z4451,Z383,Z383⟩,⟨Z1415,(R Z5129 u78 78),Z1415,Z1415⟩,⟨(R u43 Z2213 43),Z6034,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3322,(R (R Z7377 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z591 u16 16),(R Z4688 u62 62),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1604,Z5253,Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6518,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3613,(R (R Z7646 u24 24) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4000,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1078,(R Z4915 u78 78),Z1078,Z1078⟩,⟨(R u45 Z1892 45),Z5466,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z6980 u24 24),Z2681,Z2681⟩⟩,⟨⟨Z249,Z4212,Z249,Z249⟩,⟨Z1304,(R Z5040 u62 62),Z1304,Z1304⟩,⟨Z2058,Z5712,Z2058,Z2058⟩,⟨Z2989,(R (R Z7303 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),Z4496,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1474 30),(R Z5152 u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2236 107),(R Z6194 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3394,(R Z7428 u24 24),Z3394,Z3394⟩⟩,⟨⟨(R u109 Z663 109),(R Z4760 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5290 u62 62),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2435,Z6727,Z2435,Z2435⟩,⟨Z3653,(R (R Z7756 u55 55) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1115 30),(R Z4941 u84 84),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1962,(R Z5596 u62 62),Z1962,Z1962⟩,⟨(R u56 Z2750 56),(R (R Z7064 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4262 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1325 30),(R (R Z5073 u78 78) u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2082,Z5756,Z2082,Z2082⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7326 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z489,Z4533,Z489,Z489⟩,⟨(R u30 Z1524 30),(R (R Z5185 u62 62) u78 78),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2272 107),(R (R Z6272 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3464,(R Z7489 u24 24),Z3464,Z3464⟩⟩,⟨⟨(R Z773 u80 80),(R Z4794 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1777,(R Z5342 u84 84),Z1777,Z1777⟩,⟨(R u113 Z2510 113),(R Z6783 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3719⟩⟩,⟨⟨⟨Z159,(R (R Z4128 u78 78) u84 84),Z159,Z159⟩,⟨(R Z1147 u94 94),Z4979,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1989,Z5632,Z1989,Z1989⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7180 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z335,(R Z4362 u62 62),Z335,Z335⟩,⟨Z1369,(R Z5094 u78 78),Z1369,Z1369⟩,⟨Z2155,(R Z5809 u62 62),Z2155,Z2155⟩,⟨(R u128 Z3195 128),(R (R Z7347 u16 16) u80 80),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4570,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u63 Z1579 63),Z5216,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2313 109),Z6386,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3543,Z7553,Z3543,Z3543⟩⟩,⟨⟨Z908,Z4849,Z908,Z908⟩,⟨Z1833,(R Z5373 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6875 u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,(R Z4892 u62 62),Z998,Z998⟩,⟨Z1878,Z5444,Z1878,Z1878⟩,⟨(R u113 Z2613 113),Z6940,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4172 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1278,Z5012,Z1278,Z1278⟩,⟨Z2044,Z5682,Z2044,Z2044⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7255 u92 92),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z391,(R Z4464 u62 62),Z391,Z391⟩,⟨Z1421,(R (R Z5136 u62 62) u78 78),Z1421,Z1421⟩,⟨(R u43 Z2223 43),(R Z6054 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3328,(R (R Z7388 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4735 u84 84),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5262,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2336 45),(R Z6554 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3617,(R Z7669 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,Z4922,Z1093,Z1093⟩,⟨(R u109 Z1924 109),(R Z5479 u62 62),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),Z7023,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z268,Z4216,Z268,Z268⟩,⟨(R u30 Z1308 30),(R (R Z5057 u78 78) u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2062,(R Z5723 u62 62),Z2062,Z2062⟩,⟨Z2997,(R (R (R Z7308 u16 16) u24 24) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z455,(R Z4508 u62 62),Z455,Z455⟩,⟨Z1506,(R Z5159 u78 78),Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z6226,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3417,(R Z7432 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4766 u62 62) u78 78),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1749,(R Z5305 u62 62),Z1749,Z1749⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6766 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3672,(R Z7805 u55 55),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4084,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1127,(R Z4946 u84 84),Z1127,Z1127⟩,⟨Z1970,Z5603,Z1970,Z1970⟩,⟨Z2770,(R Z7110 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u23 Z303 23),(R Z4276 u84 84),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1343,(R (R Z5078 u78 78) u84 84),Z1343,Z1343⟩,⟨Z2090,Z5763,Z2090,Z2090⟩,⟨Z3105,(R (R Z7330 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z501,(R Z4545 u62 62),Z501,Z501⟩,⟨(R u30 Z1531 30),(R Z5197 u84 84),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6286 u16 16) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3489,(R (R Z7502 u24 24) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4811 u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R Z5353 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z6796 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩⟩,⟨⟨⟨Z165,(R Z4142 u78 78),Z165,Z165⟩,⟨(R u23 Z1165 23),Z4986,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1993,(R Z5645 u62 62),Z1993,Z1993⟩,⟨(R u56 Z2852 56),(R (R (R Z7185 u16 16) u55 55) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z348,Z4423,Z348,Z348⟩,⟨Z1385,(R (R Z5100 u62 62) u78 78),Z1385,Z1385⟩,⟨Z2176,(R Z5830 u62 62),Z2176,Z2176⟩,⟨(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R (R Z7354 u16 16) u80 80) u92 92),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1583 23),Z5236,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2317 109),(R (R Z6456 u24 24) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3572,(R Z7573 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R Z931 u84 84),(R Z4857 u62 62),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1850,(R (R Z5380 u62 62) u84 84),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 Z941 23),Z4863,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1862,(R (R Z5406 u62 62) u84 84),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z180,(R Z4148 u78 78),Z180,Z180⟩,⟨Z1241,Z4994,Z1241,Z1241⟩,⟨(R (R Z2017 u47 47) u55 55),Z5658,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨Z2893,(R Z7192 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z357,Z4430,Z357,Z357⟩,⟨(R Z1407 u92 92),(R Z5119 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2201,(R Z5982 u24 24),Z2201,Z2201⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R (R (R Z7359 u16 16) u55 55) u80 80) u92 92),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z559,Z4632,Z559,Z559⟩,⟨(R u63 Z1588 63),(R Z5245 u62 62),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2323 109),(R Z6474 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3582,(R Z7593 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,(R Z4908 u78 78),Z1009,Z1009⟩,⟨Z1884,Z5455,Z1884,Z1884⟩,⟨Z2628,Z6954,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z4196,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1286,(R Z5019 u62 62),Z1286,Z1286⟩,⟨Z2051,Z5693,Z2051,Z2051⟩,⟨Z2979,(R (R Z7294 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z401 u80 80),Z4476,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1434,(R Z5142 u78 78),Z1434,Z1434⟩,⟨(R u107 Z2228 107),Z6082,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3359,(R Z7401 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4752 u78 78) u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5270,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),Z6638,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3633,(R Z7680 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,Z4929,Z1102,Z1102⟩,⟨Z1939,(R Z5501 u62 62),Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z4236,Z283,Z283⟩,⟨(R u30 Z1313 30),(R Z5063 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2067,(R Z5736 u62 62),Z2067,Z2067⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7316 u16 16) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z475,Z4520,Z475,Z475⟩,⟨(R Z1514 u94 94),(R Z5167 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2246 43),(R (R (R Z6254 u16 16) u80 80) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3452,(R Z7449 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4786 u84 84),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1769,(R Z5318 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2496 49),(R (R Z6773 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4113 u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z4955,Z1137,Z1137⟩,⟨Z1981,Z5611,Z1981,Z1981⟩,⟨(R Z2781 u120 120),(R Z7160 u55 55),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u23 Z314 23),Z4322,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1358 u94 94),(R (R Z5083 u78 78) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2101 u120 120),Z5774,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u109 Z3139 109),(R (R (R Z7337 u16 16) u24 24) u80 80),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4556,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u30 Z1545 30) u62 62),(R Z5203 u84 84),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u45 Z2301 45),Z6328,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3498,(R (R Z7509 u24 24) u55 55),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4836 u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,(R Z5358 u84 84),Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R Z6821 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3843,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z4871,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1867,Z5433,Z1867,Z1867⟩,⟨Z2574,(R (R Z6928 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z189,(R Z4156 u78 78),Z189,Z189⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5000 u62 62),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R Z2022 u47 47) u55 55),Z5665,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R u113 Z2924 113),(R Z7215 u24 24),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4444,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),(R (R Z5125 u62 62) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2205,Z6008,Z2205,Z2205⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z7373 u16 16) u80 80),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4668 u62 62),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5250,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u109 Z2327 109),(R (R Z6482 u24 24) u55 55),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3602,(R Z7638 u24 24),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R Z4912 u78 78),Z1067,Z1067⟩,⟨Z1888,(R Z5462 u62 62),Z1888,Z1888⟩,⟨(R u124 Z2662 124),Z6967,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4208,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1296,(R Z5034 u62 62),Z1296,Z1296⟩,⟨(R u56 Z2055 56),Z5709,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u124 Z2986 124),(R (R Z7299 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4492,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u30 Z1467 30),(R Z5149 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2233 107),(R Z6122 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3380,(R Z7413 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u109 Z657 109),(R Z4757 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5280,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6694,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3641,(R Z7724 u55 55),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4069,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1112 30),(R Z4937 u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1955,Z5591,Z1955,Z1955⟩,⟨Z2734,(R (R Z7060 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z292,(R Z4248 u62 62),Z292,Z292⟩,⟨(R u30 Z1319 30),(R Z5067 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2077,Z5753,Z2077,Z2077⟩,⟨(R u107 Z3045 107),(R (R (R Z7322 u16 16) u80 80) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z484,Z4530,Z484,Z484⟩,⟨(R u30 Z1520 30),(R (R Z5176 u62 62) u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2269 107),(R (R Z6264 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3460,Z7479,Z3460,Z3460⟩⟩,⟨⟨(R Z750 u47 47),(R Z4791 u84 84),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1774,(R (R Z5325 u62 62) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6779,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4122 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1144,Z4960,Z1144,Z1144⟩,⟨Z1985,Z5626,Z1985,Z1985⟩,⟨(R Z2786 u120 120),(R (R (R Z7176 u16 16) u24 24) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z330,Z4330,Z330,Z330⟩,⟨Z1362,(R Z5091 u78 78),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5791,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3153 u127 127),(R (R (R Z7341 u16 16) u24 24) u80 80),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4564,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u63 Z1576 63),Z5212,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2310 45),(R Z6354 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3524,(R Z7527 u92 92),Z3524,Z3524⟩⟩,⟨⟨Z904,Z4843,Z904,Z904⟩,⟨(R u107 Z1827 107),(R Z5367 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z6843 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,(R Z4881 u62 62),Z992,Z992⟩,⟨Z1875,Z5438,Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z6933,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4166 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1255,Z5006,Z1255,Z1255⟩,⟨Z2038,Z5675,Z2038,Z2038⟩,⟨Z2946,(R Z7251 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z385,Z4452,Z385,Z385⟩,⟨Z1416,(R Z5130 u78 78),Z1416,Z1416⟩,⟨(R u43 Z2214 43),(R (R Z6038 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3323,(R (R Z7383 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z593,(R Z4702 u62 62),Z593,Z593⟩,⟨Z1610,(R Z5256 u62 62),Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6542 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3614,(R (R Z7647 u24 24) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4004,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1089 u87 87),(R Z4916 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1904 45),Z5467,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2688 49),(R Z6996 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z261,Z4213,Z261,Z261⟩,⟨Z1305,Z5042,Z1305,Z1305⟩,⟨(R u56 Z2059 56),(R Z5715 u62 62),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2990,(R (R (R Z7304 u16 16) u55 55) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R Z4505 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1475 30),(R (R Z5155 u62 62) u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2237 107),Z6202,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3395,(R Z7429 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R u109 Z664 109),(R Z4761 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5296 u62 62),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6757,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3654,(R (R Z7760 u55 55) u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4077,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1122,(R Z4942 u84 84),Z1122,Z1122⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R Z2759 u62 62),(R (R (R Z7065 u16 16) u55 55) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4270 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1326 30),(R (R Z5075 u78 78) u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2084,(R Z5759 u62 62),Z2084,Z2084⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7327 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z495,Z4534,Z495,Z495⟩,⟨(R u30 Z1525 30),(R Z5193 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2273 107),(R (R Z6274 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3465,(R Z7491 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4797 u62 62) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1778,(R Z5347 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z6789,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩⟩,⟨⟨⟨Z160,(R Z4130 u78 78),Z160,Z160⟩,⟨(R u23 Z1159 23),Z4980,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1990,(R Z5636 u62 62),Z1990,Z1990⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z7182 u16 16) u80 80),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z341,(R Z4364 u62 62),Z341,Z341⟩,⟨Z1371,(R Z5095 u78 78),Z1371,Z1371⟩,⟨Z2170,Z5818,Z2170,Z2170⟩,⟨(R u128 Z3196 128),(R (R Z7349 u16 16) u80 80),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4572,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u23 Z1580 23),Z5217,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2314 109),(R Z6404 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3553,(R Z7558 u55 55),Z3553,Z3553⟩⟩,⟨⟨Z926,Z4851,Z926,Z926⟩,⟨Z1837,(R Z5375 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z6876,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R Z4896 u62 62),Z999,Z999⟩,⟨Z1879,Z5448,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6941,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4182 u62 62) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1279,Z5013,Z1279,Z1279⟩,⟨Z2046,(R Z5685 u62 62),Z2046,Z2046⟩,⟨(R u124 Z2973 124),(R Z7269 u55 55),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z392,Z4472,Z392,Z392⟩,⟨Z1424,(R Z5138 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2224 43),(R Z6056 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3337,(R (R (R Z7389 u16 16) u55 55) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z615 u92 92),Z4740,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5263,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2338 45),(R Z6562 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3618,(R Z7674 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1094 u87 87),Z4924,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1925 109),(R Z5486 u62 62),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R Z7024 u55 55),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z4220,Z270,Z270⟩,⟨Z1309,(R Z5058 u78 78),Z1309,Z1309⟩,⟨(R u56 Z2063 56),Z5726,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2999,(R (R (R Z7310 u16 16) u80 80) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4513,Z459,Z459⟩,⟨Z1507,(R Z5160 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R (R Z6234 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3432,(R Z7441 u55 55),Z3432,Z3432⟩⟩,⟨⟨(R u30 Z688 30),(R Z4768 u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1754,(R Z5314 u84 84),Z1754,Z1754⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z6767 u16 16) u24 24) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3675,(R Z7809 u55 55),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R Z4947 u84 84),Z1128,Z1128⟩,⟨Z1973,(R Z5606 u62 62),Z1973,Z1973⟩,⟨Z2777,(R (R Z7115 u24 24) u55 55),Z2777,Z2777⟩⟩,⟨⟨(R u23 Z306 23),(R Z4296 u84 84),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1353,(R (R Z5079 u78 78) u84 84),Z1353,Z1353⟩,⟨Z2093,(R Z5766 u62 62),Z2093,Z2093⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R (R Z7332 u16 16) u24 24) u80 80),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z505,(R Z4546 u62 62),Z505,Z505⟩,⟨(R u30 Z1533 30),(R Z5198 u84 84),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2277 107),(R Z6302 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3491,(R Z7504 u24 24),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4826,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z5354 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6802,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩⟩,⟨⟨⟨Z172,(R Z4144 u78 78),Z172,Z172⟩,⟨(R (R (R u23 Z1170 23) u24 24) u55 55),(R Z4989 u62 62),(R (R (R u23 Z1170 23) u24 24) u55 55),(R (R (R u23 Z1170 23) u24 24) u55 55)⟩,⟨Z1994,Z5653,Z1994,Z1994⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R Z7186 u16 16) u80 80),(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z349 u87 87),Z4425,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1386,(R Z5115 u78 78),Z1386,Z1386⟩,⟨Z2177,(R Z5845 u62 62),Z2177,Z2177⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R (R Z7355 u16 16) u80 80) u92 92),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4601,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1584,Z5237,Z1584,Z1584⟩,⟨(R u109 Z2319 109),(R Z6462 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3575,(R Z7574 u24 24),Z3575,Z3575⟩⟩,⟨⟨(R Z932 u84 84),Z4859,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1853,(R (R Z5388 u62 62) u84 84),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R Z4866 u62 62),Z960,Z960⟩,⟨Z1863,(R (R Z5410 u62 62) u84 84),Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,(R Z4150 u78 78),Z182,Z182⟩,⟨(R (R Z1248 u84 84) u87 87),Z4995,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R Z2018 u47 47),(R Z5661 u62 62),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u49 Z2898 49),Z7196,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z366,Z4432,Z366,Z366⟩,⟨(R Z1408 u92 92),(R Z5120 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2202,(R Z5984 u24 24),Z2202,Z2202⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R (R Z7360 u16 16) u80 80) u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z565,(R Z4644 u62 62),Z565,Z565⟩,⟨(R u23 Z1589 23),Z5247,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2324 109),(R Z6476 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3585,(R (R Z7594 u55 55) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,(R Z4909 u78 78),Z1042,Z1042⟩,⟨Z1885,Z5456,Z1885,Z1885⟩,⟨(R u56 Z2640 56),(R Z6959 u24 24),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4201,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,Z5024,Z1287,Z1287⟩,⟨(R u56 Z2052 56),(R Z5696 u62 62),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u124 Z2983 124),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z402,Z4480,Z402,Z402⟩,⟨(R Z1435 u60 60),(R Z5143 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2229 107),Z6084,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3372,Z7407,Z3372,Z3372⟩⟩,⟨⟨(R u45 Z627 45),(R Z4753 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u128 Z1660 128),Z5271,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2361 109),(R Z6644 u55 55),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3635,(R (R Z7682 u24 24) u55 55),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4058 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1103 30),Z4931,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1943,Z5587,Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z285,(R Z4245 u62 62),Z285,Z285⟩,⟨(R u30 Z1314 30),(R Z5064 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u56 Z2068 56),Z5738,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R (R Z7317 u16 16) u55 55) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z477,Z4524,Z477,Z477⟩,⟨(R Z1515 u94 94),(R (R Z5170 u62 62) u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2247 43),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3454,(R (R Z7450 u55 55) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4787 u84 84),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1770,(R Z5319 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2499 49),(R (R Z6774 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4114 u62 62),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z4956,Z1140,Z1140⟩,⟨Z1982,Z5612,Z1982,Z1982⟩,⟨(R Z2782 u120 120),(R (R Z7173 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u23 Z317 23),Z4324,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z5086 u62 62) u78 78) u84 84),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2102,(R Z5777 u62 62),Z2102,Z2102⟩,⟨(R u109 Z3141 109),(R (R (R Z7338 u16 16) u24 24) u80 80),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4558,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,(R (R Z5206 u62 62) u84 84),Z1572,Z1572⟩,⟨(R u45 Z2307 45),Z6332,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3517,(R Z7512 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4838,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z5361 u62 62) u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z6824 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4874 u62 62),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1869,Z5434,Z1869,Z1869⟩,⟨Z2575,(R (R (R Z6929 u16 16) u55 55) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z190 u84 84),(R Z4158 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5002,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2025,Z5666,Z2025,Z2025⟩,⟨(R u113 Z2928 113),(R (R Z7235 u24 24) u55 55),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,Z4449,Z380,Z380⟩,⟨Z1412,(R Z5127 u78 78),Z1412,Z1412⟩,⟨Z2206,Z6012,Z2206,Z2206⟩,⟨Z3317,(R (R (R Z7374 u16 16) u55 55) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z588 u16 16),Z4676,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1599,Z5251,Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z6486 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3603,(R (R Z7640 u24 24) u55 55),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3980 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z4913 u78 78),Z1076,Z1076⟩,⟨Z1889,Z5464,Z1889,Z1889⟩,⟨(R u124 Z2668 124),(R Z6975 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z244,Z4209,Z244,Z244⟩,⟨Z1301,Z5036,Z1301,Z1301⟩,⟨Z2056,Z5710,Z2056,Z2056⟩,⟨(R u124 Z2987 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4493,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1468 30),(R Z5150 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2234 107),(R (R Z6170 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3392,Z7419,Z3392,Z3392⟩⟩,⟨⟨(R u109 Z659 109),(R Z4758 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5283 u62 62),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6716,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3642,(R (R Z7745 u55 55) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1113 30),(R Z4939 u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1956,Z5592,Z1956,Z1956⟩,⟨(R u56 Z2737 56),(R (R Z7062 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4254 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1320 30),(R Z5068 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2079,Z5754,Z2079,Z2079⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7324 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z485,Z4531,Z485,Z485⟩,⟨(R u30 Z1521 30),(R Z5178 u78 78),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2270 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3462,(R Z7480 u55 55),Z3462,Z3462⟩⟩,⟨⟨Z761,(R Z4792 u84 84),Z761,Z761⟩,⟨Z1775,(R Z5340 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6780,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,(R Z4124 u78 78),Z141,Z141⟩,⟨(R Z1145 u94 94),Z4961,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1986,Z5627,Z1986,Z1986⟩,⟨(R (R Z2834 u120 120) u127 127),(R (R Z7177 u16 16) u80 80),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z331,Z4332,Z331,Z331⟩,⟨Z1364,(R Z5092 u78 78),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5794 u62 62),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z3185 128),(R (R (R Z7343 u16 16) u80 80) u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4566,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u23 Z1577 23),Z5213,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2311 45),(R Z6356 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3536,(R (R Z7528 u55 55) u92 92),Z3536,Z3536⟩⟩,⟨⟨Z905,Z4844,Z905,Z905⟩,⟨(R u107 Z1828 107),(R Z5368 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R Z6844 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,(R Z4887 u62 62),Z993,Z993⟩,⟨Z1876,(R Z5441 u62 62),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z6934 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4168 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1275,Z5007,Z1275,Z1275⟩,⟨Z2041,(R Z5678 u62 62),Z2041,Z2041⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7252 u92 92),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z386,(R Z4461 u62 62),Z386,Z386⟩,⟨Z1418,(R Z5132 u78 78),Z1418,Z1418⟩,⟨(R u43 Z2216 43),(R (R Z6040 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3324,(R (R Z7384 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4704 u62 62),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1619 u87 87),Z5258,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2333 45),(R Z6548 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3615,(R (R (R Z7649 u24 24) u55 55) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4008,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1090 u87 87),(R (R Z4919 u62 62) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1913,Z5468,Z1913,Z1913⟩,⟨(R u49 Z2700 49),(R Z6997 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z262,Z4214,Z262,Z262⟩,⟨Z1306,(R Z5045 u62 62),Z1306,Z1306⟩,⟨Z2060,Z5719,Z2060,Z2060⟩,⟨Z2991,(R (R Z7305 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),(R Z4506 u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R Z5157 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2238 107),Z6218,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3399,(R Z7430 u24 24),Z3399,Z3399⟩⟩,⟨⟨(R Z665 u78 78),(R Z4762 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,Z5298,Z1731,Z1731⟩,⟨(R (R Z2457 u16 16) u47 47),Z6758,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3658,(R (R Z7763 u55 55) u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1124,(R Z4943 u84 84),Z1124,Z1124⟩,⟨Z1964,Z5600,Z1964,Z1964⟩,⟨Z2768,(R Z7092 u55 55),Z2768,Z2768⟩⟩,⟨⟨(R Z299 u78 78),(R Z4272 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1341,(R (R Z5076 u78 78) u84 84),Z1341,Z1341⟩,⟨Z2086,Z5761,Z2086,Z2086⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7328 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z499,Z4535,Z499,Z499⟩,⟨(R u30 Z1527 30),(R Z5195 u84 84),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6278 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3467,(R Z7498 u55 55),Z3467,Z3467⟩⟩,⟨⟨(R Z775 u80 80),Z4801,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1779,(R (R Z5350 u62 62) u84 84),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6790 u55 55),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩⟩,⟨⟨⟨Z161,(R Z4132 u78 78),Z161,Z161⟩,⟨(R u23 Z1160 23),Z4981,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1991,Z5638,Z1991,Z1991⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z7183 u16 16) u80 80),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z344,Z4421,Z344,Z344⟩,⟨Z1382,(R Z5096 u78 78),Z1382,Z1382⟩,⟨Z2173,Z5823,Z2173,Z2173⟩,⟨(R u128 Z3198 128),(R (R (R Z7350 u16 16) u55 55) u80 80),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4582 u62 62),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z5220 u62 62),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2315 109),(R Z6450 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3557,(R Z7571 u24 24),Z3557,Z3557⟩⟩,⟨⟨Z927,Z4853,Z927,Z927⟩,⟨Z1841,(R Z5376 u84 84),Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R (R Z6901 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R Z4904 u78 78),Z1003,Z1003⟩,⟨Z1880,Z5449,Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z6942,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4184 u62 62) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1281,Z5014,Z1281,Z1281⟩,⟨Z2047,Z5687,Z2047,Z2047⟩,⟨(R u124 Z2975 124),(R Z7280 u55 55),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z395,Z4473,Z395,Z395⟩,⟨Z1425,(R Z5139 u78 78),Z1425,Z1425⟩,⟨(R (R u43 Z2225 43) u47 47),Z6058,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3339,(R (R (R Z7392 u16 16) u55 55) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4741,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5266 u62 62),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),Z6608,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3619,(R (R Z7675 u24 24) u55 55),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z4925,Z1095,Z1095⟩,⟨(R u109 Z1930 109),(R Z5492 u62 62),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7027,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z272,Z4224,Z272,Z272⟩,⟨Z1310,(R Z5060 u78 78),Z1310,Z1310⟩,⟨Z2064,Z5727,Z2064,Z2064⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7312 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z466,Z4514,Z466,Z466⟩,⟨Z1509,(R (R Z5163 u62 62) u78 78),Z1509,Z1509⟩,⟨Z2242,(R (R Z6242 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3434,Z7442,Z3434,Z3434⟩⟩,⟨⟨(R u30 Z691 30),Z4774,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1755,(R Z5315 u84 84),Z1755,Z1755⟩,⟨(R u128 Z2475 128),(R (R (R Z6769 u16 16) u80 80) u92 92),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3680,Z7833,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R (R Z4950 u62 62) u84 84),Z1131,Z1131⟩,⟨Z1975,Z5608,Z1975,Z1975⟩,⟨Z2778,(R Z7125 u55 55),Z2778,Z2778⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4305 u62 62) u84 84),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5080 u78 78) u84 84),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2096 u120 120),Z5768,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R (R (R Z7333 u16 16) u24 24) u80 80) u92 92),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4547 u62 62),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 Z1536 30),(R Z5199 u84 84),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6304 u24 24),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3493,(R Z7505 u24 24),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4827,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R Z5355 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z6803 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩⟩,⟨⟨⟨Z174,(R Z4145 u78 78),Z174,Z174⟩,⟨(R (R (R u23 Z1172 23) u24 24) u55 55),Z4991,(R (R (R u23 Z1172 23) u24 24) u55 55),(R (R (R u23 Z1172 23) u24 24) u55 55)⟩,⟨Z1995,Z5654,Z1995,Z1995⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z7189,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),Z4426,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1398,(R Z5116 u78 78),Z1398,Z1398⟩,⟨Z2178,(R Z5855 u62 62),Z2178,Z2178⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R (R Z7356 u16 16) u80 80) u92 92),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4616 u62 62),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u63 Z1585 63),Z5239,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2320 109),(R Z6466 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3578,(R (R Z7575 u24 24) u55 55),Z3578,Z3578⟩⟩,⟨⟨(R Z933 u84 84),Z4860,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1858,(R Z5392 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,Z4868,Z982,Z982⟩,⟨Z1864,Z5431,Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,(R Z4152 u78 78),Z185,Z185⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z4996,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2020 u47 47) u55 55),Z5663,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R u49 Z2902 49),Z7198,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4434,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),(R Z5121 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2203,Z5986,Z2203,Z2203⟩,⟨(R u128 Z3306 128),(R (R Z7371 u16 16) u80 80),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z579,Z4652,Z579,Z579⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5248,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u109 Z2325 109),(R Z6478 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3598,(R Z7609 u55 55),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1044 23),(R Z4910 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1886,Z5458,Z1886,Z1886⟩,⟨(R u56 Z2647 56),(R Z6961 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4203,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,(R Z5027 u62 62),Z1292,Z1292⟩,⟨Z2053,(R Z5700 u62 62),Z2053,Z2053⟩,⟨(R u124 Z2984 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4484,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1439 u60 60),(R (R Z5146 u62 62) u78 78),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2230 107),Z6086,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3375,(R Z7408 u55 55),Z3375,Z3375⟩⟩,⟨⟨(R u45 Z628 45),(R Z4755 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5272,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u109 Z2363 109),Z6646,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3637,(R Z7692 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4060 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1104 30),Z4932,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1949,Z5588,Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R (R (R Z7056 u16 16) u24 24) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,(R Z4246 u62 62),Z286,Z286⟩,⟨Z1317,(R Z5065 u78 78),Z1317,Z1317⟩,⟨(R u56 Z2069 56),(R Z5741 u62 62),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R (R Z7320 u16 16) u24 24) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z478,Z4528,Z478,Z478⟩,⟨(R Z1516 u94 94),(R Z5172 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z6261 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3456,(R Z7451 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4788 u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1771,(R Z5321 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R (R Z6775 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4115 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u94 94),Z4957,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1983,(R Z5615 u62 62),Z1983,Z1983⟩,⟨(R Z2783 u120 120),(R (R Z7174 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u23 Z320 23),Z4326,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1360,(R Z5089 u78 78),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5781 u62 62),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3150 109),(R (R (R Z7339 u16 16) u24 24) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z512,Z4560,Z512,Z512⟩,⟨(R u23 Z1574 23),Z5209,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2308 45),Z6336,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3521,(R Z7519 u55 55),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4839,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R Z5363 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R Z6825 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u87 87),Z4876,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,Z5435,Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R (R Z6930 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4160 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5003,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2032,Z5667,Z2032,Z2032⟩,⟨(R u113 Z2937 113),Z7246,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z382,Z4450,Z382,Z382⟩,⟨Z1414,(R Z5128 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2212 43),Z6014,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3321,(R (R Z7375 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z590 u16 16),(R Z4686 u62 62),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1601,Z5252,Z1601,Z1601⟩,⟨Z2329,Z6506,Z2329,Z2329⟩,⟨Z3604,(R (R Z7644 u24 24) u92 92),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z4914 u78 78),Z1077,Z1077⟩,⟨Z1890,Z5465,Z1890,Z1890⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6978 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z1302,Z5037,Z1302,Z1302⟩,⟨(R u56 Z2057 56),Z5711,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u124 Z2988 124),(R (R Z7302 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4495,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1471 30),(R Z5151 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2235 107),(R Z6186 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3393,(R (R Z7424 u24 24) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R u109 Z660 109),(R Z4759 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5286,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6718,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3652,(R Z7755 u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,⟨Z1114,(R Z4940 u84 84),Z1114,Z1114⟩,⟨Z1959,Z5593,Z1959,Z1959⟩,⟨(R u56 Z2746 56),(R (R Z7063 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4256 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1324 30),(R (R Z5071 u62 62) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2080,Z5755,Z2080,Z2080⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7325 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z488,Z4532,Z488,Z488⟩,⟨(R u30 Z1522 30),(R (R Z5181 u62 62) u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6270 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3463,(R Z7483 u55 55),Z3463,Z3463⟩⟩,⟨⟨(R Z772 u80 80),(R Z4793 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1776,(R Z5341 u84 84),Z1776,Z1776⟩,⟨(R u113 Z2509 113),(R Z6781 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3716⟩⟩,⟨⟨⟨Z158,(R (R Z4126 u78 78) u84 84),Z158,Z158⟩,⟨(R Z1146 u94 94),(R Z4964 u62 62),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1988,(R Z5630 u62 62),Z1988,Z1988⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z7178 u16 16) u80 80) u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z333,Z4350,Z333,Z333⟩,⟨Z1365,(R Z5093 u78 78),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5797,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z3186 128),(R (R Z7345 u16 16) u80 80),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4568,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,Z5214,Z1578,Z1578⟩,⟨(R (R u45 Z2312 45) u47 47),Z6374,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3540,(R Z7543 u55 55),Z3540,Z3540⟩⟩,⟨⟨Z906,(R Z4847 u62 62),Z906,Z906⟩,⟨(R u107 Z1830 107),(R (R Z5371 u62 62) u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2528 49),(R (R Z6845 u55 55) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z4889,Z997,Z997⟩,⟨Z1877,Z5443,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z6936 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4170 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1276,(R Z5010 u62 62),Z1276,Z1276⟩,⟨Z2043,Z5681,Z2043,Z2043⟩,⟨(R Z2970 u60 60),(R (R Z7254 u55 55) u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z389,(R Z4463 u62 62),Z389,Z389⟩,⟨Z1419,(R Z5133 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2222 43),Z6046,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3325,(R (R (R Z7385 u16 16) u55 55) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z613 u80 80),(R Z4733 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5259,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z6552 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3616,(R (R Z7664 u24 24) u55 55),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),(R Z4921 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1918 109),(R Z5471 u62 62),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R Z7013 u55 55),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z4215,Z267,Z267⟩,⟨Z1307,(R Z5049 u62 62),Z1307,Z1307⟩,⟨(R u56 Z2061 56),Z5720,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2992,(R (R Z7307 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R Z4507 u62 62),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1505,(R Z5158 u78 78),Z1505,Z1505⟩,⟨(R u107 Z2239 107),(R Z6222 u55 55),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3412,(R (R Z7431 u24 24) u55 55),Z3412,Z3412⟩⟩,⟨⟨(R u30 Z677 30),(R Z4763 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1742,(R Z5301 u62 62),Z1742,Z1742⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6759,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3668,Z7797,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4080,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,(R Z4944 u84 84),Z1125,Z1125⟩,⟨Z1965,Z5602,Z1965,Z1965⟩,⟨Z2769,(R Z7104 u55 55),Z2769,Z2769⟩⟩,⟨⟨Z300,(R Z4274 u84 84),Z300,Z300⟩,⟨Z1342,(R (R Z5077 u78 78) u84 84),Z1342,Z1342⟩,⟨Z2088,Z5762,Z2088,Z2088⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R (R Z7329 u16 16) u55 55) u80 80),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z500,Z4536,Z500,Z500⟩,⟨(R u30 Z1530 30),(R Z5196 u84 84),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2275 107),(R (R (R Z6284 u16 16) u55 55) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3488,(R Z7501 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z776,Z4803,Z776,Z776⟩,⟨Z1780,(R Z5352 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6794 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3739⟩⟩,⟨⟨⟨Z164,(R Z4138 u78 78),Z164,Z164⟩,⟨(R u23 Z1162 23),Z4985,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1992,(R Z5641 u62 62),Z1992,Z1992⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7184 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z347 u87 87),Z4422,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1383,(R Z5097 u78 78),Z1383,Z1383⟩,⟨Z2175,(R Z5826 u62 62),Z2175,Z2175⟩,⟨(R Z3209 u94 94),(R (R Z7351 u16 16) u80 80),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4584 u62 62),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u63 Z1582 63),Z5235,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2316 109),(R (R Z6454 u24 24) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3559,(R Z7572 u24 24),Z3559,Z3559⟩⟩,⟨⟨(R Z930 u84 84),Z4854,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1849,(R Z5377 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z6905 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,(R (R Z4905 u78 78) u84 84),Z1004,Z1004⟩,⟨Z1882,(R Z5452 u62 62),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R Z6947 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4192 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,Z5015,Z1283,Z1283⟩,⟨Z2048,Z5688,Z2048,Z2048⟩,⟨(R u124 Z2976 124),(R Z7284 u55 55),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z398,Z4474,Z398,Z398⟩,⟨Z1427,(R Z5140 u78 78),Z1427,Z1427⟩,⟨(R u107 Z2226 107),(R Z6062 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,Z7398,Z3351,Z3351⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4749 u62 62),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1625,Z5268,Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R Z6620 u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3620,(R Z7678 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1100 30),Z4926,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u109 Z1931 109),Z5494,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z7031 u55 55),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z276,Z4228,Z276,Z276⟩,⟨Z1311,(R Z5061 u78 78),Z1311,Z1311⟩,⟨(R u56 Z2065 56),(R Z5730 u62 62),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7314 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z471,Z4515,Z471,Z471⟩,⟨Z1510,(R Z5165 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2243 43),(R (R (R Z6246 u16 16) u24 24) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3439,(R Z7447 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R Z693 u16 16),Z4778,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1756,(R Z5316 u84 84),Z1756,Z1756⟩,⟨(R Z2483 u80 80),(R (R Z6771 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3684,(R Z7846 u55 55),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1133,Z4953,Z1133,Z1133⟩,⟨Z1979,Z5609,Z1979,Z1979⟩,⟨Z2779,(R (R Z7134 u55 55) u92 92),Z2779,Z2779⟩⟩,⟨⟨Z309,(R (R Z4307 u62 62) u84 84),Z309,Z309⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5081 u78 78) u84 84),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R Z2099 u120 120),Z5769,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R (R Z7335 u16 16) u24 24) u80 80),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4548 u62 62),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5200 u84 84),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2299 45),(R Z6310 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3495,(R Z7506 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4828,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5356 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6806 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3760⟩⟩,⟨⟨⟨Z176,(R Z4146 u78 78),Z176,Z176⟩,⟨(R (R (R u23 Z1173 23) u24 24) u55 55),Z4992,(R (R (R u23 Z1173 23) u24 24) u55 55),(R (R (R u23 Z1173 23) u24 24) u55 55)⟩,⟨Z1996,Z5655,Z1996,Z1996⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R Z7190 u24 24),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z353,Z4427,Z353,Z353⟩,⟨Z1400,(R Z5117 u78 78),Z1400,Z1400⟩,⟨Z2196,(R (R Z5966 u16 16) u80 80),Z2196,Z2196⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R (R Z7357 u16 16) u80 80) u92 92),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4626,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u23 Z1586 23),Z5241,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2321 109),(R Z6468 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3579,(R Z7576 u24 24),Z3579,Z3579⟩⟩,⟨⟨Z934,Z4861,Z934,Z934⟩,⟨Z1859,(R (R Z5395 u62 62) u84 84),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R (R (R Z6920 u16 16) u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32003 ok32003)
