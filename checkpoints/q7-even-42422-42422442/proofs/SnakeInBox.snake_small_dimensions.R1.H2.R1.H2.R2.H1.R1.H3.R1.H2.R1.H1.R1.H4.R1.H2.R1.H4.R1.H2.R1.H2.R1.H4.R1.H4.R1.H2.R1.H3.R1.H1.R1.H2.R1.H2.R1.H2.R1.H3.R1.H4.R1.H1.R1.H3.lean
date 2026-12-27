import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s18115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918821193455861790) (lf 57349) (lf 57349)) (node (lf 1499191) (lf 747672307484426248) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 3178821)) (node (node (lf 5301985295) (lf 900814488306450476) (lf 5301985295) (lf 5301985295)) (node (lf 565315) (lf 129749619998732) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3359103)) (node (node (lf 88255274378863047984037892) (lf 139646433427502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100948774286038799349235726) (lf 8707718964792682594318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1990771) (lf 1008906383028650038)) (node (node (lf 26941055131661) (lf 954875276826345536) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777815) (lf 9002803834970951778346) (lf 1777815) (lf 1777815)) (lf 17114783935) (lf 123156242071648))) (node (node (node (lf 1089541) (lf 1144001175227400222) (lf 1089541) (lf 1089541)) (node (lf 12416630952) (lf 936823494652624904) (lf 12416630952) (lf 12416630952)) (lf 7315693637) (lf 3424597)) (node (node (lf 5436219401) (lf 918828890305691692) (lf 5436219401) (lf 5436219401)) (node (lf 7822338331541218279556) (lf 1098969576328445964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057823917) (lf 918841536971112478)) (node (node (lf 127005875314855) (lf 954863184882860086) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465225) (lf 936845484885409812) (lf 5436465225) (lf 5436465225)) (lf 134706416615636) (lf 102265521143866)) (node (node (lf 15906218149) (lf 123153356161088) (lf 15906218149) (lf 15906218149)) (node (lf 794713) (lf 8707664940288851722288) (lf 794713) (lf 794713)) (lf 3244301) (lf 774706000413687838))) (node (node (node (lf 2617319431) (lf 92363272077352) (lf 2617319431) (lf 2617319431)) (node (lf 1523884) (lf 8707655911099364409352) (lf 1523884) (lf 1523884)) (lf 7449927719) (lf 3309923)) (node (node (lf 12282159251) (lf 94566322470956) (lf 12282159251) (lf 12282159251)) (node (lf 99135754527527676485861384) (lf 1062946276330831884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507192090831) (lf 107213926809644)) (node (node (lf 97318121824421) (lf 7600959380553625829434) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353743) (lf 6567833613938326896676) (lf 132506252353743) (lf 132506252353743)) (lf 17114783927) (lf 13087211584)) (node (node (lf 35737416622125) (lf 9371873843126332932172) (lf 35737416622125) (lf 35737416622125)) (node (lf 2056395) (lf 936849889508851762) (lf 2056395) (lf 2056395)) (lf 3490079) (lf 1144001175226794014))) (node (node (node (lf 92368171745412) (lf 900814488306303020) (lf 92368171745412) (lf 92368171745412)) (node (lf 34638307647519) (lf 9003056017858387312648) (lf 34638307647519) (lf 34638307647519)) (lf 128108608430249) (lf 3375481)) (node (node (lf 10551960982613777399822) (lf 123151745286190) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8634004080183119200394) (lf 1062977062656868364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129454063665) (lf 116561319460910)) (node (node (lf 8560081976655523119240) (lf 1008908579166224442) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 118761551708356) (lf 8707628905994274553894) (lf 118761551708356) (lf 118761551708356)) (lf 16846315707) (lf 1008919579315667022)) (node (node (lf 16107577516) (lf 1080980466855444564) (lf 16107577516) (lf 16107577516)) (node (lf 1843297) (lf 9003083072441500418116) (lf 1843297) (lf 1843297)) (lf 3277107) (lf 927828389891932190)))) (node (node (node (node (lf 1106053) (lf 8855364983772758523934) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503578646) (lf 936823494652559368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1990891) (lf 3424585)) (node (node (lf 113259295359110) (lf 1008900880973955116) (lf 113259295359110) (lf 113259295359110)) (node (lf 1613893) (lf 801730896981164044) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 3473791)) (node (node (lf 1026915284316102818) (lf 837769594302578742) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912858267791) (lf 8781587005880947834894) (lf 114912858267791) (lf 114912858267791)) (lf 16443662515) (lf 107214598537270)) (node (node (lf 59926403964941) (lf 1144026463994478656) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023647) (lf 936849888971980842) (lf 2023647) (lf 2023647)) (lf 2081008) (lf 131954482577520))) (node (node (node (lf 4630585349) (lf 6862963506918730334248) (lf 4630585349) (lf 4630585349)) (node (lf 11584834533905444192282) (lf 6272640657369000624136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6778560549) (lf 3359067)) (node (node (lf 3422724115) (lf 927836089560449068) (lf 3422724115) (lf 3422724115)) (node (lf 5302198343) (lf 855777391849848844) (lf 5302198343) (lf 5302198343)) (lf 1080994218402152620) (lf 1008913529518686238)) (node (node (lf 8486322021408760414342) (lf 1080963974449463350) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750395977) (lf 104465953177620) (lf 53331750395977) (lf 53331750395977)) (lf 16443539668) (lf 112161125400640)) (node (node (lf 26941189349391) (lf 131949717749824) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101272277) (lf 1062950678941237296) (lf 15101272277) (lf 15101272277)) (lf 3490065) (lf 7822194193255813709854))) (node (node (node (lf 11208302727) (lf 8264961092519480180776) (lf 11208302727) (lf 11208302727)) (node (lf 35738356244511) (lf 882806691161735176) (lf 35738356244511) (lf 35738356244511)) (lf 16577781927) (lf 3342697)) (node (node (lf 153933104447496) (lf 1008906378532012078) (lf 153933104447496) (lf 153933104447496)) (node (lf 7969930299079227113608) (lf 104465953177612) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203773485263) (lf 954870334929666092)) (node (node (lf 128105521160359) (lf 9371846811632964010042) (lf 128105521160359) (lf 128105521160359)) (node (lf 132506252353737) (lf 828760198977306660) (lf 132506252353737) (lf 132506252353737)) (lf 1693419988264583256) (lf 139646432993344)) (node (node (lf 3288719401) (lf 9371954907919625748556) (lf 3288719401) (lf 3288719401)) (node (lf 8389402717) (lf 936856486981271620) (lf 8389402717) (lf 8389402717)) (lf 3227941) (lf 819742001921966110))) (node (node (node (lf 1138699) (lf 1080958476085477420) (lf 1138699) (lf 1138699)) (node (lf 105015911309471) (lf 792711602964119564) (lf 105015911309471) (lf 105015911309471)) (lf 132506789159081) (lf 3473785)) (node (node (lf 12819095695) (lf 954875276826345518) (lf 12819095695) (lf 12819095695)) (node (lf 100344827939109294114947140) (lf 7674584203072756809742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194349) (lf 8053612590)) (node (node (lf 32438747504683) (lf 9372026955618059157562) (lf 32438747504683) (lf 32438747504683)) (node (lf 974937) (lf 828760199111524390) (lf 974937) (lf 974937)) (lf 1711436586065756268) (lf 1008922877850550356)) (node (node (lf 7717969971) (lf 1144030862041382996) (lf 7717969971) (lf 7717969971)) (lf 1585320401457315920) (lf 3359035) (lf 86869740617758)))) (node (node (node (node (lf 1138823) (lf 8855392005370522796062) (lf 1138823) (lf 1138823)) (node (lf 7010591510958326464662) (lf 639585915219591176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990819) (lf 3490125)) (node (node (lf 3288457229) (lf 1144008871808335916) (lf 3288457229) (lf 3288457229)) (node (lf 97926681115943859833552900) (lf 1098968476816801804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722466349) (lf 819744752982736926)) (node (node (lf 1368103) (lf 1080963973643763766) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 101166075904020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2007157) (lf 918836589504331834)) (node (node (lf 59926403915789) (lf 113257751363648) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002143725928598) (lf 8707718980185845383210) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3195139) (lf 139651063988344))) (node (node (node (lf 2483200005) (lf 7822194198753371848744) (lf 2483200005) (lf 2483200005)) (node (lf 12819325107) (lf 6494019600652427411464) (lf 12819325107) (lf 12819325107)) (lf 15906676933) (lf 3408225)) (node (node (lf 5704425491) (lf 954857687324721196) (lf 5704425491) (lf 5704425491)) (node (lf 15503843527) (lf 1062942977795899404) (lf 15503843527) (lf 15503843527)) (lf 1080994217999302828) (lf 86869740380190)) (node (node (lf 22542605918217) (lf 927843783054721082) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223433) (lf 1062963868517138452) (lf 6510223433) (lf 6510223433)) (lf 8121147495) (lf 116561319460928)) (node (node (lf 61026184060967) (lf 9371864833728054919240) (lf 61026184060967) (lf 61026184060967)) (node (lf 761931) (lf 8707718983484380266544) (lf 761931) (lf 761931)) (lf 3424537) (lf 774706005648179230))) (node (node (node (lf 13355835527) (lf 954855485616947240) (lf 13355835527) (lf 13355835527)) (node (lf 69823350956087) (lf 1098979473275912200) (lf 69823350956087) (lf 69823350956087)) (lf 66528037642343) (lf 3309933)) (node (node (lf 153937533648904) (lf 1008908577555300398) (lf 153937533648904) (lf 153937533648904)) (node (lf 8560262142083443753096) (lf 129754720993292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1974385) (lf 100066497314862)) (node (node (lf 101716168319113) (lf 9371864826031473524794) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 1044936279626416164) (lf 1728707) (lf 1728707)) (lf 8523849851) (lf 109964250021960)) (node (node (lf 4362477613) (lf 1144026463994871884) (lf 4362477613) (lf 4362477613)) (node (lf 794719) (lf 1044949475108126800) (lf 794719) (lf 794719)) (lf 3227943) (lf 7527109338470707314718))) (node (node (node (lf 13624270987) (lf 819749694476828716) (lf 13624270987) (lf 13624270987)) (node (lf 105015844192414) (lf 1044913185854963724) (lf 105015844192414) (lf 105015844192414)) (lf 7449976939) (lf 3219847)) (node (node (lf 303139) (lf 1144027563506122798) (lf 303139) (lf 303139)) (node (lf 100344827939109294114897932) (lf 8707628892800135020558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175194289) (lf 13087244334)) (node (node (lf 90068884532267570048622626) (lf 918844280247222336) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 679959) (lf 9002893904764476096550) (lf 679959) (lf 679959)) (lf 2089087) (lf 116561319755860)) (node (node (lf 837769598262853778) (lf 139646433460344) (lf 837769598262853778) (lf 837769598262853778)) (lf 876645) (lf 3350935) (lf 7822320294045380313118)))) (node (node (node (node (lf 1204363) (lf 1080950780041494558) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 7674485120582419595272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852597349) (lf 3457359)) (node (node (lf 5436219407) (lf 900814491527741484) (lf 5436219407) (lf 5436219407)) (node (lf 125908377215173) (lf 882796790993436684) (lf 125908377215173) (lf 125908377215173)) (lf 110016382146554406048989228) (lf 89620801388574)) (node (node (lf 88859811084653856798556166) (lf 918834387863830582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 101166478606356) (lf 1712209) (lf 1712209)) (lf 8389599349) (lf 1008908582051905594)) (node (node (lf 130303739125925) (lf 1080980466318344256) (lf 130303739125925) (lf 130303739125925)) (node (lf 8120901717) (lf 8707908131370195288106) (lf 8120901717) (lf 8120901717)) (lf 3293443) (lf 6862945487022662680606))) (node (node (node (lf 13221568645) (lf 774711503206318120) (lf 13221568645) (lf 13221568645)) (node (lf 16845856939) (lf 8707628889501600137224) (lf 16845856939) (lf 16845856939)) (lf 15369543845) (lf 3539297)) (node (node (lf 253975) (lf 1008900882853265452) (lf 253975) (lf 253975)) (node (lf 57729796874249) (lf 855780690384781324) (lf 57729796874249) (lf 57729796874249)) (lf 62129856700463) (lf 1144021518340046878)) (node (node (lf 57727112241161) (lf 102262634971194) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573325) (lf 6567806592340562624548) (lf 123709085573325) (lf 123709085573325)) (lf 8523800631) (lf 131952334995520)) (node (node (lf 61026049810471) (lf 1080973869785677896) (lf 61026049810471) (lf 61026049810471)) (node (lf 614427) (lf 9002947953457562779696) (lf 614427) (lf 614427)) (lf 3359007) (lf 900806791724908574))) (node (node (node (lf 335881) (lf 900812292504485928) (lf 335881) (lf 335881)) (node (lf 34638576148511) (lf 8560226073697495678984) (lf 34638576148511) (lf 34638576148511)) (lf 108807751488355205487820840) (lf 3457393)) (node (node (lf 3959676955) (lf 109955995140142) (lf 3959676955) (lf 3959676955)) (node (lf 15772262603) (lf 1044949469739221004) (lf 15772262603) (lf 15772262603)) (lf 62129856913457) (lf 13086752814)) (node (node (lf 128105521225897) (lf 8855392020763685584954) (lf 128105521225897) (lf 128105521225897)) (node (lf 64327135043605) (lf 8707800041680603316260) (lf 64327135043605) (lf 64327135043605)) (lf 8523833403) (lf 112163273277516)) (node (node (lf 7583834161) (lf 1144027563506466894) (lf 7583834161) (lf 7583834161)) (node (lf 1843423) (lf 1099005864776204392) (lf 1843423) (lf 1843423)) (lf 3195179) (lf 837756400431480862))) (node (node (node (lf 9887797121270128132100) (lf 837764092986343468) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 21475369022) (lf 93461307097100) (lf 21475369022) (lf 21475369022)) (lf 16846266603) (lf 3441021)) (node (node (lf 1351843) (lf 123153356161070) (lf 1351843) (lf 1351843)) (node (lf 129756332400842) (lf 9002803819577788989454) (lf 129756332400842) (lf 129756332400842)) (lf 16175145169) (lf 107214598045750)) (node (node (lf 8633913990596238000266) (lf 109959216431168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 974871) (lf 7231916403891613597738) (lf 974871) (lf 974871)) (lf 14093884494345342271550) (lf 1144030866671910996)) (node (node (lf 3422855189) (lf 1098994320306765886) (lf 3422855189) (lf 3422855189)) (lf 1925349) (lf 3473729) (lf 9371846796239801221150))))) (node (node (node (node (node (lf 90119) (lf 918821193724297246) (lf 90119) (lf 90119)) (node (lf 34638307680295) (lf 765686706262343688) (lf 34638307680295) (lf 34638307680295)) (lf 1990887) (lf 3195205)) (node (node (lf 43433863667727) (lf 918828887084367916) (lf 43433863667727) (lf 43433863667727)) (node (lf 1614019) (lf 134148203380748) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 3383707)) (node (node (lf 125905692598437) (lf 139646433460270) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644900102929465358) (lf 9002866869972572291086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679219) (lf 1008913531129298998)) (node (node (lf 59926672416811) (lf 1080976068271767616) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728711) (lf 828760199379959850) (lf 1728711) (lf 1728711)) (lf 17114718399) (lf 123158389555296))) (node (node (node (lf 872488965) (lf 1144001175227432990) (lf 872488965) (lf 872488965)) (node (lf 1515688) (lf 1098953083653881864) (lf 1515688) (lf 1515688)) (lf 7315693605) (lf 3490133)) (node (node (lf 1225023080049508360) (lf 7822347323339725979692) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 8412634141899923931268) (lf 792726996127137804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057627309) (lf 927848736225869854)) (node (node (lf 819747502366670982) (lf 8855446061760190873654) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62128917192783) (lf 1062946276330831892) (lf 62128917192783) (lf 62128917192783)) (lf 16443654372) (lf 107214866972730)) (node (node (lf 1062946280693907620) (lf 123153624596544) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8120901705) (lf 9002812845468741419056) (lf 8120901705) (lf 8120901705)) (lf 3293453) (lf 774706001621647390))) (node (node (node (lf 2617368583) (lf 900812289283047464) (lf 2617368583) (lf 2617368583)) (node (lf 1564735) (lf 828760197098258440) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 3342691)) (node (node (lf 10671546503) (lf 1144008871808794668) (lf 10671546503) (lf 10671546503)) (node (lf 110514274869385) (lf 1098975073886666764) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735783) (lf 94568939257900)) (node (node (lf 101716168335525) (lf 8855337977568157040698) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085556937) (lf 828759099465662500) (lf 123709085556937) (lf 123709085556937)) (lf 16577781943) (lf 10939760704)) (node (node (lf 3288719405) (lf 8265096220299510841420) (lf 3288719405) (lf 3288719405)) (node (lf 137453853360330) (lf 1062950679075455026) (lf 137453853360330) (lf 137453853360330)) (lf 3522847) (lf 6863008537417445982238))) (node (node (node (lf 109960357789828) (lf 918828887084220460) (lf 109960357789828) (lf 109960357789828)) (node (lf 69823216672799) (lf 9003074032256896827400) (lf 69823216672799) (lf 69823216672799)) (lf 132506789388489) (lf 3408249)) (node (node (lf 10551960982613777367054) (lf 8053588014) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1679437) (lf 1099005860212703244) (lf 1679437) (lf 1679437)) (lf 13577312605488510992432) (lf 123156241842222)) (node (node (lf 8560118009301034123400) (lf 1008908579434659898) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134154915848402) (lf 828759099599880230) (lf 134154915848402) (lf 134154915848402)) (lf 16846250171) (lf 113262784872526)) (node (node (lf 131953275011240) (lf 1080980467123880020) (lf 131953275011240) (lf 131953275011240)) (node (lf 12986944728738600517712) (lf 9003074071839315427408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031) (lf 954849988058808350)))) (node (node (node (node (lf 1138821) (lf 927828392710619166) (lf 1138821) (lf 1138821)) (node (lf 105015777091763) (lf 1044909887320064008) (lf 105015777091763) (lf 105015777091763)) (lf 1925315) (lf 3457353)) (node (node (lf 113260302033034) (lf 1080958476085624876) (lf 113260302033034) (lf 113260302033034)) (node (lf 46734412161093) (lf 101166075904012) (lf 46734412161093) (lf 46734412161093)) (lf 68726792478797) (lf 3506559)) (node (node (lf 8412490009117514285188) (lf 9371783759039157452854) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113813078204559) (lf 9002947934765865107470) (lf 113813078204559) (lf 113813078204559)) (lf 16577880243) (lf 102265520652346)) (node (node (lf 26941055082509) (lf 954876376337989696) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023623) (lf 1044936280029069354) (lf 2023623) (lf 2023623)) (lf 2080992) (lf 10939760760))) (node (node (node (lf 1409392645) (lf 774711499179786280) (lf 1409392645) (lf 1409392645)) (node (lf 11585104751532957909034) (lf 6494001586253917896712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16443580645) (lf 3391835)) (node (node (lf 12013723795) (lf 8265096202707324796972) (lf 12013723795) (lf 12013723795)) (node (lf 13893181639) (lf 882798990016725004) (lf 13893181639) (lf 13893181639)) (lf 8855504637150434525356) (lf 1080971123556745246)) (node (node (lf 1035927981061849222) (lf 100063880609846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448841) (lf 114361557975060) (lf 5436448841) (lf 5436448841)) (lf 2023543) (lf 112163272884288)) (node (node (lf 61026184060971) (lf 8322482240) (lf 61026184060971) (lf 61026184060971)) (node (lf 14564368585) (lf 1071957878195994672) (lf 14564368585) (lf 14564368585)) (lf 3522833) (lf 8264916051025648255006))) (node (node (node (lf 13355786375) (lf 837761897721184296) (lf 13355786375) (lf 13355786375)) (node (lf 69823350956091) (lf 936849886690279432) (lf 69823350956091) (lf 69823350956091)) (lf 15503777959) (lf 3178861)) (node (node (lf 1261056275651919880) (lf 1080963973643681838) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8560226109437932765320) (lf 107764488110092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203773452495) (lf 107213927448620)) (node (node (lf 101716705222821) (lf 7600977394952135344186) (lf 101716705222821) (lf 101716705222821)) (node (lf 1080987069898653896) (lf 8707664933691781955620) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1693419988264484952) (lf 139651063988288)) (node (node (lf 4362477615) (lf 1080976068808933452) (lf 4362477615) (lf 4362477615)) (node (lf 6241820749) (lf 1044942878038360132) (lf 6241820749) (lf 6241820749)) (lf 3326245) (lf 9371765731446508404766))) (node (node (node (lf 2885787659) (lf 94566053429292) (lf 2885787659) (lf 2885787659)) (node (lf 140200551866551) (lf 101164599328780) (lf 140200551866551) (lf 140200551866551)) (lf 1080992019110461640) (lf 3506553)) (node (node (lf 999903581552427150) (lf 1080976068271767598) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 100344827885064449117683724) (lf 828753600431046670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507192107217) (lf 13087211566)) (node (node (lf 25841543503883) (lf 102262903865402) (lf 25841543503883) (lf 25841543503883)) (node (lf 729111) (lf 936849888703545382) (lf 729111) (lf 729111)) (lf 1711436586065756252) (lf 1080980471888609364)) (node (node (lf 92487031319406406267060242) (lf 123153624793184) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1843417) (lf 3391803) (lf 1144001175226941470)))) (node (node (node (node (lf 1204359) (lf 954849990474891294) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 6051171642093026263048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8929278100447367282850) (lf 3359055)) (node (node (lf 5435940877) (lf 7600959372857044434988) (lf 5435940877) (lf 5435940877)) (node (lf 117111747322053) (lf 765703198936973324) (lf 117111747322053) (lf 117111747322053)) (lf 68726792429645) (lf 878301993499017246)) (node (node (lf 30239724216359) (lf 100063611715638) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092566125297806) (lf 1062939679260966932) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121131123) (lf 918841538850160698)) (node (node (lf 11879686315) (lf 113258019799104) (lf 11879686315) (lf 11879686315)) (node (lf 1777753) (lf 8707746001783609655338) (lf 1777753) (lf 1777753)) (lf 3219847) (lf 139648916504700))) (node (node (node (lf 4630683653) (lf 8264916056523206393896) (lf 4630683653) (lf 4630683653)) (node (lf 12819325099) (lf 828755799051681800) (lf 12819325099) (lf 12819325099)) (lf 15906676901) (lf 3440993)) (node (node (lf 172037) (lf 9371900847131911159852) (lf 172037) (lf 172037)) (node (lf 1646665) (lf 1098971775351734284) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 89620801880094)) (node (node (lf 57727112241189) (lf 954865381221597242) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965257) (lf 1098992666072973332) (lf 7583965257) (lf 7583965257)) (lf 8121147447) (lf 123156241842240)) (node (node (lf 34637904994319) (lf 8855365006862502707272) (lf 34637904994319) (lf 34637904994319)) (node (lf 1007709) (lf 8707746005082144538672) (lf 1007709) (lf 1007709)) (lf 3473689) (lf 9371720695450234617886))) (node (node (node (lf 13356032135) (lf 1008898681950699560) (lf 13356032135) (lf 13356032135)) (node (lf 35738356146207) (lf 7674701293364533772296) (lf 35738356146207) (lf 35738356146207)) (lf 66528037642341) (lf 3342701)) (node (node (lf 153937533632520) (lf 1080966172666970158) (lf 153937533632520) (lf 153937533632520)) (node (lf 1663051) (lf 134152767569932) (lf 1663051) (lf 1663051)) (lf 62129856946281) (lf 107214597963822)) (node (node (lf 128105521160357) (lf 7822347331036307374138) (lf 128105521160357) (lf 128105521160357)) (node (lf 1990867) (lf 1062950678135930916) (lf 1990867) (lf 1990867)) (lf 8389615731) (lf 1144024269602144328)) (node (node (lf 7583703085) (lf 954876378753957966) (lf 7583703085) (lf 7583703085)) (node (lf 778319) (lf 1098992670636671056) (lf 778319) (lf 778319)) (lf 3260711) (lf 7822257243650597011486))) (node (node (node (lf 13624500363) (lf 8264961094718503436332) (lf 13624500363) (lf 13624500363)) (node (lf 139650796044446) (lf 1062927584632881164) (lf 139650796044446) (lf 139650796044446)) (lf 7315742763) (lf 3375485)) (node (node (lf 319523) (lf 1080980466318344238) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 828759097989267470) (lf 130305886871749) (lf 130305886871749)) (lf 16175177961) (lf 139648916504622)) (node (node (lf 90068884478223274941366282) (lf 927851479636181056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 778263) (lf 9003074048749571244070) (lf 778263) (lf 778263)) (lf 14093884496544902529118) (lf 116559172304980)) (node (node (lf 1089973376620322978) (lf 950373879711924232) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 876647) (lf 3375425) (lf 8855337962174994251806)))) (node (node (node (node (lf 1597579) (lf 1080950780309930014) (lf 1597579) (lf 1597579)) (node (lf 12416630952) (lf 8781289765007005958152) (lf 12416630952) (lf 12416630952)) (lf 7047258181) (lf 3539279)) (node (node (lf 3288440841) (lf 900814491796176940) (lf 3288440841) (lf 3288440841)) (node (lf 117111478853765) (lf 936839987327189004) (lf 117111478853765) (lf 117111478853765)) (lf 132507057873069) (lf 107212987432990)) (node (node (lf 88859811120682653817520134) (lf 9371864823832450269238) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412365) (lf 1062942977795899412) (lf 53331750412365) (lf 53331750412365)) (lf 8121131093) (lf 1008913531397734458)) (node (node (lf 15906218155) (lf 116556286296128) (lf 15906218155) (lf 15906218155)) (node (lf 729173) (lf 9003074050948594499626) (lf 729173) (lf 729173)) (lf 3350935) (lf 7822176178857304195102))) (node (node (node (lf 13221798021) (lf 9371720700947792756776) (lf 13221798021) (lf 13221798021)) (node (lf 105015911276715) (lf 9002776794681489833992) (lf 105015911276715) (lf 105015911276715)) (lf 9003074085041038983332) (lf 3162467)) (node (node (lf 450583) (lf 9371954890327439704108) (lf 450583) (lf 450583)) (node (lf 99135754527527676485877828) (lf 882802288551657484) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 69826438094895) (lf 107213658521640)) (node (node (lf 57727649128485) (lf 102262903406650) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595533) (lf 828755800930730020) (lf 132505178595533) (lf 132505178595533)) (lf 17114783987) (lf 131948912074816)) (node (node (lf 61026049810447) (lf 109959485259848) (lf 61026049810447) (lf 61026049810447)) (node (lf 1007643) (lf 8707908134668730171440) (lf 1007643) (lf 1007643)) (lf 3408159) (lf 1080950779504082974))) (node (node (node (lf 598025) (lf 1008898683561574440) (lf 598025) (lf 598025)) (node (lf 34638576082975) (lf 8707800026287440527368) (lf 34638576082975) (lf 34638576082975)) (lf 108807456308923179341512744) (lf 3482023)) (node (node (lf 1302559) (lf 112155286831150) (lf 1302559) (lf 1302559)) (node (lf 13758980235) (lf 1062963868517138444) (lf 13758980235) (lf 13758980235)) (lf 62129722695761) (lf 109964249595950)) (node (node (lf 128104984289417) (lf 954865383637680186) (lf 128104984289417) (lf 128104984289417)) (node (lf 102762974726248130400632900) (lf 9003074047650059616292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816755) (lf 1144026466477916236)) (node (node (lf 132503030833321) (lf 1144027563506499662) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827023) (lf 1099008063799459948) (lf 1827023) (lf 1827023)) (lf 3244331) (lf 9371783745845017919518))) (node (node (node (lf 1171471) (lf 8264979109117012951084) (lf 1171471) (lf 1171471)) (node (lf 175926223028272) (lf 96760244633612) (lf 175926223028272) (lf 175926223028272)) (lf 15906726091) (lf 3473789)) (node (node (lf 1368227) (lf 123153624596526) (lf 1368227) (lf 1368227)) (node (lf 129756131049668) (lf 936849887092932622) (lf 129756131049668) (lf 129756131049668)) (lf 16175145137) (lf 900827140072210486)) (node (node (lf 1053944578863022218) (lf 109959484866624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038938879508502) (lf 7674638261661448142890) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816759) (lf 1080987068958376032)) (node (node (lf 7852154917) (lf 1062963868517163088) (lf 7852154917) (lf 7852154917)) (lf 1990885) (lf 3506497) (lf 7600977379558972555294))))) (node (node (node (node (node (lf 548871) (lf 9371864810638310735902) (lf 548871) (lf 548871)) (node (lf 11437260579116744491030) (lf 792708304429219848) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1892547) (lf 3227973)) (node (node (lf 86871016292486) (lf 927836086473326636) (lf 86871016292486) (lf 86871016292486)) (node (lf 1630403) (lf 765702099425329164) (lf 1630403) (lf 1630403)) (lf 16846250155) (lf 3408255)) (node (node (lf 125905424130181) (lf 837769590544482358) (lf 125905424130181) (lf 125905424130181)) (node (lf 100949364644900102929432590) (lf 8560226076996030562318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577896691) (lf 107214598504502)) (node (node (lf 24741897609229) (lf 112158239719488) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023635) (lf 8707664936990316838954) (lf 2023635) (lf 2023635)) (lf 9408965512754617893054) (lf 1144037463741677664))) (node (node (node (lf 1409359877) (lf 774711497971826728) (lf 1409359877) (lf 1409359877)) (node (lf 1531963) (lf 828752500516749320) (lf 1531963) (lf 1531963)) (lf 7852564549) (lf 3539285)) (node (node (lf 1225023082331226124) (lf 8265069181109560524844) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 8412670172895966150788) (lf 801734195516096524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307497500845) (lf 954870333990141982)) (node (node (lf 1035927981128999074) (lf 1008906380142968886) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6510223439) (lf 1098975073886666772) (lf 6510223439) (lf 6510223439)) (lf 16443654356) (lf 1144016570873266234)) (node (node (lf 26941189349415) (lf 1144037459110920256) (lf 26941189349415) (lf 26941189349415)) (node (lf 729161) (lf 936849889374634032) (lf 729161) (lf 729161)) (lf 3326221) (lf 7527046288075924013086))) (node (node (node (lf 9597689991) (lf 92367030173736) (lf 9597689991) (lf 9597689991)) (node (lf 35738356244535) (lf 7674647250169005228040) (lf 35738356244535) (lf 35738356244535)) (lf 15638257831) (lf 3178857)) (node (node (lf 12282224791) (lf 1144008871808827436) (lf 12282224791) (lf 12282224791)) (node (lf 128106595131529) (lf 101167015542796) (lf 128106595131529) (lf 128106595131529)) (lf 132507192058063) (lf 107213926957100)) (node (node (lf 128104447402149) (lf 900822188109135930) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178579145) (lf 8707655926492527198244) (lf 132505178579145) (lf 132505178579145)) (lf 13872496543863466164312) (lf 13087244352)) (node (node (lf 62125695688749) (lf 954875279510765644) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510321749) (lf 1098979476094484530) (lf 6510321749) (lf 6510321749)) (lf 3178789) (lf 7527091324072197799966))) (node (node (node (lf 900812293645844612) (lf 954857684640055340) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 69823216607263) (lf 738668406630367244) (lf 69823216607263) (lf 69823216607263)) (lf 132506789388457) (lf 3424633)) (node (node (lf 86441664369572064459407374) (lf 8322023470) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 59928820162573) (lf 1099008059235991564) (lf 59928820162573) (lf 59928820162573)) (lf 13577312605488510795824) (lf 123158389325870)) (node (node (lf 8560118009301034107016) (lf 1080966173204283450) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 134154714497220) (lf 7674638259462424887334) (lf 134154714497220) (lf 134154714497220)) (lf 1144052310303654074) (lf 113262784905294)) (node (node (lf 3959873587) (lf 116556555026516) (lf 3959873587) (lf 3959873587)) (node (lf 12986944728738600517712) (lf 9003074085033454960744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408183) (lf 1080950779504230430)))) (node (node (node (node (lf 1204357) (lf 927828392979054622) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 1062924286097981448) (lf 101717107957927) (lf 101717107957927)) (lf 1925283) (lf 3490121)) (node (node (lf 113260302033030) (lf 94566053576748) (lf 113260302033030) (lf 113260302033030)) (node (lf 97926681079912863791333380) (lf 936838887815544844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727060930637) (lf 89620801241118)) (node (node (lf 1026913085091496068) (lf 918834384642506806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405532717199) (lf 765702099425329172) (lf 131405532717199) (lf 131405532717199)) (lf 16846315699) (lf 107214866481210)) (node (node (lf 59926672416805) (lf 1008919572671742016) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630359) (lf 1062950678538584106) (lf 1630359) (lf 1630359)) (lf 1966304) (lf 13087244408))) (node (node (node (lf 2483134469) (lf 7527046293573482151976) (lf 2483134469) (lf 2483134469)) (node (lf 11585104751532957909018) (lf 7010510420318724866056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638241445) (lf 3318163)) (node (node (lf 115460667523219) (lf 8855392013067104190508) (lf 115460667523219) (lf 115460667523219)) (node (lf 15503794375) (lf 936842186350477324) (lf 15503794375) (lf 15503794375)) (lf 1080994218401956012) (lf 89620801847326)) (node (node (lf 1384489) (lf 900822184887844922) (lf 1384489) (lf 1384489)) (node (lf 6510223437) (lf 129754720993300) (lf 6510223437) (lf 6510223437)) (lf 8121147507) (lf 113262784528448)) (node (node (lf 34637904994343) (lf 139646433427520) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101272265) (lf 1098979475960266800) (lf 15101272265) (lf 15101272265)) (lf 3375385) (lf 8855211861385427648542))) (node (node (node (lf 10134610055) (lf 918826688061112360) (lf 10134610055) (lf 10134610055)) (node (lf 35738356211759) (lf 1044936277747367944) (lf 35738356211759) (lf 35738356211759)) (lf 9076870068535266164902) (lf 3195245)) (node (node (lf 153937533648916) (lf 1144014369366392878) (lf 153937533648916) (lf 153937533648916)) (node (lf 8560262138234951729288) (lf 114361557975052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1144046262788374758) (lf 1144008874291871788)) (node (node (lf 97318121808009) (lf 8855355991966666555450) (lf 97318121808009) (lf 97318121808009)) (node (lf 696403) (lf 855785095276511268) (lf 696403) (lf 696403)) (lf 1693419988130267224) (lf 1008916280780783688)) (node (node (lf 62126769446959) (lf 1080976069077368908) (lf 62126769446959) (lf 62126769446959)) (node (lf 8389369941) (lf 1062957276547874884) (lf 8389369941) (lf 8389369941)) (lf 3162407) (lf 837756396404949022))) (node (node (node (lf 2885804043) (lf 94566321864748) (lf 2885804043) (lf 2885804043)) (node (lf 140200551866527) (lf 855761998686830604) (lf 140200551866527) (lf 140200551866527)) (lf 1080992019110461608) (lf 3539321)) (node (node (lf 1843359) (lf 112158508154926) (lf 1843359) (lf 1843359)) (node (lf 100344827939109294114947084) (lf 828755799454334990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175194345) (lf 10939760686)) (node (node (lf 58827026571307) (lf 1144016568390189114) (lf 58827026571307) (lf 58827026571307)) (node (lf 680007) (lf 1044936279760633894) (lf 680007) (lf 680007)) (lf 1711436586065690716) (lf 116556286296099)) (node (node (lf 133603213631667) (lf 1144037459111149664) (lf 133603213631667) (lf 133603213631667)) (lf 1843409) (lf 3440955) (lf 7527172388865490616350)))) (node (node (node (node (lf 1335431) (lf 954849990743326750) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651925142) (lf 6567680476157833232392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 3408207)) (node (node (lf 3288457225) (lf 8265042159511796252716) (lf 3288457225) (lf 3288457225)) (node (lf 125907840344261) (lf 792724797103849484) (lf 125907840344261) (lf 125907840344261)) (lf 68726792233005) (lf 837759151492251678)) (node (node (lf 88858040197222780681601030) (lf 100063880151094) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092566125265038) (lf 101166210138132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389566579) (lf 927848738104918074)) (node (node (lf 130304007577771) (lf 1144027563506122816) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510288981) (lf 9002893906963499352106) (lf 6510288981) (lf 6510288981)) (lf 3252619) (lf 139651063988348))) (node (node (node (lf 4630814725) (lf 8855211866882985787432) (lf 4630814725) (lf 4630814725)) (node (lf 16845889723) (lf 7010528434717234380808) (lf 16845889723) (lf 16845889723)) (lf 16443547845) (lf 3490145)) (node (node (lf 696341) (lf 8855446056262632734764) (lf 696341) (lf 696341)) (node (lf 57729796874309) (lf 801737494051029004) (lf 57729796874309) (lf 57729796874309)) (lf 62129856929871) (lf 86869740642334)) (node (node (lf 26940786663433) (lf 1008908577555349562) (lf 26940786663433) (lf 26940786663433)) (node (lf 7584096337) (lf 828753601907441700) (lf 7584096337) (lf 7584096337)) (lf 8523800691) (lf 123158389325888)) (node (node (lf 34637770743847) (lf 927851482454802504) (lf 34637770743847) (lf 34637770743847)) (node (lf 761883) (lf 9002893910262034235440) (lf 761883) (lf 761883)) (lf 3490073) (lf 837756396002197534))) (node (node (node (lf 1122313) (lf 92367030321192) (lf 1122313) (lf 1122313)) (node (lf 69823350956079) (lf 7674728314962298044424) (lf 69823350956079) (lf 69823350956079)) (lf 66528037642313) (lf 3342703)) (node (node (lf 2080595987) (lf 102262903357486) (lf 2080595987) (lf 2080595987)) (node (lf 5302231115) (lf 1062953972912341004) (lf 5302231115) (lf 5302231115)) (lf 62129856946225) (lf 102265520603182)) (node (node (lf 128104447385737) (lf 8855364999165921312826) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728659) (lf 1071957877390688292) (lf 1728659) (lf 1728659)) (lf 8389615723) (lf 1008918479804039244)) (node (node (lf 4362477609) (lf 1008919574550937678) (lf 4362477609) (lf 4362477609)) (node (lf 1040479) (lf 1062977067757174888) (lf 1040479) (lf 1040479)) (lf 3326247) (lf 8855274911780210950174))) (node (node (node (lf 5167489035) (lf 819749698503360556) (lf 5167489035) (lf 5167489035)) (node (lf 139650796011678) (lf 1071934784021839884) (lf 139650796011678) (lf 139650796011678)) (lf 7449960491) (lf 3391869)) (node (node (lf 352291) (lf 116556554731566) (lf 352291) (lf 352291)) (node (lf 1062963875027697860) (lf 7674638246268285353998) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175177937) (lf 139651063988270)) (node (node (lf 90068884532266470469812234) (lf 954873077803057216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 974919) (lf 6567833617236861780010) (lf 974919) (lf 974919)) (lf 14093884496544902398014) (lf 116561319788628)) (node (node (lf 1089971177395601554) (lf 1004417075240370184) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 106994141370981130044981282) (lf 3408193) (lf 900806794946347038)))) (node (node (node (node (lf 1597587) (lf 9372026940224896368670) (lf 1597587) (lf 1597587)) (node (lf 12416630952) (lf 792708304429285384) (lf 12416630952) (lf 12416630952)) (lf 7047258149) (lf 3375445)) (node (node (lf 5435924489) (lf 8855355984270085161004) (lf 5435924489) (lf 5435924489)) (node (lf 125908377247941) (lf 1044926379994693644) (lf 125908377247941) (lf 125908377247941)) (lf 130307900154029) (lf 900827138461597726)) (node (node (lf 88859811120685952352403462) (lf 927841587118587958) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465229) (lf 801737494051029012) (lf 5436465229) (lf 5436465229)) (lf 8389566565) (lf 1080971125435793466)) (node (node (lf 11879686309) (lf 116556554731584) (lf 11879686309) (lf 11879686309)) (node (lf 6510288969) (lf 9003083058147849257002) (lf 6510288969) (lf 6510288969)) (lf 3547567) (lf 8264898036627138740254))) (node (node (node (lf 1105927) (lf 819747494782418984) (lf 1105927) (lf 1105927)) (node (lf 1126004372998078634) (lf 7010555456314998652936) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7449944167) (lf 3195235)) (node (node (lf 3691241495) (lf 1080958476622889004) (lf 3691241495) (lf 3691241495)) (node (lf 99135164195684672269221896) (lf 936845484885409804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 110621361578709332567834670) (lf 94561087356963)) (node (node (lf 57727112224777) (lf 1144016568389730362) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573321) (lf 8707628904894762926116) (lf 123709085573321) (lf 123709085573321)) (lf 16577880247) (lf 131954482479168)) (node (node (lf 61027123585063) (lf 1144024264971583560) (lf 61027123585063) (lf 61027123585063)) (node (lf 104576584825608356753915930) (lf 9003074054247129382960) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440927) (lf 86869472034846))) (node (node (node (lf 110512261111943) (lf 1144006672785571880) (lf 110512261111943) (lf 110512261111943)) (node (lf 69823216705583) (lf 8781587002582412951560) (lf 69823216705583) (lf 69823216705583)) (lf 108807751456828358694338600) (lf 3506545)) (node (node (lf 10551960965571011592206) (lf 113254932676654) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15772278987) (lf 1071971067906097164) (lf 15772278987) (lf 15772278987)) (lf 62129722695729) (lf 112163272884270)) (node (node (lf 128105521160329) (lf 954865383906115642) (lf 128105521160329) (lf 128105521160329)) (node (lf 102762974726248130400632852) (lf 6494019617145101828134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747) (lf 1144026468625399884)) (node (node (lf 11879678120) (lf 1008922872817385556) (lf 11879678120) (lf 11879678120)) (node (lf 2089183) (lf 1099009163311087726) (lf 2089183) (lf 2089183)) (lf 3326251) (lf 900806791725056030))) (node (node (node (lf 3154370575) (lf 837764097012875308) (lf 3154370575) (lf 3154370575)) (node (lf 175926223028272) (lf 12348194828) (lf 175926223028272) (lf 175926223028272)) (lf 15906726059) (lf 3506557)) (node (node (lf 1400995) (lf 131949717749806) (lf 1400995) (lf 1400995)) (node (lf 129756332400836) (lf 1098979473678565390) (lf 129756332400836) (lf 129756332400836)) (lf 16174948529) (lf 918841538581725238)) (node (node (lf 1417261) (lf 1144024264971190336) (lf 1417261) (lf 1417261)) (node (lf 1777863) (lf 8560081977201117233194) (lf 1777863) (lf 1777863)) (lf 17114816751) (lf 123156242038880)) (node (node (lf 7852154901) (lf 1062965524495695952) (lf 7852154901) (lf 7852154901)) (lf 1876163) (lf 3522881) (lf 7822338308443889827870))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822347315643144585246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11437512784544503578662) (lf 101164196659208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892515) (lf 3408201)) (node (node (lf 927828394254614662) (lf 954857684640202796) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1663171) (lf 792723697592205324) (lf 1663171) (lf 1663171)) (lf 15772246187) (lf 3441023)) (node (node (lf 774711505958748292) (lf 7527109351664846848054) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100949364644899552838074382) (lf 8707800029585975410702) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846332147) (lf 100066497888310)) (node (node (lf 59926403964965) (lf 112158508154944) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728663) (lf 882806693443436586) (lf 1728663) (lf 1728663)) (lf 17114734817) (lf 131954482544752))) (node (node (node (lf 2483101701) (lf 6715389554328785485864) (lf 2483101701) (lf 2483101701)) (node (lf 34638576115755) (lf 7674584199774221926408) (lf 34638576115755) (lf 34638576115755)) (lf 7852564517) (lf 3408215)) (node (node (lf 1225023082331226120) (lf 8855364991469339918380) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1630279) (lf 101166478606348) (lf 1630279) (lf 1630279)) (lf 1080994218402152652) (lf 1008895937332641822)) (node (node (lf 1035920284480454790) (lf 1008906380411404342) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7583965263) (lf 101167015542804) (lf 7583965263) (lf 7583965263)) (lf 134706416615636) (lf 109964249595968)) (node (node (lf 34637904994347) (lf 131949449314368) (lf 34637904994347) (lf 34637904994347)) (node (lf 991321) (lf 1044936280431722544) (lf 991321) (lf 991321)) (lf 3457297) (lf 7600833264370896437278))) (node (node (node (lf 10134560903) (lf 92367298609192) (lf 10134560903) (lf 10134560903)) (node (lf 35738356244527) (lf 855785093397463048) (lf 35738356244527) (lf 35738356244527)) (lf 16040911015) (lf 3211625)) (node (node (lf 12282159239) (lf 837769590141796398) (lf 12282159239) (lf 12282159239)) (node (lf 8560262142083443769540) (lf 1062947375842476044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203907735759) (lf 918828892922937388)) (node (node (lf 101716705222823) (lf 900822188377571386) (lf 101716705222823) (lf 101716705222823)) (node (lf 132506252353741) (lf 9002803831672416895012) (lf 132506252353741) (lf 132506252353741)) (lf 1693419988264583272) (lf 139646432968739)) (node (node (lf 35737416622121) (lf 9371900864724097204300) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321741) (lf 8707800049377184710706) (lf 6510321741) (lf 6510321741)) (lf 3195173) (lf 8855256897381701435422))) (node (node (node (lf 900812293645844612) (lf 1008900880973807660) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96114251522628260181950494) (lf 765690004797243404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 128108474212521) (lf 3449251)) (node (node (lf 10671546511) (lf 1144024264971190318) (lf 10671546511) (lf 10671546511)) (node (lf 59928551661581) (lf 1099009158747635724) (lf 59928551661581) (lf 59928551661581)) (lf 13577312605488242360368) (lf 8053440547)) (node (node (lf 1400875) (lf 1080966173472718906) (lf 1400875) (lf 1400875)) (node (lf 729159) (lf 8707655927592038826022) (lf 729159) (lf 729159)) (lf 14020088513050675347548) (lf 1144027568137027662)) (node (node (lf 3691405331) (lf 1144030862041350228) (lf 3691405331) (lf 3691405331)) (node (lf 1585320401457348696) (lf 9003083094431732973676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506487) (lf 86869472182302)))) (node (node (node (node (lf 1597573) (lf 9371873817837565493278) (lf 1597573) (lf 1597573)) (node (lf 105015642841255) (lf 1098953083653816328) (lf 105015642841255) (lf 105015642841255)) (lf 1990851) (lf 3391821)) (node (node (lf 1006739465) (lf 94566322012204) (lf 1006739465) (lf 1006739465)) (node (lf 97926681115941660810297348) (lf 1062939679260966924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930605) (lf 107212987285534)) (node (node (lf 1026915284114751620) (lf 1008906378532094006) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297862) (lf 792723697592205332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224480056519836713138) (lf 900827140340645946)) (node (node (lf 59926672416781) (lf 1080977167783411776) (lf 59926672416781) (lf 59926672416781)) (node (lf 2023575) (lf 1098979475557613610) (lf 2023575) (lf 2023575)) (lf 3187075) (lf 139648916504696))) (node (node (node (lf 4630618117) (lf 7600833269868454576168) (lf 4630618117) (lf 4630618117)) (node (lf 11585104751532957843482) (lf 7674593206973476683784) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16443613413) (lf 3375457)) (node (node (lf 172051) (lf 954857687056285740) (lf 172051) (lf 172051)) (node (lf 13490512007) (lf 1044928579017981964) (lf 13490512007) (lf 13490512007)) (lf 1067481769849749676) (lf 107212987891742)) (node (node (lf 26940786663461) (lf 918836583665762362) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965261) (lf 134152767569940) (lf 7583965261) (lf 7583965261)) (lf 8523817079) (lf 116559171977280)) (node (node (lf 26941189316623) (lf 139646433460288) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159866671304) (lf 7674701315354766327856) (lf 123159866671304) (lf 123159866671304)) (lf 3408153) (lf 774706005379743774))) (node (node (node (lf 11208351879) (lf 927833887450071080) (lf 11208351879) (lf 11208351879)) (node (lf 35738356211743) (lf 1062950676256882696) (lf 35738356211743) (lf 35738356211743)) (lf 1908841) (lf 3244397)) (node (node (lf 1261056275651919880) (lf 102258876825646) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8560262142083443769480) (lf 127555697704972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080995317913796814) (lf 1144021519279570988)) (node (node (lf 128104984289445) (lf 918836586618650682) (lf 128104984289445) (lf 128104984289445)) (node (lf 1745107) (lf 936849888569327652) (lf 1745107) (lf 1745107)) (lf 2056315) (lf 109964249989192)) (node (node (lf 7583703087) (lf 1144026463994839116) (lf 7583703087) (lf 7583703087)) (node (lf 8389369933) (lf 1071964475802632260) (lf 8389369933) (lf 8389369933)) (lf 3211559) (lf 7379535385880762466334))) (node (node (node (lf 11476787339) (lf 1144008871808188460) (lf 11476787339) (lf 11476787339)) (node (lf 140200551833759) (lf 936826793187459084) (lf 140200551833759) (lf 140200551833759)) (lf 1925227) (lf 3187075)) (node (node (lf 1835166) (lf 1144026463994478638) (lf 1835166) (lf 1835166)) (node (lf 100344827939107644646129676) (lf 7674611224670521081870) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175194321) (lf 8322048046)) (node (node (lf 90067113590792198824411146) (lf 1144016568390221882) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 974931) (lf 1062950678270148646) (lf 974931) (lf 974931)) (lf 1711436585663037532) (lf 116556286296131)) (node (node (lf 133603213598867) (lf 131949717815408) (lf 133603213598867) (lf 133603213598867)) (lf 843877) (lf 3244351) (lf 7600959365160463040542)))) (node (node (node (node (lf 1597575) (lf 9371900839435329765406) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 828740405888663560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315726437) (lf 3440975)) (node (node (lf 5435940873) (lf 8855337969871575646252) (lf 5435940873) (lf 5435940873)) (node (lf 112713432342661) (lf 101166210138124) (lf 112713432342661) (lf 112713432342661)) (lf 110016824881924623630630956) (lf 878304192522305566)) (node (node (lf 88859811120685952419553314) (lf 900819989354315830) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092016033906830) (lf 792726996127137812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093) (lf 954870335869190202)) (node (node (lf 11611234469) (lf 1008922871206674496) (lf 11611234469) (lf 11611234469)) (node (lf 5973385289) (lf 9002947950159027896362) (lf 5973385289) (lf 5973385289)) (lf 3285391) (lf 6346436652957855711262))) (node (node (node (lf 11074084997) (lf 774711502937882664) (lf 11074084997) (lf 11074084997)) (node (lf 12550824107) (lf 7674611221371986198536) (lf 12550824107) (lf 12550824107)) (lf 16443547813) (lf 3514795)) (node (node (lf 1237015) (lf 1008900882584829996) (lf 1237015) (lf 1237015)) (node (lf 57729259970569) (lf 101166881308684) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574799) (lf 107212987924510)) (node (node (lf 57727649128487) (lf 1080966172667019322) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858317001) (lf 6494019616045590200356) (lf 114912858317001) (lf 114912858317001)) (lf 8523800679) (lf 131948912050211)) (node (node (lf 25841409253391) (lf 9371900862525073948744) (lf 25841409253391) (lf 25841409253391)) (node (lf 1007691) (lf 8707800048277673082928) (lf 1007691) (lf 1007691)) (lf 3522841) (lf 86865713938462))) (node (node (node (lf 73735) (lf 8855337967672552390696) (lf 73735) (lf 73735)) (node (lf 69823350956063) (lf 9002893888271801679880) (lf 69823350956063) (lf 69823350956063)) (lf 66528037642281) (lf 3375473)) (node (node (lf 2080595979) (lf 1144016568389681198) (lf 2080595979) (lf 2080595979)) (node (lf 13893214411) (lf 1062957271447273484) (lf 13893214411) (lf 13893214411)) (lf 62129856913489) (lf 107214866432046)) (node (node (lf 101716705222793) (lf 9371873833230728282170) (lf 101716705222793) (lf 101716705222793)) (node (lf 1744981) (lf 1098979475154960420) (lf 1744981) (lf 1744981)) (lf 8389615675) (lf 112163273244748)) (node (node (lf 62126769446953) (lf 1080977168320561230) (lf 62126769446953) (lf 62126769446953)) (node (lf 778271) (lf 1071984267011932264) (lf 778271) (lf 778271)) (lf 3162411) (lf 837756400163045406))) (node (node (node (lf 5167751181) (lf 9371765739143089799212) (lf 5167751181) (lf 5167751181)) (node (lf 175926223028272) (lf 90162369560588) (lf 175926223028272) (lf 175926223028272)) (lf 16040960235) (lf 3416479)) (node (node (lf 417827) (lf 1144030862041055278) (lf 417827) (lf 417827)) (node (lf 114362968260804) (lf 8707655914397899292686) (lf 114362968260804) (lf 114362968260804)) (lf 16175177905) (lf 837769597188259894)) (node (node (lf 1053936882281627786) (lf 1080973869248479296) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 581655) (lf 828759099868315690) (lf 581655) (lf 581655)) (lf 14093884496544365527102) (lf 1144030864524427348)) (node (node (lf 1089973376418857106) (lf 116010826203184) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1892581) (lf 3440961) (lf 900806795214782494)))) (node (node (node (node (lf 7158066364012550996100) (lf 86869741076510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515702) (lf 101164196724744) (lf 1515702) (lf 1515702)) (lf 7852630117) (lf 3391829)) (node (node (lf 5436219405) (lf 918828890037256236) (lf 5436219405) (lf 5436219405)) (node (lf 117111747289221) (lf 1062940778772611084) (lf 117111747289221) (lf 117111747289221)) (lf 132507057823949) (lf 918823944785068062)) (node (node (lf 100616656707719) (lf 954863184614424630) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750412361) (lf 101166881308692) (lf 53331750412361) (lf 53331750412361)) (lf 8389566549) (lf 107214866939962)) (node (node (lf 15906250925) (lf 1144030862041055296) (lf 15906250925) (lf 15906250925)) (node (lf 8120967257) (lf 828760199782613040) (lf 8120967257) (lf 8120967257)) (lf 3178765) (lf 756691607138664478))) (node (node (node (lf 1006706695) (lf 837761893560336424) (lf 1006706695) (lf 1006706695)) (node (lf 1532077) (lf 7674638242969750470664) (lf 1532077) (lf 1532077)) (lf 7047274535) (lf 3228003)) (node (node (lf 10671546515) (lf 9372026947921477763116) (lf 10671546515) (lf 10671546515)) (node (lf 99135754527527676485877768) (lf 1044931877552914444) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203907735787) (lf 94562496659500)) (node (node (lf 57727649128457) (lf 7527172404258653405242) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178595529) (lf 9002776810074652622884) (lf 132505178595529) (lf 132505178595529)) (lf 17114783975) (lf 10939727936)) (node (node (lf 1450033) (lf 1144024264971616328) (lf 1450033) (lf 1450033)) (node (lf 1728715) (lf 855785096216035378) (lf 1728715) (lf 1728715)) (lf 3473695) (lf 86869740470302))) (node (node (node (lf 110512261111941) (lf 94562295332908) (lf 110512261111941) (lf 110512261111941)) (node (lf 69823216705567) (lf 9002947931467330224136) (lf 69823216705567) (lf 69823216705567)) (lf 132506789404841) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 116553870213166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893197963) (lf 1098992666072973324) (lf 13893197963) (lf 13893197963)) (lf 62129722499121) (lf 113262784528430)) (node (node (lf 8560118009301034123428) (lf 9371900854828492554298) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1098997070630109380) (lf 828755801064947750) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17114816699) (lf 954876383787122766)) (node (node (lf 131953275011240) (lf 1008922873085821012) (lf 131953275011240) (lf 131953275011240)) (node (lf 1826975) (lf 8707800059272789360708) (lf 1826975) (lf 1826975)) (lf 3195187) (lf 918821190502973470))) (node (node (node (lf 5301854223) (lf 9371783753541599313964) (lf 5301854223) (lf 5301854223)) (node (lf 21475369008) (lf 114354578161676) (lf 21475369008) (lf 21475369008)) (lf 16846282987) (lf 3539325)) (node (node (lf 1466531) (lf 8322482222) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 7674701296663068655630) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8892402629997261095088) (lf 954870335600754742)) (node (node (lf 26941055131685) (lf 927853678659469376) (lf 26941055131685) (lf 26941055131685)) (node (lf 2023641) (lf 8707655929791062081578) (lf 2023641) (lf 2023641)) (lf 17114816703) (lf 123158389522528)) (node (node (lf 7852040213) (lf 74768132964360) (lf 7852040213) (lf 7852040213)) (lf 1876131) (lf 3547567) (lf 8855355976573503766558))))))
set_option maxRecDepth 524288 in
private def p18115 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54c517856314b210fc0d08a0914b601ac239841709ba10e40b982010bae07cc2c785090c8a192c52f84590a32125a221c197146e05f407b800503ca06845048a5b00d611cc5258439946e04b461a814302a628bc2b18a59087e045c623817283d7166c32941078cde173207bc0f3145e317407a8a3701f203dc08584330332042207bc0f7148a03d451b80f902fa3104083410b832e042a002cc35147e03e400281eb02fa318408441eb800a03e40f5843303420422148cc53148907ae002816714aa03e452d810f0216065c51b81eb021a0084504806b05ce30ea0f5c0050152297c0858197146e043c52d841f02ce295461a8a3f085a296426e8a0902f301ac1738a3502e9059e07c803b08720432085c0a914be296c61a8a3f01f2042c084810714aa0fdc0048a0905fa288417381fd18522914525820d0255043e52d80f908de11cc51b819717f2041a054ca5b186a03e421b8109021a008401d8a0914aa288408780a908e6065c51b410f94b628fc26884dd09aa2964221846c8153296c21082e70502126432785950c0a02d41484005949602a40cb8004820b192c24c40058a06054c52c8143145e10fc62f8167148a04b451b8c4d189607a42ec85930b9e0464002810514b6105c2cb4105834202a6281815314b2050c517843f18be059c522812d186a28fc07c810f00160034010803b020a282452a8a210502106c0fe8a5f015228dc6278c49185e07a42ed82e305ce165452d863f07ea11bc25740a98152295420d8281087e174c23e8179095e08cc1718a530406045c2e685cf0b1e164c30085df052207ac1ab85010a4d174e52a8a0914b60bf417386c6821f059c52280f9021e10dc52f81fd144117462ca85d08b2f315c23985dd07ea166c3214503986a28fc2818c25146d140e0be815314b2050c517843f18be059c522812d01f2318c6328a5d0b2e043c1fc8415086610e421b817914b6295452f84710502140c1fa82330c7a294c2c982030b9e045a2cbcc6302fa054c52c8143145e10fc62f8167148a04b461a8a3f01f204145048a21031e07f40548a5b14be11f40bc823314a6080c29181170a02174c2cb81ea98cb318c0be80f9184d318e0be8c35147e03e4005810f18c32824219818f14b5317e61a8c5f18ba158a62fcc35147e03e462f8a531496050c51781b1035e297450c848300de08cc0bd4c5f986a28fc0d68a2f18bb050c5254c5b846e28da62bc47302e111ee253847988f211ec1e14c4b986a312c51f4c51946e28fc2b181a7041e294a626cc4d146d059e0b38a37032e03e462883f907f608dc0fb801902f1314607c810f0016003411b81f7081205e2620ca09001630d451f80f9031e296c11b8c4082cf30d451f8167184b0604504416798a2080462b8a4b02a629640b38c350286158c517812d147e316c2198439184a296c52a82e71411316e21f80f9021e0034010803b03ea282452a8409185e0b8c17384af14b5316607c84370a12043c00681f498af059c0968c35147e05f40818a4b0286054c517856314b210fc0d08a5b08e6105c26e81710bae163c322864b08b2125c28c8c5594be314e284852298a3292c627c167189b04b461a8a3f0286054c517856314b210fc08b85cf0b261764625ca09189301ac0c0816e986b067461a8a4a988f173c33885d88bc311f40bb45978b2e1782622c0f9021d12c607c84b098870a0c01d8439054508ee11d8c06988311f40bc4c3f81f210b408446518cde175a2d1c0790ca218b42d14c3d87560d8a61dc175185b175c2c78c2c987314240fb4c35829603e40858a55186a04245108a090042002c14080f907f21054219843714b6297c1738359052218142ca85a102ee28dc61bc06b031201e261ac14b186703e4083410b81f200ec21c810a9863197c2e446c78d8e07e45258a271862042451f8143185130c65108a4b0296042408383f9086e002c52f817903fa08dc5224c2f80d630b42c785cd0bae045c0b7820103ca08940f88a44985b167c03c4c2b8b2a18fc1fa4c29945e1b1c0df88630ac606bc0d88a1914ba01bc613c48302ed309620a843314b611cc26e8171146b12642eb866f0c9512c611881f103e600341fd810e895b12b41fc84b0811b1a0c2dc408b8116004404649d7903201fc4eb4a2d808210fc08c4a29945a28a451881ad146928b66128a2d034e28aa612c1b5034a28f2611c073078530862158520983f01c41e14c1d84fa199433385f69837196c3054563945e28fc0d28a36839f073c0e1888a89c30f641a783a907210c561ed8314899f120c26744df8ac6138426f8bd48ac72e9c26d8ba885a3158c2b0841285970b441be82ca890303e421c810e88ff120423f83c2983318c460bc6770c3d305633b863098270f741c8857b078513361d6833d0556303460782cf05ba110c23484cc86e70de41b9857498230f6c15582d7066e0c42607c3d9067a0c561558314981b0aac1ec833d0621302e16b82f49813157c28681f6980f120c0bd4c0581a2300e2dc86830b5930062ba8bff8b8218dc3454bfd8722150c2094bfb82ee121424383c2892f11cc24b4bf9801605da5fbc0bf01d52fd6215846a97e707941044bf1874e15225f7c3d1072a0f141f34bed817a037a26aca5d14b6135451f4beb87a20cd41d083e887c70f1c1e8832d07420f8a5f4c0f10201) (q (ReplayFast.packedGroup 6 0x30ee41c8827105615442ce4c35904e20dc299883307a20e7c41c83c907ce18d431b866b185f14645f84c2d8a2215222fec5ff0bf930a60e5827c8c33196c30c4c2580b6034260ac5190a912fe626382ab05ae0c3a5f9c53317e529762ba85d307cd296e1d184550a9529561a983c294a70dd415f45c38bfe170a51bc633146b199c2d84a2f8436037a504c6770cea15b22cec2510b3a14e20dec1bd0d0127d6263830e8b730f4406c83e50c5e1a0c05c825b0b7127ce2ae855b0825175e1a9855b0a1d17062e085d704f51b1e1ee855f04da161232fc34f06c50d7e149835e8ca702f42b1464f869e0d7a325c6370c69190e60180cc8c7f02e42b1463d83962092310c2471049181e1a680b506b907360e6827c8c0b155c2b545e1897e130c20945b98b72037a24bc39b069a125a2efc2790bb318d42ebc6370bf5174e31785cd8d061a0229cc3d50a7209442ba45c987aa14e413185748b6f095441245a38aa20f5407687970172095c13c85f30bea1a0c33b85b90cea037c1da856a8b3f15d42cec6810d06166e2f982788b2f03642ab83d7017a079412c822d0bd619dc2dd80de8b2b0aac1674593884e15aa2c8c6770ce9163e1cd834d10720f3405a84968ac70f5c12480d901bd143631186370cfa15aa281c61f0cee181a26ac6670c4112ae33b8684892f0d74066844b8c3e19dc2d744498ad60f9c213cc150ce90fc603f80a6855f0eec2b542918a2215aa138c6370b81087631a86370cd5086e13c81ef8b7206f634185f2820315442b54035806a04020d8c3ab06c10656149836082eb0e9c068416f889611241c841478cd604a631b85b4806300c452540f7881212a2036c475037601b40b940a9810a01341c8407981d209c2021c06f02ed00c6018820d0416010c0f682250152135411b8a3700f203dc52d8a09000a289c0788a53145e06d462b85db0cbe17242eb866f005a04a4080813314b213ec0f040f7800a289c510811707e101e6021816f141100c60218005144e01e452d8031030e316a018c07914b600145138031032a297c2138043044a03c4504802d046e28dc239806b028e05d203cc0f700f1065607f850903e903de01880ff0a1a07d203cc031008602a407f8005144e27cc4fa80f705c60bcc52a8a09085200d40ca807902df0014513818518b501e611280ff000a289c07880790b42167c32f866f0b92175c080812d03ea100c11b8231146e294c0b781b5024a28ba0cac06900d628dc0ca85e081ef02a40cf80f6835f03fc1fd81f481ef00c405480ff03ea0fec20484f7095500c60218005144e00c411b81ae806300145138a210062010c0f78013044a02a407f80f109aa08dc1188a3714a603dc0ff8a5f022e296c62b81478bb6197c2e48101025a087208bc42f0a4503de0da8a2f028e048a021c17101fe001451380f10a060804105820d14a628bc0d8821b14b2107421f81330202171433785cd0236045c02181b5037a286451b80f714b9086e0548159044506c6002821b144d06be51b8185141105c60be824082930abc00f411585020d6414740a9947e00145138115025e28bc096820d01fe04ec0544115947e04540d78225041a03fc0028a2703620a44091812b0292111c52c8a5d083a316c0028a2701e205fc0d5847502e2176c32f85c9092d0a46106823b81fe004c0fa41b18a12297c0028a2703fe28820d7c115041a03fc0d78403052204aa0d7c0ff041a07ca08aca3f01fe28bc08a81af0ac606c40d68a1914ba294c037823a822b28fc0028a2701e2045433785c50b1e135424bc101043700c45104115945e28fc24b85d70b9a03fc0028a2701e2080410d811507e61104001804314ba28642c78173146e120c037823702f5163e0028a270316282224bc5d7147e03fc0028a271442163c24b8005144e16440bf8c5a8b2308940028a2701e205c462d458f800a289c2eb85cd145e28fc07883f30232000c281822518b603c40bf816e8a0700145138a2101fe125e0f9850907e307fc52f421b800a289c0788201041a28bc0978116825301ac0028a27005a294c07885c5043605cc0b783f108e608941138be914b62914096819f01fe28fc09d812f14b2292c5178445041a04a4148c01303e1086e10d8a2f0bb2164c2e785c5000a289c0168a530522296c2118be9025a088c5254291800a289c078850314be10bc24b8be907de045c1018290892f001424b8a268a4f0eac1c84503800a289c2138be9092f04bc0cf8a3e843717140028a27005a086c52c8497148a13545f4812d088a03ec525820d024913560028a27082a109c62a421b8b8a0014513802d083a2fa40968a4b092e2914106821a892f001451381f9144111be2c8800688b310cc25442f385e60f0a21cc59d0b6d043607c842d02190a9607c810c821f01441c8410b85060a92084c04f024d03de0378c06815304942228a58805f10dc010c0f90211001621c845902fa001452f81a10151001621c80f9005e04345108a090042003422c817d02ce295407b8005044a30d40fe8a4503e2065c0d08c51146e296c087806b05ce30b40b9402f941211640be84390866042c51b8c35147e10b452c8a5b09ba043c20a816714aa00bc03582e70b46126221cc43908b303dc0028443844a090221cc12d01ee00141128c35147e03e40be8197146e110c5228a4b0286) (ReplayFast.packedGroup 6 0x221c446866506be0654440805b19020114031803906ca0bf42888c7c832b0eac0ca4c8385b60bda1afc88d1112223c1e483a107ca18cc51a863b06be220402d80eb14ba21c463dc0bb01a1199606285190cc90d7e446835f0a22302463d8870990300c451381f9019131fe444888f07920e841f286310b22223428b8c6d05120bf463ec4890add2976121826f112214bc52e4c7b818a03ac137858a987b30f44424bdf86ae220c440805b0516073c5ef8039054131e632a806294a711545294c77870203aa0e7c85f03c2073c51f4c75885e12a2639c8850102217a16cc2d907851926063864898e31a2c637c27101c531b61e2851717de306660c835a98d7023406e4c698bc62fca05fc0bf003d319e2978c658aa215d2631c48d09c9315621a82a28a530b5c18745258a520fec29246538736145c1e6835d092e305c1bc8652987b0b541804bfb87720c02598c0bf015918a62388007800e18a2516c44f08aa0b2c44040cb8896032a341c88b111e220c256848d166119de05c8c548ce3145c604466f8cde0342240c03b090119be51a863307a1199e16a82fe8ccb3024438465b89120be232ac03906c11936063804b07211926060801e8c6f0a4c1af82fd05ee10bc16c84a887a70f4c61e4179884205e22ffc0fd17f516e61d085b888530cfc2ff4035885200d20e7c1cb039d0fa609c8a2c81c30f5c07043d187a20fa208cc0f302310476079811c82e703d40b9428d85020a32147c281051d0c061e9830086bb0d341ae435b869a0d6a2bac3d50ae903961eb80e481bb0f5c06e40e387ae038a2bbc3d50aed15ce1ea8572860f0f4c183430587a60c1217fc3d305fd0c0e1e983028b5318dc2d4460d8c6e1832237c67108dd180e33886028b8f19c42e346418ce219322d3c65b0b4d18ee33386648c4f19dc313460f8cee183a1dec683077917a634185e88be317c432a462b8be219221fac66f0c760fd2314c64107e90ef631483bc8c4f18ac1de437b8c4e0dea630c52f104f156406c882698bf10fc08dc0f302353176215852298af02f406fc3d701bd30e61d083e587a20f921afc3ab06bd15e61ea8578981314cc5f841b1869e06c2036c0f500d9010e07e8042821303ec08444cf81fe30e2223c447099d301e07f8c08948b03f4603450f86a6143a056c355015904ae07d812a824f03ec093412581f60492091c0fb02450d961a7836486c30d3c1b042e1850e0b82150c28305410a8e14182a286230f6c188417b81fa05ea0bbc0fd02ed0c4e1ed8312861f0f6c187431787b60c5a2c2c3dd0b09289e0028a26806300c452241f781fe07da0fac0ff03e907c607f81f083e703fc0f94bf784d216da2ebc53b0bad16d61ef8bf687cf0f9c0d9888d0b6a01641d3888f0b0e14644488c570a5e312a2dac88d0366222c22b8059074e316c33586370b6a315e0768c5701a1316e2a68519111d03ae1ef80ea98af02e43d14c55816a0332311c3dd0c45314e1568390987b03741dc83008c6b0b5c17c45b18a7e15221f3c88d1112223c1e4851903660e841e883e70c6a18cc31b86670cd616c42a483790c7920a605a882898770f6c15583908c3f19f4308c6370c21168e2d1867c8c17196c1ba860b057d033e30f83790cee16bc0674c2787a20f9a600c2130ad52fe606881470a952fb619c82f493eb198c2a2483b87ae02e406f4839946a0342304c6670c1120de51b80c8906b0da42cf468187aa156461e45eb8d060f543408574895712ac2f548318972217a415c5330a95137e26f827e9053146c24b462d87ae30ea18ac4b30629166615482be800f001c31685988f2f03f461346598172033231ec05901a1188e18c8325065a22145fc88828c2701f442f426187ae09845f645ff855627d22d5cc1b0b65168e31b86228b1f17fc2d540d38d06184a064c0d306d6032226fc0cd06c728d42fb435f869e0d7a0cac34f032909de31c821b8bfa09fa0e3c1c7049a09da0f7c65b0cb1078e2f9827c836706cc41580ed0f2e02e40f18829049207ba0f1c1b301da1e5c05c882b106e0f6410d8839044614642d1858f107620c42a0826b0abe0d3c1d4836306c2161423f843507da161c31e8523095220d40f18ba5080611b426f4a2f87ae28ba33ac5490427084c33a49f7849202e40f7c27903de158a419c279189220be2c885f4904f097c1ea8c00904b0e9c413462193ee15222cfc3d50b3d16de1ef80c501d506ce41b8833073e0f44415883907920f9c31a86370bf606cc3108828836720dc419882b073e0f442db883b10720f241f386350c6e19ac2fd862f0d06184c10d854107ba09ac2af85850b1a12cc2638519104a20bc13f8279089206cc2a44c5185ae0f0a627c5570a321122626c2d3078506ce1ba83b703660c1a2dbc833105616dc41b852f073e20e452ec3d10792154452e4c4b828e1522109c6770cc50846108838f042531262ab8c418a3215aa529ca530a89300660080de987b14bc125859e9877170406f4c35837a09ea310c62104f127de60b866288930f441cf83c9089120b61a78c3c904f03340a38bf08bcb082411685e50cee17aa2f1c6830bc5194e33185488a7f173433042218a7614fc209421b904e20ac61a83d901da08843cb8c3b1076086c414855f07da161c41a81e303b22e944fb8327065e0f0c41782d71059086e127821b0ca5))) (q (q (ReplayFast.packedGroup 6 0x2d6e0c78b90969306045624b3f967e2d6c0c18b4695232a445ad818f168d05360a68c3292c325840f2892496732ce45a48ba102fe2d2a5a4c183030e2d0259ccb8516ea063459c4b27978a2c9c0ff8b4899370f1c1f24a3787a228dc63d4c9781f603e40b045ab8c76325a160c3a708aa016c06885ab058132661d380cc992f0d7c60441178a12045a341c523086a0d822dec5bd0c761a0a446c5510ae7152429f857290e3159c03b88828b97116c31585ca8bcf1524109856e84b321c42f38258892f02d424b40c3875a223205fc0c3017d325624685570ad921c605e88708bcf09c42f34c6d98da0392649c3cf1901125e1e684968a1b14341ae44d587360f3428f87a309aa19e43024c91898e0222647c4950ad9320628c8c80991b10dc62246438172190c41d4c8b8766309a644c3a113b92fce05d8bf2990f02ec0664c858a360f2c31045b18a3215442d8857497bf0e9c5ef4c838a2e0f343104c818cea312219ac33518712f7e1e4851917be309a63fc29b036100e601c82c698fb07ac24c4c798a2e1522639c5910b75116623e845898db18dc1824c5b8ab209742ba4c5786760c4a01cc039021530f614383c2982309946084c2d878a0f9260fc4c7061d2ffe5ff8578871f0e3c0754c1180fa038a605c48700e605da5fac52f0a912f7e10e8c0888cf119c14a82c6978f016422b866b16b304a4068445788ae1532516c07f01b9132e29980bb06f5132626584c9082527f62ab83bc90f321e406e489188562fd4447c4030a4522362348349059d222e3258c269113141c29148878abe1612442c2ab061d220e1db82ec91030cec605410587ea0412273c305012a139a287c1ed0a1d21e61bb830084b3096406c8c5687730c14181837707720372438c25917e5217e14485110c9d1886310835c8b47168c2b34617946a185a418c4390cfd2096154807f0c2e182415f40cb816a032c3d1c3cd0f450856062854104de0852326c3a50a220d94144847f987a0af2226c1210a86113202ec05d07da0c6444483a107a218cc51a86310b2203bc32684ef111e0f2423f888100b622342c58c7b10e215043638c4910f1199601c806288ff223c4128887069e017418c83ed11120e841e886330c7618bc06980ef07be19341a283ab110622342c586650a323024438854108fe0e42412c88f00ba0fb444483c506320e841e88631182e1e8e05a851f06b91b162a0826f0b091b0e03d80ea8d0730b432f464d80ba0fb42c64641808a018a1e9c0b900fe0f4a31bc6190b7d184e05a84968c0f0334281c3790a91130622782cc8897112c0644461876e15ca1f3c3bb0ae90dee28d80b510490a9e16e84c1061d028e238841708b61264320864680bb028c07687a300ba0a9c447434d8aa20b162978572854f223405c858711221544297885f039f01f413280e317fe15d202fc34d059e0b2c153828906f6305c1ad405d9116223c05183d900ba221c1a783a9111a16241d3851900be220402d8333039e1724438854108c1017e02e8887111618dc441832f111e017444380a30c6e220c1e7888b091a12b444685190b1203b43d180b907ce1b0c362860700f6140c60488710c2606c402f83a9069e0f642a0864d05320b1416184e10182007c03883c313e615f4090844c8c2722344478519095a222c441848d17c60e9c3098a2d18b5184e447888b11061234256829905361a0c2918c450a122d640fc8bc68a071984331808d0b2203741dd856688c3193463c405d814603b43d180b91116223c1f3839b079a1184199832f064e22044418885075a0aac608888d0a2e184c02e80850a06320a309c517079a0e6c05c82c90a070a24639835a88c3223c1e6839b014603b43d180b911160f641f386c30d8a223428b8503110612b42468bdf13fa0eb42c486071062011402a805f0b9221c42a08c7306b60a2404582ab18760b1c060846708c2007c4f98c1e8c0f184c5834503911e223428b83cd07360d5c3d1888b0c0e220402d8455039e140c1448c8318da011404382d705ed31b6445888d110211543098b0b160a10ac5fa84030a41140e160850306b5181e447888d0a2e0f341cd80b918da31cc303483180f60eb428b888b079a0e6c05c8c7306b60a241648a2d054e0aac62d88850cc220c4069830498e701ec30e84d5011a19e415780dc98e301bc3cb4c6d911e223428b83571822221403f85251615185e2de861707a5172663d81471811098e1318c710b9130f61bb80d094bb1564311c52f0ae911fe1558c730c450d7e288865e861b11fc18682e0814703bc44483a1111e0f242c6835f11060cb41f286310c6618e42c8863b0c1228d42c7888d0cca30f4440805b18f621c452e80eb00f6028c636888719020114031803906c20d941bf85110ad615bc2a7855105ce224415e85850552131c4424c6d851631b261ec88f11120f241d0832d07ca18cc31d888d0cca18bc06983df07ce11a461e8887069e0eac28c8c0910e22974075807b0c460e442a0858a987b0f241d0832d07ca18e42c786330c7618c42c885170ce231b4438828914ba0b2c075805500f6028c173856e8c470a9c1558c3c86bf1634444888f07920e841af8331064a2204442862305ae0aac448830f0aa212cc613862f0b9a15cc297888c86bf222444783c901de0e841f286310c66164431d8a3518fe) (ReplayFast.packedGroup 6 0xeec63586608c2b01fc16a83cf19ae0c041dd8cb50c29051e1d3805b08aa03440a385468e930ea41a783cf074e0f646248c810ce60dbc34982d3197a197c21a888907851d1e31689988b630e9c28c88e1091a122c2498747127a16c413288ce8e8f14641e780b9074e33ac6248c810e8e1d24296c67d0cf214c429681290c760fd40688c890a9a191402d845a91c323841e780b9074e33042b3836f0a5e19cc33e893d011a1a4c09480d901ba0b4c16a80d100f6265402d8c0d12f9143605a850c86bb02d41ae48e18aa2155c49e45ff984617fa267c5170ad50abe1e7849504f228bc2fa83bb141109860668278823f047c13080b9055e27e417288fa855f094c12788c884c30e9c48789a30a660f3c28c85490cc2198c046859111c20abc13042e58396336208fc58d099e047c2cd862d017226944fc89df13da23ec1ee826b0a82157c44384e909de131c4ea808305c927e61e78ce2934b094c47d8519047e219c4cbcce7131b19fc2fe8cd4899f1634267811e92c702342e68cc6899f0e9c17189a30a32133c2d889a507ba09ac2a0855f110e13a427784c711c2263404182e50a4a2c0c4fc830c85cb0b8c65c8b0115fe0b9453644cf9346090c2678541110e13c427484b3097e131c470898d05aa020c4b18997190a10a41ba861d15e3034c18349638abe0f74171834f19720f0c1708073047e017424a8af7034e2bc2267c9a504ca2382066c533074e17cc2fb85e30c7628d41048c0903fa033212dc2f10785047e08f825a87ff0ffc2088522823f047c129824911a1047e08f893484b7258c1e78c72823f096c47040c78026047c06384cf043131ce28c8d03126a32ac6398604911f0fdc4474d038172338a4b1c96313ee268a680c3fd081e148a4f1c5190a36278a236c3fd080a11b2657c40f08160a1c657446b87fa101423546218732188218bc31709de0c4241dc04501090f9e2a48661011a17341f3883a839f02e40e74cff8752197c62a8cbc99fb12440e98c9b80ee2b02178c07302f50bae17583b105e10a8e64d82a299f7156c1e14cf98a0e159267bc3f90812148a108c07f060103061088217018207da024c15f0092059267ac509086d326e217843106c91a4e1eb869286370c6c64d4cf388663112660ccc10a9133ae1e78cea8b6314bc2d8422f905a08ba151c82d05460d92418c83101a1312e28c8c4b01a11a0e341865e99e314cc6784427884e18125fac63b17e933ae28c8ceb0c0933c61cf854899df126c20942ed892a01dc1764ced873e309c319863b146a181a60cc5330a910ca6194828b18320f9221bc4370a4533ae339825f0b9a319a674c51917e9339e24a856890af016c42b4ce58a663052024c049025521c62c8860f079e1254438422f98860d920b4c169045d242e1dd80e0904f02e441347cb849e092448547c38f861f2c3ed4ce384f228bc2fa83bb0b223102670c25519bf30d4633462d990a0de43164cdd8012002c0424cdb875a0cf42ca4cd980fa094c2e080e299af0b5403f80dd0c6e0c02664c82f04fd166e12b859b011a17346644cd583a209fa669c0b904ae17ac63386870d1628d41388175012a038a668c257145e0eec2cf4ccf87da2eda441c3cf04fe17d430785910ada0ecc441482983ee0862316c3cb105117ae297825704fa18b42f983bb0bd5333628c8ccb891a15a2664c257198f188c1dd883a998b092c61a8cba99870fb45d24c03849202e46558c0302e9152e1d3854a97f30e9c5fc4cc18426159a65fc45f08ca27ca64bc5190a3626725bcc28506a20e42203c3ff080e11ac64b4b3f967e2de40c6817f17352de65de818717012d6e5ad818f03022e4a5adcbb303122de253bca8114ee063453d49fd83022d6a3e5c2490f95151e2a383690a991a4e06c89fc86bb0e641ae46918d221a4c00f41f58a8214ec0fa4c85874e02d464247cb848a092c3e54ca581f63292446c52f1119125e28f8496992b0f3c64a40cb8736032a644c3a70c7917261d385c888af0e9c22b4263817a098a63dc3a7191120ae1d3882a8f470e9c63d45398aa214e20a6c037029910a61cd87a281e30f74214403581e200d265ec3a906c132ee2ac824b0c45158e2e080e08a4f0d3c29343bd811a0f5c2ab856301b20dc41de4cb9869e0c361e18071061919d62978675020132c6141840f07fa32c264ec2d519391b4e12382450da532de28d85190ee9143628f850c996b16442b34bed85060a1c5f64cb38752193a658c5230c9d32be2b283c2872f0e5c1d1877086bb145c1ae4c6384be15d406fc37901bd307e55b8ad103062a9a2d1c287050a307a2b7c0c5042d0d761e685a306b908ae1978c62845308ac1dd822889cb074c27245698ad20ecc2b744e5891e1392376c6ed0de2104a1f4c0f307d106f613e81bd0af132b61ef80ee9957036441d47d184961f425fcc0b917f132a60278122994f095c3da4ca5888a32923e1c25704a2092c3e14ca5824e005c2094c2d808230b2651c0410235328623a8172985b110408c449d893a104a522c06f148912661ca8c2c840f116c31585d4840b081c1bc8204804f009c5f443f3887a10742e5802d805a2fa21f7c3ef07e6126264fc4bb0aed3276154831f06012f065958b4f03f22f02262c4c505620c3a24fc2d70676127c14e82f4978b0e741e845738a5e15ca5c8c58f0c71)) (q (ReplayFast.packedGroup 6 0x14dc1da80d501ae02346088591146a034407181010ada1964012803f0a3a18a2021c47d0085098605d82608a7f14fc29c43b981a602341dc47cb98720f441d88ce28c6f2fec31786368f871f2c3e1450f872a3212243c53d0a1d0bc624382f089cf0c9c2734bc7874e2f1a303c3a70c0d05e607a817896032c0417b44278792109c441437384ca0dca631c0d90b9a02342ac8c629217147c4ad4373811a242c1b9463780fe0c9466b83d1076a0ec41b380e10c6e0842671c36b01b9242e03e890a99c30ed461c40dd80fe037418148fd898e23f217dc4a305f533661988bc499af0c9461c8bfb0c5d304604685cd0aee15e41dd80de86e71734046826506e63042667c51f12c533262a8856c998f29bc04d8af490b3016c42c4c6f993e1a2c0418c6e9983123c2b644b5896a001a188c01700360a14042831097f7034c046807f01c603841bb8bfa997302e40714cb58742220a47ec3db05ae0cec47e85288bb317641e84cab85ca23ba104c1fd041107260e480a6987b0d4461e41c1838209ea64cc4c70b190c4e16b8312991f0f840774c8b81723262490c5190a362482642c3c506b531e61f080db01dd31ce16b833b05f131ae23482c698af0b5c62b4371869e0f6c16b833b098a0dc2628c3db18a121e6069808d07760edc43c429f853e0d82337c33100b619ba1dcc07f0771294e02d8a5298c30f24624433785ae0cdc4424c5580b6029a24fc3db098a29521b8c49f06e1295620982d114a9314e03f8878989b0f1405a851b19d9042e218810a984717ec3258bc4983b17c42ea4c0d86c2315432f488b911617ea311c39f0c45301605e824f01c5188e2f985fb0b9a192c3114bf981fe03ec10c47cb84ae1f2a581c5110c29186e08f8986888f150413588870432111c11e45c3886210bc32740dd8c36170c06e4b01886212a2200c40109512bfe2448c1f0312063c5bb4af78172301406e450d879a1432536c4fb0b1928261cc8c788c47322c31149f9879a27b628b86048e771cec13c49df8396029a4eac1d104f526960948174932f0d8c13f4963891e15a249ec04f010924de021823c92070e7c44148fd87060f0a47bc2930595196e32d85688ac7076403f856291ab14941e08889053a2352476c24111c3128c17c48d5885e0bd2469c3b707623102441c3c9184d115e17288ec83af115c0eb821b843619b2329c0b50ca521c605c849690bf146413c85f70c76140c67183b5145d140e1b585028e771cec5174747879e15b41db82e88e7717dc1afc36b06bd0aee22a83a30c760aec1ba8a5a8e73131c33147378a3225721e5c28b07320f2c1ad46758a86314a331c54104d6221a313c3cf191d16ee1e786048a5b146428d89de823f0b0408f4523983a1522249c48705c10f5e0ec827e86e30b441e1436f80fe0b541e783d701b209242ab80e106da16ec1b8862686bf18ec28142ef83963382160c2c106be076419780b905ca0dbc1778587047e0b8c25681e10926333a1afc2c105de0dbc05c82e50b0e08fc47e835f132e21a2249c48d092221b21afc51911f90bbe160859b05820dbc249835f01720b941774149850a05221afc3ad069e02e417283d9047e0d7c4168cbd19ee0a64444852307861424296827f0c170744437452d81720b8c2f985f7011a18ec51a854702ea113c02a8cdb05c201cc11e824313f2038c03f89da89270b041b7823f01721534172890311ce21bc1958077092a074444142ef8c5a23da160c36f047e017416084d109220b8c256832f00ee0fb456d42c186de08fc02e83a707b20b041d682ef0abe161c4d4873d0e8e0f3c24a851919ce0d3c63f85e70cfa0f0c299861105a62444176831d09250bbe11f852d05dd16f61e786748a5b14444168c9685df18b402e83a700ee0bbc29785490cc2198c4b1859104ca339c47242ef87b226bc4cf83cf092a339c1a78cbd105a19f414482990c220bbc4448c4c85830dbc29683a7047e017405c862d0b7a016c06885af0b22182c160899c8b7b161c4bb452d86de08fc02e80b90a5a14bc2de8511192e18561d4865e8b7b0e9c2a486630cd616440948ce701a2016c4bd452d874e26bc4be85190656016c438852c8a9b14bc6684039867a0aac1d6803919b50aee31d86090a9a217c15d436f86de16f44fb80b905ca23521f3c3a70a5e095c1f345bd86de16f42c3861503b2332466645bd8b7a0dba30ac9f701720b94469460b8a32339a2dec9f70172334c17288d68b632fe430585b28a5b16bc068436d87ae0db2249c5870e72122c4c7436d85aa01fc18e8cd701ba0db431385ba86df02e41d3836f12761d143a180d918c2096431689af122a26741a783a9058225ec63f858713520cbc245899300fe335c06e83750b79122e2a083d918760aac19e864905be0f0c2be830e858302e419582c10b0e26a21b7c48b192e0f3c05c83a70c5a24cc6248c810ce619f433c836f025218ec34980d10a9a0b5402a805b089e262c66d8974891716c41e780b9074e161c30a848d0916124c39b89370e761464624852d19010b0616081470e930a242888cb28c2b161c1d48cb1079e02e41d385190e9224dc1978147125a185449888e1198215241db8663197a183c14482e891c30cf41558c7f0e160d3c1ec852b0a661384482864905be22142be83c28c2b0f3c05c83a700fe18541ba8cc10a92) (ReplayFast.packedGroup 6 0x394351825f09721b6212fc6a30e821cf4193873504be1cc424c86330c7611bc34d87450ce21b7c37c425f8e821cd41938beb0cae18bc31980d30c12139c65883ab0e4d0396351873d064e1d043a58559096e0b14345864b01ca314c39a40e58e7a1a8c3a0874b096e156416286890c321a2c1388327060a0ddc3af80d904be01fc0724305860a01fc3af44e7864e0e8c22a82a909cd0b3616685648ecf0f641a8c351195d15963a0874b0a5e1d2c112840b081e15944138cbb0d350bee141828705f516e614182850b710b3616685870e6916e61d6834918d50b3643e86a3064a1d04141828518721d9c319805500b618ec3938469059a0eac39887450ce216e243ec3c90e891d9e35183250e8230e43198a350f4616e637c86d90b721b7c34d41c980b21b6404081c886530e54194415582aa2c9c0fd8b108ecb0204378475f81da1a6a1b6c0b906d91cb625d808114351c5612386e48da71b4c36fc26f0036005c062887c8d471b7c38a80ed0d450dae122836a8e2b1cb43af87670dbe27dc38a855f0ec30f6461e475f8eca1d843af87638aa214323b0c2830dbe340465946df8dbe1d9c3b287610742220c31885910aa20f2462087628dbf226c396876107421d9444186390bfa227436f8714913b157c65d46df9a0a1b7a44dc76118f21a8a43ec08901d505565938b2f03f22d5a086c155021921d61ef80c516f116665458aa7030e2b42017c19d005d0e261c4838508f110662508cee8067106415b803289cf139c2cc486d956e2a2c0bf8aa69087016402d88428f63220c1b48c648d870f84167c0e3052f02e41724149859e0b2c14b81488cd3016c22a833314b619a43358c1b02520afa311c8bd023e22721f1c3e316d222e21f1c7b100ba230443683a107c22fc443a83e310fa072c31188c50cc6274431c858d07a2131c19288a88c47095431143e3918221b402e824701b60e845f88875039609f466285f90bf6246c2d3864b0d862fbc1f1889b116206544504bf180ba2fc413088c097e3093443647b198f21ec25b4c0ed0f6202e402e82e510d927462fe805d039609fc02e49c9986a15da30bc07f06420aa405c86171849270659a81f916d126c629d81f28c5300a4314413b96da04ec5b1463d874202ec31e4951867e2212491c07f124524a602c892381b22bda48dc8c504de1ec2477c43d08b6191408381b907d1108627e858c840f04e421f82b70052108414683e90922081a08ac17d186500ce01981148eb705f4240411b808210fc09c811a806f05f401b8c32895f33dc25745b181720e9c22a833300b616c461242bf857e3092066c0bb01990c064e8875b13920c04481475b81da248c40243018c6628d4304863b189a271c18089b100b60cc433acc250c9a140a180c6330c7626241f0882d0362144421a8c0917e2246c295837501de0eac1a786390bfa18c42c8862f01a61d743ad83df018a23bc33a8c3b01d6270403d832506020ec416983c305a2254430289d091df090c477827c8a1b0e6c2864923817232aa477c1cb11dd190e12480d90c85244612b8c1085db0da4068403b80760d9205fc0bf07210bae03b849505d50b5616a82ec8c47188c13e48cb984609f23e5c26501c102960528c388d8719bc3e580b70d85190e05a86428f8f179449445eb817217aa2f2c9110bca248c07687c701720b9446545e5922232d431c85fd0bca09fa2d4c5a90bf518a620d8628966f31e408f41c1848e070241bc837184d188628d86209217242c4b549e385b602222f6c0ff01fa08f20fbc35303ed17960e58cd686d7155c28c81e506bf14cc1af83b518823204339836b18d10d7e299822d0bca0d7c2f649e1823e269a463c981023e1f8a430ccb710c121be434881f0a3e204a434c5190a362052433c189166d10061fb840090c7325c4d5851f133521863b8851f0f19089e4f189ef0a3e2782101c227036a080c46347a189fa0782071c86710d603b43d080b9023e218c071886f0b0e21b443484970a3221940a3819510c1038e43680ed01c61e820a7c14f187d31b6154832100fe31b21dcc3270771316e074808a895708e42ff414d833a05320b4c25d02d212ac62d41698aae05a22efc3c90742177c6134d05848e09e216cc2d908250c4e19c831280a7014c09341c787920e8444585348227071c08985f30bc60812681c52f0b3d17661d085d904f10e3e1c78584888b195467f4065888a0422008c01100160192001c5d50bba04640018172984b0e94612444b816a112c21441e384ae0dcc0e581e29723004c00c8088814b2e44052429185221852676c50903e5238616b833b11c133ae20b843f0572136c22d428d88360fa414686030b9d055e0ab806099c701bc0bd4ce1808a018c005808899af076446542bf86d60ddc15f4cbb87be30f2642cc530ba632ea629c39f07a10c0e06985cd06050f9e28b83e6821b00dc0864bfb96862d4409b8b3496232c440fe8b568cbb034c0468c528caf195c32e80d30c9630e41e883b106ce0bfa3e5c33118a911862a0858486070c14181837508c106f625d8255039606f2237c325077218bc67087ca80eb0a042e7860308de01d41464629856e0a32095c1f103e6004c201812a8a6b091413c433583b209dc19a447d84ae09e2071c5510d7a1afc02e8257017209e42cf8a2f0be617d42fb83690a6a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a143438c170b2218ec16286e10a2e0f342b38489057a0e642a286dd089e0bd401c86da85eb145c1e542d58112163416a86dd067203b412442d58b1a1bac0768b370d1d0a3e15b828e851b00a4146415d879e0572166c3a908890b261e3832882f306240bc419983321162124c287049101ce0398492858f168c04442bd97da02220e1c1cb03860172154c3a314a509f61d6848a84b7120c12d425f8abe111a0bcc47302f10926188808882771584243412f827604bc5fd413b82762cd2097c12f02662e9a0e6c423004d06f65d08b4503f22c8a0aec31d05a9056e3f487e30a2e1f9a0abc26518dd02ee0ad8782811302ec0ae80db01121a8c207801b07fa005c0e681570e8a1cd43b082c50abe14843988517023e021c395807f0b120d1c58581c906421c9a0abc1cd0176057404481570f060704669878482af07340ae8089023e02ec3b0855f058a08fc0ae80db01121a8c00d8017010e06f420783fd0a420a0c0078285002e01fc30b82490eba1b3c072875303a22bf41d683430592055c57c42498bd60f9c0e886c8837b1b2c3ca81d10bd502ee05d870d02ba036c351801b002e021c0de871b064a18dc12986d6837b036c30b870f03921c7419383ed049206f20e6cc7902bb02ec0ae825f04fa1c6a0aec27d04be07343c18089074e1cd40ae87030a660aa43b480b519050aa63c1828306ca32ec288855f183214fc3c2415d82ba073213ec0ed0399097e0e6808901761a8c12f827d050606c4626871684fb1c3c18f8bc50c6628d4304863b05520e7c02d866f057a032428183590c9a1c5a12fc3e1113a162a12cc4bb04aa15e20e6c1cd0d46022405d86970d521adc1e4839f064a0f94319863b073e070467486b8839b1adc162808901761a5c35186a50a2e0e643b0854f0abe1ae40e6857284930a0c14382f6841301dc56d41cd89761a3a0dec3fd0816129c38987230d2e1c7403f848d160d020e04187ca8113022416287710ec21e342a7850c81131a8c17d801b002e02240de86af0efe1a8c19280bb0e3e1e341e48c390c5e17340e684b31976157c1818790839b1e345fb87050e8214e43c881c78abe09b41c741bd8d4602ec38f877f08de06f40e0c3dd0abe30f20dec79109761baa0aec01b002e02245fb415b8a2e1da2072c7790a2e1e5205dc0bb04be070407281c702b6036c1ae8283050a0eb4601805507da0b220adc1c1039a0eb40de80e50d460a0c14280ed0d560c9c0ec83ed058e0b24236815d02b6330a0e6c1c7017606f412f80e50ef61aa40ec8cc50dbe1e120e3c1bd04be039435181c7039a09643e341cd81b209242b141c78176003c00e801b002e071c34880ed0e05071e05d81bd038e1aac076877a838f03940e0825f0176091429981c70bee18ec51a81cd01da1e0c18d8a0907260b320e6c283050a1aa41d6882b05ea1e8a05dc1bd04be039435181cd0175071e0ec827c81770c940e380bb0e11071e1e481c7066a17920e6c25f073e0394351832507a218bc0468c850c7e08240de878904be0e7c07286a306460f4431c85fd039a1a3c072825f073e1a8c19183d10c7217f40e686df0de9073612381cc8413097c07281bd03820f242ab82830892144428b8305066a1daa0dec1bd04120f7c36f822506a106f664781c10392039438a81c1039208240de83ab0ed2039412f8783079a09e441789ec86bb07040de83ab0ed2039412f83a70c861aa20dec0e504be1a8c0de87850a8221d407741bd8a5e06f4372420984be0704072820903921c0c1d38783063714cc14185350bee18ec60c8a090a220c143b4420984be03943518209189e1c22104c32501770914299839f07a218bc31985e30c7628d460c80bb0412321a182c3ab0c9d09c628b827083930a0c0078285002e0eb42dc834903910bd602a84c084bf039417a877f0d46070412f877117de18bc2e683050f2215641258c9f0dd50c1607282f50efe070412f877117de18bc046863f0d5e1e340e386df0e090bd607281c10d46097c3b8878d079a0bd4339808d0c7e03b435742f58f1a155c14182870ada1224076835d06860bd20e0c30503821632182c0e5060a070407280ed001e005c031846b0d46103c1fe82c5072e148418d86af0d6e1aac352805b08aa145c530431b8c7e16fc2d380b901b20924190805b00fe31b46018825014e13643c341c18382161c18d435d8eae1e341b786ae863708943b3430581da27dc34e41c183821d343a78c4f0ea1070618281c10d460e7418d862f01a63274318859105f631843b242fb81021baa0e0c3050382336431885910eb20f241ae41c1860a1a8c18f839d01ca0bec1e983d10c7217f40e086eb190a275437a82490da61a3a1e9c6a3063e1b0412381cb11950d766248756860b1a8c072832100b61b9412381cb0102277c2d4827c859b32c43b441c980c20b22072c741059a1cd41cf86a3064a039435d887d07ca18e42c781c8859b03b407286bb0e821a8c34d807f074e24a212fc3ab1961039635182cd0e7a03941ee825f0e820a0c14287450aae0b143988305089e115439383ad058e0d0c395848d06b90c163a08745058a1cc428b83cd0aae0e9c193856b060a19f433c83ad0c1a18ec5298726860b0e9c2b582710ce614ac1ba8533011a034c5bc83d30df2031434d42c5875232c2138c56b0b2227d212fc2cd0e7a) (ReplayFast.packedGroup 6 0xdba273c9331272145c49d447f8b8611fa041c265010612ec5ff44dd951e07ec56344d98aa21854148851117ea19e2264c37311c5130e0cf8458897b19a41bc814688eb15442ab896c8883269c246898486770f7c19d43678426140a0dcc475008211040dc8119183a12f2133c5550aa6099c29885470ad217bc20b8c2a860f17cc2fa85f701a6164431d88d3060e0d9c1ba8c148983024c57b44bf8a66061a10dc46910b9061e10d854881c3061c0c780e0851f106c14744b9827233aa223c55f088d0bd627482f48827130c25f84c70112104a03ac02300e90aa619982a8895f04e447744ab847e12aa217c42f095d12de05a8620814710f405144a98b62251a253c07b00fe315c4ed449d832a1fda24cc4811979124e2af8bf7061a198a12cc54709ba15a2040c08104b10ede4fb881e84b312ec12a81cb072209644e485f306ea0edc57842518a8203141378bf904a1122e14982fc890f1d246654483817228ba16ccb910b6905be12a816e85a30b4416c447b869e170c23d447f88f212a221dc7af101610ec400447184aa095c3de446f8496095c3eb421784aa092c3da405380a6085a1c8c2551851096661a8258867f072c305416f83960cfa029c39102de014a236c51f13d511ae252849c88cf072c0e8886a88b30ce431a41738a82157c135817288931504137856e888f09b411e44458b26220a053c05b0642029a1b4c3ed09fd0cde2fb8379107109de19b82ab08ce132200fc7790eee007a128c465197e178423040d7843a306206ac251074209e42ce83b3111500fe4c088e9007e1ff407689c3039627141d08277110500fe14b88e8804b02e412b855108fa145428e85f30bea17dc2cf8a2f011a24442c88a3506d214dc06a80d719723324068865908e200fc01280068877057430f862680e701cc1e1442393c60f0a20ac189149d102e4e08b14836f2ca45a681f9177d06a60d48af3036e2d8a202cb1f175a07f45cf41a9834a06a4575433d874220da0c2c33d171a16640c28b5287cf07fc5d143db95122d040c78b4a873b2b940fe8ac6846b08d41ce4137850a0a1c1878088826b0f6c09b813514150f6e500813f15390f4e5028a9502722afa1cbc397161d0d362018543105104ee09d834c8797060458f43c7831e2dd21d2cb19171e07f45c1439d96362c5c0c78a7887372e04559818f173508d611a818103122c8a11aca7b03062a020bcc23502f10d361a68187830e06444334187950e061c551439786ba060c589439396862c7c0fc8b9e86df061c591435d96362c5c0c68b0c812b06fc0508095198d0d662ad85050b09041620f810486a3157c11e434d82762d145bf818515810d2e1e685510a5e145c6008a08867f09ec2f985fb0b9a192c3d8433d8b3206240c88b3a86770c340754329932e034218fc3a50c1228d423f40a389a6028a0b9c4f10b0904c60358131030a05ca18ec39b18f50c460f2890e8617206c19987f6860b146428f891e85f72c0425641f786aa07da06fc0df18c90bd623b8c7485bb11d415384d9087a17742f884bc854f06ac6504133883a04cc21f845a851b0adc14642a186a60d3c610423595fe307c0c08b8c82f32bfc5d4413b8276062c0c78181167904ee0708a8f02fe2ac2070c183031a2a12013c0270572172a028c31b1311005662d801505f603a4077833d07d60c7c278858303c208fc139401580a20052042c4fd0695014662d80510b1616342bf88fc80a3316c16b833900a2162427b82f8802b03a400a827501de014662d857f063a160c07483ed061e0efc028401585ea09ac2c482d501d2337400a8cff0a49005616a84f109ee038417a83eb07da0bec0748cdd18b6005467f82a0802b04ec19483db087605e41df82df05ba0c2c0428015009a2ff20bcc30f046a0c72070c2f5046a0b5462d80e919ba0bd41f5833f09e213dc2688c4301f219041f6826b044a0ca417d83db037e090c03d831d06760a9c18783bf05be19241c8852b0a8614f421b84130c9e105411f81dd181604b40bc886304f617cc2fa85f9011a173460b85a7060a15d41dd80e110dd0c16188830513cd0c4628d831082f30d341ac817917c62f945b98a6306a22e6a0bcc17914ae2e545b8806b031205ca1accaa115be2b8c5078ab306a30ae4477417982f228ec04e8b96869b2f845ce8ae702f22f9a19fc26b0b110cee49e8071063a0c3a19ac34f07850ca600b801b01090c8e14b8900863f22142ca82df10750c761ed838306160f0a18dc301139d0c4621489f0860b0c4418289c719be2712188c7f10b3626da182c32b18a90bee27d81e1047e0bd2028c05105be021217ac0e918b609cc17d80ef060a0e0c17a430581d2316c17d827307b60c1217dc0e904e6316c1df82df05f60212182c57f07850bee0778051809a01441f583db0b020e4217ac58307da0c3a16ac0e901dd05ce23a81b9185a311c0b9412b841e04aa15ec86d057a2d0c0c08b3a857b062c0c28b768073022416a82bd067e1b6c378833b0dba1bac01c86e5073e0c641e483e50c62305c17a86e10c6628d4304863b05f619d2181c50302e90bee16a8089057a0cfc02d86da857b1bac205840f080a0ff437680390dca0e7c16a82c70dea02241428287061e12cc44185d3069900e604482d50b0e1bd4375852f050a0a1c1a0830f09660ff43788551069a)) (q (ReplayFast.packedGroup 6 0x185c4de40c3810e154401380150b0e0fb407680c3018e064c40083cf052219fc2fe8cd504f21ebc11f846e818f15440ea80b904ae1544063823f0a1a00fc15788ae83bb27dc286895a818703b41ec80c3069e0b1430a819503261ab43fa805b03ba0c84405837118a2116423c8cf883bb28fc0e587bc8327095c2a8848308fa0ed40c985f4818703b42a880c303ab143440940c38aa2095c286848308fa1dbc3b680c281c32ebc55c809d1479031e3b189f712b5021e013858713e203b440f81e311fd01be03f8306804f03b41f583ed0b0e0f84013806f047e01f4131807d074e0f642a8815706961a04681824304ae1f0c3e981d506c2185434184d90f3210d44448505079e0cd4063835d00e20b5c043406f804e0fac1f680150b0e086c0ee825d04360f641f089f701720c6c070887f0d9e1b3442f84970486093c4598877069e0d8430a868306e20a74444850503da01bc11e41dd8b0e0fac0ee821b874e0f841f181d102ae09fc41185f701720c6c51a8c25137e065433b89e8804f0fac1f6858707c2009c10d823f04a6098e28c82630fb6155c286881706c209cc0e587c084e71f6c1d3827f030e17d42fb83790b2228d42dd8c25100a0a4c298426393ee02e418d8497094623844af82fd12ae0a4c30b894884a714bc2a882ef0d02329c2cf421b804e0fb41f580150b0e086c129825d8f6633542fa85f7182e164431d8a350a3210a46738503102e2014612836105261fe2129c3e1052e038c070c3e1063633542fa85f70b2218ec28c85690a8e122422784ff05fa0be424082db0f2e038210dc3eb03bb0f840ab82ef03a2038a013c587004e08fc03ec07d104627dc4b7407d8d02166c3ec402787d60fb400a858707c20f8c03e802709d207440ab882306520c6c2538af5039b027453441578bd614fa03ec44f03a209fc2fb863b146a152c1bc852f184a322410d89be804f0f8c1f0836909660744013882306360bf417c848105b61e5c09d402784fe17cc488853e802b01f42c38157004e0fac4d680ed002a1f9c0e681db10aa088c471805904ca291a0e6c07b135615441318913002a0904286899b0c2a1a0c67b856103da24da0abc0ed02ad05a6297853518cd055e03e802709f613dc2c383e10116337466d845902ba33fc0ab415d8fd6047c4c4415787c214bc0a4c1490fc618b43ef4149823e02e41bd803e815b02b450340df8fd2209c49d407d804e13ec27b858700fa03b40df808b19b6037c41089bd00b6094a06fc1bf08e205242a8815703b6037c13d87af0bea164431384591001055e0ee823f044609cc523805910b10526012881e815b1054519407d81da009c03d84fb09ee06fc2c383e10116336c03e80ad0f821fe402d827f0bf2169c4ef832b18e62012056c11f18e6014203ec52f0bd602b417787b9074601f2056c5eb0a5e1efc3fb82550746148c288861510d101f628c8186804f13f427d84f709e2161c01380ad00f9020e1e684ce80fb03b404188e3135626b43f38551017201f40ab8991099a0c4c4bc81cd00b62862041c0ed07c2020c4d787eb023e02e44c48c57132a125c30b899f11ee25f2041c0ed07c20e9c041855102921464286888d0fc604f426c8313079e1f7a080c5510a5e09740b48a5d076a1a142c881010522056a0a4c52f023e02e40e788db18ae0bf446e837b0c2e237c14988d8810714bc47287e9023e073c4c383bb18ae020c4c940ad872213f401381db09f613dc27881bf0b0e0fac07680ad00da037c3de88210976016c40584cd0fe9037e191802588e209ec2f985f5011a17341b985910dce1ba447f80df076a0092061c5f5076a1644012c025020102b6056853f10461ecc02d83a70ff209fc60782cb0bea203c144860f182e05744028293102e145c1e6835a815b04dc1ec83e1023e17ac0288c5705f20bf41df82db00b627dc13f82970be6239c37988f111ae02340618149052a01fc602838d055a02b416881ed11990e4601381db09e206fc2c383eb01da150c12987af0f7a207c41083910e5a15442fa880b0b220c4c313880084a710f4480807d04a6170465c4543865214fc411827f0bee18ec51a817506f2140c50485110cbe205a29fc52f074e061c288865f10d10ca61d380b90651009e27e80270a7d10f605c825704f617dc51a843c8a7f088c5258a070126285a21ec2ed19a10fce3f082c112fd07364bc832b1309064e2c88290827b1f843f584bb0f6d009e0ee819d032605f427e84f1004e01b629f8b09013a29d2013c4fd09f613dc29e802700da176c6188097011e2b6c5468ad9027a0732013c4fb09ee13441f9809d14ca29c4539813d082e10f401343f389fa13ec2688a6f15d22c1409e805b07e514fe04b808f15b914f629e8aad012e299a29ec08f013a2bba147c029051d02ae05581f08a730cb4426417782fa05da257c915189e2412054c0bf0151043e0048538817f0f7c05f406f80de0136043810f009a021a15cc2b9095d000e23981a518fa000a08cc1a5023114e61fb81268a6f05f467945358d0e14ce31d8c2e890b1214671431b8172047c2a6831a8a631fe43fa86810f9d14ae4bc861713210c4618889348a3f27dc4b2451d93c2260a178c2f10785145612387ba872f0f3c664436f8fbe12343f4435d8fa2201207bc3fb01ed09c6297855104e105fe1cb835d02fe) (ReplayFast.packedGroup 6 0x61c1f68175048205f417181d904fe17cc2fa85f701a6305c2c8863b085207040ea851903ae234c2818147185e151c2b483750146122426d863505fe201c0ca87ee83ab204c0ca8cbd0fea0a2402d8333063d07060ec827f0bea305c21485f7146a18ec2c885f305c627dc05c8c25032614640eb85470ad2028c24483b905fa18d44a982931281064e4a2819512b505d611f80b305c6076413f85f30bea17dc0698c170b2218ec3048429032605d428c81d711a630bc2a382a912c615a41ba80a30f4e136c17f4175902605d43d7419383b209fc2fa8c17085217dc51a863b0b2217cc17180b9184a058428c81d70a8e258c2b480a309120ee417e88a30526224a0b0c193032a22bc0b089d2832722640b089b4830f01a400a858902520fb40c34169999e05a20c3c19302b7076413f85f30bea17dc0698c170b2218ec30484290382061c0ad803f0d3e1a8428c88d3185e30242a382a9069e32f42b483750f8a134c3f6829b09b609f417f87fa8383076413f85f5182e10a42c883e113ee070408f8ccb1606256a0e0c1d904fe17dc51a80b9184a27dc2fa8c17085218ec2c885f302b600fc3898711127e14646048547069e31fc2b4890709a609f41dc894a832708fc25681d904fe17d460b8591085205a436187a5199a1eba0c3cccd192a1f5a0b0c07f064e17cc2fa8161011a21e42c88377030e28b20bacb0312c505a60578963160600fa0b0c07f0be617d406988790b22064c108412981da04a209fc5190b9104a6104801502d207040ea8069044e08fc1f681cf01ee0e9c09f8459025212243e385690426339209fc13f0faa20242ab850d102206543f9805b064200c65138a2103f200c209fc9f70172255424b861712b206544a1412985ae116426182f70912068425282830ad219f433c867f025218ec2fe85470a0609fc2278175027e336c42b840702c2048423589f306a63142113c2410f5a02cc05c88a7092e185c4568195112d0826034801507c207040f1823f07c203dc0f683cf023e1f5428a883283db25344fb87fe83c7188c3d641d5903a22fc4fb823f12d1070600a81c10f8e01a40be824119aa17d42c881d50b12087c1f683eb039e15a424482fd05f2120416d8185046608dc0aa85250d061e5c1ac41d5839e17d42fb85910c76339c60489ca838301a40be8241002a03b40e080b307da16240e7806f80de12244c6856880df0bf466a85f50bee305c31d8a35085201bc40c88110a06065461287f280df17d460b84290bee28d433184b301720a5c612806f052623ca037c9b900de26ca059c3d906720b5c31a82f705f60a0c20680b2839f144430a822683830054034817d095a06f424a81e103a2326a0dec7ff052e23aa0c9c3b11981061e1da8cc082d300542b8858882b7253c4fb880081ef147c40c406981da01a406fc81f052e23fa059c2d70c6a0bdc07b840105f610c41688477070614a2057c32f09220822034c01501be015e2c483d907c20fac07683a702b605a435b86b30d6a1ac4401862d03b20cbc40a827f069e185434185f30bee144467b85010ab6034c31d8a35057616ac2a385030a92181c19a81750fee1f24228845306ea02cc057805718fe09f440682e10cce01a425a416987c2047c05c845682b7206c08f89cc8203115402d8333057d037e02f801501be08fc1f180ed0202157c1ec833505b60ea41a78c51047e0f8c0e08615053e0654341851107fe14241d381d104fe061c25f85f706f228d461289170c92097a080c1d104fe17dc31d8a35020204f64378815016a181a080c297191602d447a40df81da037c00a83ed0c2a0654448810113ee206c3fb830b00b6115452c410192ce12a43ec40df802a03b41d380df13ee206c4378815016a076426f8379030d037e4b387d912ba02e40ec80b509bd017e00a8588804f1f6c33b895e802b009c02f801501da1f9a00ac0270b0e017c4d689ab002a037c3b1899b075226ac4c283cf0aa2185465e8291051219cc33e8c630c2224e411f805d093210bc341849500ee0bac28481bd0142283206fc9ab068e1d8c063c99b069e18540ca88d518a214aa02fc0270b0e017c1f080c701da0572063c0c701da1faa063c347135e21c44cf834f0c2a06544be88d518a2185c4ca40c38c361fa202fc0ed0a5e009c1f0805f047e030c1d380c70fd21f7c64987cc818f14bc08f8827125d030e02f80270b0e238406187e9074e146409e888c8187017c4708347047e14bc01383eb010e030c413892d0c2e24c202fc52f004e005402e805f018e1fa43ef8495072e14cc33c40c787c20e9c297811f0172261c0a48519185e223433584b3025218546448c25085e21344b8846906d1017e013805d068e092406387b70386009c3f485510d320d1c00a83eb00be04043ee87cd00b628fc190850d0fc20dc43f140c7804e005402e83d907d6021c2a880c701060d3c24c8683197a12ac2b082f30275031e2978827039e233a041c16904ca0d2c46f405f874e1fa42a881950fc6056c02f83670105030e2978195074e209c05c84e71266017e29783d5079a017c2278270810f14bc3a2874301be02e41bd899d06e206544c9861712f5009e01380c3010e00542c383eb01da208405c89f7092e25b44f3823f09321a0c30a88c30a120744063842f037a12544e740c78f221e3c1b8819513b2))) (q (q (ReplayFast.packedGroup 6 0x123c418856880d3112c4cc4063802a03b402f8027004a01543f287e70a32018c3f18195097a1f72031c3a7079a01ca02fc027004a005402a83e10b0e03b402f815d00d202e4037898500e224e403188270b5a0bb2038c025130a08fc02e8495072e1324339406f81720e9c2978c4a80d31f9c3ef83a70a3216f202fc0ed0b0e009c012807d00be01a404181d680d31d8c4cd4063823e318c49c405f933e21c43f5404b87da02ba013c025004e0f840768068804f009400a802707da0fac07687e900aa1624025805780be014629d8682809702e44d583a7133a218c2928613016a0ed454184c11665009e01283e11356009c07680c2804f00942c389af135603b404387e8804b014402580ed004e015c012823f02b5009600a80550096014402b8063004a12b422583d707da17d42c88169113e22bc19780a280c70f5c2fb863b146a018a02bc0ed01be0144012805680a3012c0768025002a01541eb85f70c7628d406480b500a2018c0ea89f7017230940c9823f01660582031c519060501461eb85f7146a182431d8051103e279405c8195184a26ea028c1d90652040424e813c809700940e7801500aa009407683e100a2012c031814701ee07b41d383cf0b7604a46404063802a015401280ed07c20144025823f03c633542fa859119ce06f2028c02501da009c00a80550096112c1f581cf00a203dc2e487c70a82017c4ac89f71021017e32a8195008f011c0314051804a009c0e783ed002a0154076804b047e02cc1138cd500de17cc3e3808d01ba20644eb8c048097206c4f789f70652259c0e8823f07c5009e2c4802580a2012c2c38025004e27dc4b64027804e012c2c3802507c2047c180807d13ee257a028c3eb004e0054076804b00be161c012805510421f6c40b85190caa01f430a868300a2303428285bb00fe19f405b89a4804f03b4025805f0b0e00941f0835700e202a41f68026815311d40ee4027879a0d5c12085190732047c18088ed09460b4c17e828906b6187431283bd0872009a039c0b50852033c25b404b81da08fc02f8587004a005402a83d9015201440258341089601cc1a783a90caa32c430a82cd06c21a0c1ff8cf705560a642b085090a0a127c29382df0c9217fc13a823c80e7205c16089e680970f64054804b069e01cc1d4805f0b0e009402883cf01da08fc30a86830a221584284823d04860cfc13d85f50b220a4467383bb11861cec3d940a9809601f600a83a90c2a0d84341819500fa1992025c0ed047e017c2c38025002a015405488171166012c4f340a980aa112a038c6531041017e2c3802500be25bc4fb80ed1045017e2c3802513e2005402a823f07c603b4411804b83a20ca2012c0ed004a01c400a804b0aa211bc02a80d2809701c41db896a804b15c42c4805f009603b4038801507d6009432a86830c2a018c03ec505008d017e076823f00e2005402a807c809703b411f8071002a01541ec83ad03920d2403e8551004a0d3c32a83610d06065430a82990586100c20884090a0a2954025847108ce10f44e48315087500962a8823f00be07440128763102501f61f1881f03a210f2038c07101da14bc2b8807d0aa2167c076807104ae085a038c57101da14bc1ec83eb02ea15440ab834f0c2a1a0c2b08509095608f4121859e80970f6403880a8808f011c02584e082af154411f852f0696167c12b87a903a2055a0bac3eb047e086a0a4c54f047904c61bc8b5881a720d406940dd81ba3352094c379134a19f206ec3630f4501fe0ca807e81a709e419b859e818f0c9c1f8407f87b232f416682c30a4d01a606189aa80bf1434457404d949a2f5c5678b8b16a204c45b6401581da01a400a83e1009a26a44d387e50172047c4c185190ca626640ca89770c2e30944c785af06720b5c2c8865a809b0fac1f68069009a08fc02e801507c2074c02f89ab00fe030c0ca812880bf01a411f805d03a600541ec848f00be061c0f081c080bf01a411f805d091e074c02f801510c605d42b4821f0cf6198c0f784b309ca08ac2718333064e113c04580b319b625c2045c98b0ca62642026c05f00d200541f683eb07c201344d580c300fe18540ca8511097a25ea03fc8630a4a267405a8a8314460274599404d87b20f84026808b069e32c423d861506c21a0c28883ff19ee0a242ad833505a6031c25e814918fe01fc3e687df06de0cbc64a83cf01a501fe16983e1023e24bc2cb80d9121a09f44bf82e1064e01fc06e8071160d05264b88b370fb9031e3f38939088226142b4832f079e19cc4fd86928117022c0a48379092e231a045c93909aa266a026c3d9018e01340ca817510c61494111808b0ca61f8a045c0b9092e1cc439782130116262a109c27705ae0d4c67d420995be297c04d8bb8809b0f641048211069e18541b086830a22235429d84bd066a0bcc62887dd05a60b6c4b980d9009a0c9c03f80dd160d084643184bd0ca625d2063c7e70172125c0634209925a24e428c84bc825304a44bd415d82ba26b20ebc7630fc507065db8ac1013a29020c3c34f08fd0376193865d0cc2140c2a384d301b9022e193807f01162c2a0bac8630a4a29445e9809d15a5028e2468591090e028a0a3c965129a047c3ea41298666016c0f08a3e80d303b403440d38c3e0ba2051c60f0b221d1a039c23900e501a60948069002a) (ReplayFast.packedGroup 6 0x2e2c5ea8189159d04f600a88fa81b7036c09bc01501dd04c60b880f682532fdc2af86c501be0d42091c26d0afe0bc208fc417087e04e422d4095812a331c0478abc82072ebc5b281b516f504065d88b67036a2dfa07fc42d09fd003e1aa8b910612003a05ac17d05e9016e05a805a81fb05f461f404382fa010a07dc17d029d03e60be87a081ef238402d40ed82fa302a072c17d1919038e0be85fe81bf05f463840dd82fa12c206cc17d18b1035e0d0805a81ab05f462240d3833e016a068c19d00b5033e0cd805a8197065c02d402182fa0082064c17d03bd031e24d805a8187076c02d40bf8946016a05ec1a300b502ee081805a8173128402d407b835a081a039c07b00e5003e00780be816f003c12840b5801e1062059c00f197d029e0078220814b003c4f9404b80962a42042c305124224aa023c3a5008e0212051c015014502265c18b3b03f22c62023c1fd008d02161e58a7c81030f1c552407f965a2f0c0fe8bda8097012c0c88bbd0316012a03dc18b03222ef40fd8ba080e7012c26e81fb031a2ad2025cae5031a2b0a023cb49173d00fe5ae818f152500e65ad8aaa803f2d9c5d9828d1775007600e873f003a007c3a183e118f2313c34c804b0b15007601c801f007e01cc121807b049609542a883c90742309c02386310c7214442c885fd199209fc24481bf003a016c11f86d480f70e8403d85190f1d01ee07e80ff084e011c0a4872480e7007c2ef8038807f007c01c803f0bbe15c4121807f00f61a54039824d0da901ee122824700f61a3203fc0fd01fe0d4201cc01f00721dcc626878a807300e4359803f98f2007a01cc0390e42007c20880fb01fe00fc06a870704d2031410c837f0d0500e600f83a113ee0174359870700721e4c340878a80f700e436840738e4a00e437b403f81fa03fc2238792803f005407f80fd0036007c01f86a7088e1c643c080390e020dac3be403f81fa03fc4fb87190abe08f413586e30e0202f417240398a8203ec07f826f018a086200fc0150e65007607e80f901fe01fa00dc0150b15005e11f805a801f003c1418d0106c9003e00a8089050e0214059800f0e8a1d04398872b0a2e0b24393858d01e2162a007c03901120a1c142858d062e021400787750b1a2fbc3188c1701661d6419681cb016e01ec0528861010a029c28782e70101003e2c680b901660214007803f0a2e0e7c044888300e618bc31886fd0b9a164405d89f90eba1ce4389400f8b1a021405c839f016e022414380b5026e254418c83e50c5e173405d800f10c2021405b839f026e0c641f286330c7618c42c885bb1832005c16487170cc61bfa00bc70f0cc61bea007c085001e007400d8017003e039416487528177095463340b5816a022205cc58d010a1dc41ca80b30eae1e340448287110618bc2e680b912a21d3c43082c88173022425984c70f22154412a857681670224059858c816f0f141e48774810b1634042808901670a0c0538880810b1da43bf80bb0e6a103c1fe852101120a0c14387550b1a00e40e5858b01e20b1c3a6808505162ed2053c58b09ea0b1a040c40f07fa14845de858b09fa0b1a03fc17f167207f459f406396822d1c0fe8b0e80b7016c120405d848a079413c85f30bf617a432580b7184d016e02d83e101de01741f1805b0742220c31c85fd04fe036c11281c300b60e8444186390bfa09fc03184670d7e1af41d088830c7217f413c86330c7618c42c883c9185e14646208bdf04cd01ce1cf80d71205018e1f1806300b60e8403f406380ba016c1f1816f10d5016e00a805d059e22dc3d5806310e60f8c26580b3074e087c672851900ba19b42e485fd00aa016402d84bf07ae06cc44a81b1037e22d4234807280c7018c05988b70ca60f8a031c44300c62fdc43d406380ba018c05c88b680c7110c43d834f00c6157c62888a50102110c43d4081869e01ec02e80e30386020413f88bb0bf2018c2d38195014e225205cc8bb01c60bbc1f140b7876a0ecc11640b59932162a059c05d016622ac07687a901720b9443240b380ba0e841f188830c7217f413f81c310c902be057809101322b32057cafb013e29aa054c16302cd028e296846d13b902361a2848a811702d419e4087824a048c201823a80ff220c10e807e810732241bc8c2e80ff14bc617407d885a3292028c37f00a101ce240816480e3242431e884a80df135c15c4069802a1632031c3df0925017e09a83d280af06ac16e404b81fe03f4223870a808f0f24222402784de16da012ca13142207e450a4015804e009400a805507c2017c02b8063017201a428e806f079e047c39f87410196266c1a783a90caa012c49c855701b2165c1b689131322150413e804680df02e406d8055130a1cac39480cb074e14642e484bd007e03444868971069e0ea432a85af0b6610e413e85910b4e19b41f98259018d01a602f8588809708fc012805d095a012a031c05700be009c012801500aa018c07687e70fbe0dbc6668519074e0f3c33e81310bcd018e07687e480af017c00a858900c60ea402b406380c602e40138025002a015403480cb133501a600a8055004a009c02f80690422009c02f8063004a218c00a805500d20e9c03780b9178e16241ec83ad068601c43978731126621441098923011501c605c8055019501be05c8027004a005402a823f00ba)) (q (ReplayFast.packedGroup 6 0x3ac224804f0a8200041ef801d0016005401c85850782301c00c800d172203c41d7800f00a6030c27f403987be15f42638423067500d60f981f10ab6142c009801919221612019c1f702e200041ef800b04de160c03c812b03e607c409183fb001a00cc0b182a5017900ce03481710a4a15c4268800b002a1084068815b009a01ec09c806d037214f2018c015062100be00a813d11f223441b588c880530f241cf83e50c6218cc2c8863b0c0a33c44824025818a09bc3628a4501d5008e1d0805c803f08043ad8031041600bc00f8025005206245ad803f16fa28c409c802280532a5402f8abf15762814011c0410046317a012c18f0069007e3ad801f005204d40568ab115c22b5c5068a9f034e00e200dc235003601d4014839c803708d401281890306006a012c39b03fa020200fcac11482040400f401b956a2b0c0fe8a7a80230bf418684fe80170054077800b002a162c0088c5d0b1a13b41ac84f900ca03a40374011801600542c5858d09da004444480af043d002e00d80150016162c2eb858d0446087c05b80ee8017002c00d80a702a9004621683f90016006c00a8a6d0b1a13e42318465000202f400b817b19c60044012400b8036012c01980fb001601dc0238405031e01fc27981988097025c03e804b08560a84444812101c5012e00d815500b601cc025808b00c501f60438065802a29b202dc4fb02b2032200dc0150036019403e8237046229b42c684f909da13cc44381f5001a016c043407d82e2019600a858d09da005c00d801d00ca088c10f820b016602aa032c1370036005c00a858d09f229b4000806f09da03a403280ab010e15ec2ad857f0aba07cc03e80c080cb0074058857b0ab615fc05981f300ca0302058c1f707ba0bc2057c6c501dd02b64fe8ad503062aa2055c58508c226c2053c0d1021a01dc0538a1f01362c7a053c07701a204340538a5101362eb2053c0d1021a07f45cf809b148501de03b8a7c813316842d285d103d60fbc08e408f82e208dc09d408b87b607f453b818f162501de56981fd158901d65de8b2303fa2e82019c15301f900be1068143013100a60c0818f17362c6c3ad8b93084a07f45c68b85006228e401480fd01322e64100820d00662d84300843f0272041c6514029825a054c0a1814b17322d845bf82b7087e00e403b81c508b500264298325001218d44274021878a022a004c53910a5001e0c2814702f2001c0a680ac800f00240bc8185000e00a40c48b5f028200841fb8109011e2bb2014ca97028200840878114800f002401780290502105c0c280f3087e010410380230236080403a8aa708e606d40b58ac901ba001c5624075801200bc0bc818900ee12e407c8b88805f05e40c2802f0312029c5c3402f82f206140538aca8047175431585cf0c060adc3148491023d00260bc8185171a2b4407a806b029a029c0568bcd056e008c140841b00122f6c0178141165a2dbc02080ab0b9e01d430180b1051d02ae020843f01ea046c1f4820102da03645e1800783ce07a40034009814e2f3420d85110156008408a8b2d00fe0fdc00480330132180410081070236049c5b740ab856e0a0407a812d02822dbc21f807708ba146c289828f0c02041c1fa816d07d101de323860300ee18a2053c75b01a1000e21f8002808f011c1d280a703022eb2053c04715a5010e0e380430abe09b42f686c70cc60e24053821f08660af204cc115004200340d7409384de04a203ec14500f9021e09d80bc8007060c001407b952e2bac0498b6a80df02bc55b8af301262e92033c2b108be113202dc0d50a6e03fa01bca7b1642027450e400b81ca002c67b8177086e14242838171006e005411e821f04d6162a01cc3e90baa18ac21f841b056e0a3467e845a803f01dc00f403781ca002c01b817919ee05da01bc4370a0a005405a858b02e21b1c0774035830600fc01c8aa9155e01ec501403182a200da000c137000200c403480b9018e007400b802d01d6006c05384f509d216141e08c07014a13145c8402d818a02aa000c0310002082c10f4001806208c4095809701ae034c0af8031012e035c069802d025e0002016c20f010d000604c801b0afe01a427484f5006208c404b80bf09a2033c06b80d3002a01bc06d86c503e2004c006810b00b600b4000803502660acc03340db81b631e40a44099803601a40188117046202fc0a7826f026d025e279806880df01bc5a840958dd21464377406f96762d0c54584e90b1601ac5aa857100ad00d6000841d005a04cc01a8bc9179e29240378b86806b0adc15a8a4a805b2dac5b1809f152d000620e86450c8e041c2e38035005a2fa404a8a991556000421f8118812b00d40168aba80b72e9c5e58acf171600d4035809f0b8a2f4432884eb054e2f5a018c13700b601a405c80cf01ae034c00a888f1112005c018804989d21b142c54031843e0e4c0448031024a102c0d284f3025e20f441f884710820dac422403189e60122012c025012a00c404c80931409025604b8094804b009466380a10399048600a8cac80b701a400e80d70036175c02d8155019e04dc2238b31043e088c062826f02420d32031c06302ba2c740fd8b2482bb07e41f3415b944a287c0ff8a5082af2f046768b4f165607fc5e9414f83e2003415141498f3e1e6c26a879881b7005406d879c828f) (ReplayFast.packedGroup 5 0x4dc003821f000e088c0048171000e01a400a858b004e000424280248003009c1378541018604b400080c5003a02f40a8814301760864001857d180e02940338b908007000405e826f018a150410c8cf503ee0804268801d00161b142778413067600e428082e3007a0034008800f000a082404d8adb155a2a6c56c841f0005003e17184d1013e02845148a03141a283c5058a0101ea11cc007401189a20384008802b002e02740818bb716ca004c5bd4017945228c45158a410027026461b401195822a8c54a8abf158603d423981b5001f10fc04a8104801b00dc0068a21013e27fa006c0a1013629fa004c00700d2002c00a801717ee162c2af81730cc6024c02480df011e33d409d801f0035001e00a858b001e01a40068051000e0d3c1ef8009024616142ad848518ee1a0a004c00f00d20034028800702e200040058011048609bc03c801309fe030c068815702e200540048279003200bc010892510b6258408940218bee28d431d80cd124e020c424401984f217ec32585f7146a0c9419680191206098448e80f71231006665a8071004624aa004c17100020054004805900320cc4196802112f202344c24021895e17245ef8511105a25ea00cc9a3121e04fc4d04013802a0c6427e80130032268c49a890f0062268428c855706bd00661d083d10c5e178c2f480190042244c49c81e5040a08a408881a88043008449d8bf31229008628c80288033233c4718c4f11c9004e00985d9005d004e0e58b77175606ec5794011801e01a40068051000e05c4000800b0b0a156c341837d07020eac075801109fa021c21b822f007604c432082d9180e00b403b40118782000427f830f0186034416c8ce1180e085404481b71952102c0da82031086290a007c069001a0144003817100020d3c1ef857d09e213bc12d8087001e039c037400f89de13c42c1857d07be002c07580390022011402780a8800f0d3c1ef800b002e1b1c25584e9000d0036006826d0abe01a41ef800b002e003c075838f070e13a400983c2801f003400b80690016039c00786c706fe0e141c58c13002613dc021401381da001a007c4e901be001a006c01902e201a4006826f018a08540fb800e801b01540b88525002a00cc0f88013001a01840618021175a2b4c0488afd05aa00d2010c015063a218c051808500ba242c0108736806705c42928015063a15c40aa807701a2032c20283a500d6027c01980a3146e0212019c15501960e94068840500162f645e9805709de2f7200cc1710a4a00640aa807701a200b6202809b148629440fe8a1e803305c403481f7005a00cc0758035001f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18115 : (runProg 6 (evenMask 217) (s18115,get4 s18115 0) p18115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h28 h64 h76 h78 h80 h87 h90 h94 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u128 (R u94 (R u80 Z1667 80) 94) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5289 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1360,(R Z6717 u70 70),Z1360,Z1360⟩,(R u113 Z2511 113),Z3632⟩,⟨⟨(R u8 Z310 8),(R Z5464 u96 96),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6913 u70 70) u74 74),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2719 113),Z3880⟩,⟨⟨Z906,(R (R Z5585 u87 87) u124 124),Z906,Z906⟩,⟨Z2018,Z7148,Z2018,Z2018⟩,Z2893,Z4494⟩,⟨⟨Z1098,(R Z5762 u96 96),Z1098,Z1098⟩,⟨(R u107 Z2230 107),Z7576,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3244 128),(R Z4702 u126 126)⟩⟩,⟨⟨⟨Z35,(R Z5311 u124 124),Z35,Z35⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z6758 u74 74),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,(R u49 Z2528 49),Z3710⟩,⟨⟨(R u8 Z372 8),(R Z5486 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1779,(R Z6957 u70 70),Z1779,Z1779⟩,Z2773,Z4224⟩,⟨⟨Z971,(R Z5696 u126 126),Z971,Z971⟩,⟨(R u8 Z2056 8),(R Z7232 u74 74),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R (R Z2993 u124 124) u126 126),(R Z4546 u126 126)⟩,⟨⟨(R u94 Z1139 94),(R (R Z5780 u96 96) u124 124),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7639,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3375,(R Z5208 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5330 u87 87) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),Z6825,(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126),(R (R (R u94 (R Z1567 u90 90) 94) u96 96) u126 126)⟩,(R u49 Z2588 49),Z3773⟩,⟨⟨(R u107 Z554 107),(R (R Z5506 u124 124) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1863,(R Z6978 u70 70),Z1863,Z1863⟩,Z2816,(R Z4316 u87 87)⟩,⟨⟨Z1016,Z5718,Z1016,Z1016⟩,⟨Z2083,Z7423,Z2083,Z2083⟩,(R u107 Z3044 107),(R (R Z4580 u96 96) u124 124)⟩,⟨⟨Z1203,Z5822,Z1203,Z1203⟩,⟨(R u109 Z2325 109),(R Z7691 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465,(R Z5234 u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5422 u87 87),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1589,Z6876,Z1589,Z1589⟩,Z2664,Z3858⟩,⟨⟨(R Z748 u16 16),(R (R Z5546 u87 87) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1939,(R Z7027 u70 70),Z1939,Z1939⟩,Z2859,(R Z4400 u87 87)⟩,⟨⟨Z1038,(R Z5744 u124 124),Z1038,Z1038⟩,⟨(R (R Z2203 u74 74) u110 110),Z7497,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u109 Z3150 109),Z4656⟩,⟨⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5857 u124 124),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2435,Z7830,Z2435,Z2435⟩,Z3559,(R Z5270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1383 u28 28),(R Z6725 u70 70),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2515 113),Z3654⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5468 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1731,(R Z6935 u70 70),Z1731,Z1731⟩,Z2734,Z3884⟩,⟨⟨(R Z931 u90 90),(R Z5660 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2029,Z7160,Z2029,Z2029⟩,(R u113 Z2928 113),(R Z4508 u126 126)⟩,⟨⟨Z1105,(R Z5767 u96 96),Z1105,Z1105⟩,⟨(R u107 Z2236 107),(R Z7591 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 (R (R (R Z3312 u96 96) u124 124) u126 126) 128),(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1487 u30 30),Z6793,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u49 Z2532 49),Z3733⟩,⟨⟨(R u1 Z414 1),(R Z5492 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u43 Z1789 43),(R Z6963 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2782 u126 126),Z4236⟩,⟨⟨Z986,(R Z5703 u126 126),Z986,Z986⟩,⟨Z2060,(R (R Z7249 u28 28) u74 74),Z2060,Z2060⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4558 u96 96)⟩,⟨⟨Z1151,(R (R Z5784 u96 96) u126 126),Z1151,Z1151⟩,⟨(R u107 Z2269 107),(R Z7648 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3397,Z5216⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5358,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1575,(R Z6841 u28 28),Z1575,Z1575⟩,(R u113 Z2616 113),Z3800⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5527 u87 87),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1885,(R (R Z6993 u28 28) u70 70),Z1885,Z1885⟩,Z2827,Z4348⟩,⟨⟨Z1024,Z5724,Z1024,Z1024⟩,⟨Z2092,(R Z7434 u28 28),Z2092,Z2092⟩,(R (R Z3075 u28 28) u64 64),(R Z4587 u96 96)⟩,⟨⟨(R u8 Z1207 8),Z5831,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u45 Z2332 45),(R Z7748 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491,(R Z5256 u126 126)⟩⟩,⟨⟨⟨Z194,(R Z5427 u87 87),Z194,Z194⟩,⟨Z1610,(R Z6889 u70 70),Z1610,Z1610⟩,Z2673,Z3862⟩,⟨⟨(R u80 Z758 80),(R Z5560 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1964,Z7076,Z1964,Z1964⟩,(R u128 Z2868 128),(R (R Z4411 u87 87) u124 124)⟩,⟨⟨Z1044,Z5749,Z1044,Z1044⟩,⟨(R u43 Z2213 43),(R Z7512 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3180 u30 30) u64 64),Z4676⟩,⟨⟨(R u26 Z1258 26),(R Z5862 u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R (R Z2460 u16 16) u64 64),Z3589,(R (R Z5275 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5299,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1407,(R Z6731 u74 74),Z1407,Z1407⟩,(R u113 Z2519 113),Z3677⟩,⟨⟨(R u8 Z356 8),(R Z5472 u96 96),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1756,(R Z6944 u70 70),Z1756,Z1756⟩,Z2750,Z4206⟩,⟨⟨Z936,(R Z5668 u96 96),Z936,Z936⟩,⟨Z2044,(R (R Z7192 u28 28) u74 74),Z2044,Z2044⟩,Z2946,Z4522⟩,⟨⟨Z1114,(R (R Z5771 u96 96) u124 124),Z1114,Z1114⟩,⟨(R u107 Z2241 107),Z7608,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5321,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1493 94),Z6806,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u113 Z2554 113),Z3759⟩,⟨⟨(R u26 Z469 26),(R Z5497 u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u107 Z1827 107),(R Z6967 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2786 u126 126),(R Z4245 u126 126)⟩,⟨⟨Z992,(R Z5710 u96 96),Z992,Z992⟩,⟨(R u8 Z2067 8),(R Z7279 u74 74),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u43 Z3007 43),(R Z4568 u96 96)⟩,⟨⟨Z1155,Z5795,Z1155,Z1155⟩,⟨(R u45 Z2299 45),Z7663,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434,(R Z5220 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5376 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1579,(R Z6846 u28 28),Z1579,Z1579⟩,Z2633,Z3816⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5537 u87 87),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1889,(R (R Z6997 u28 28) u70 70),Z1889,Z1889⟩,Z2840,(R Z4374 u87 87)⟩,⟨⟨Z1029,Z5731,Z1029,Z1029⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7448 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3108 45),(R Z4616 u126 126)⟩,⟨⟨(R u8 Z1215 8),(R Z5837 u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7754 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3501,Z5260⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5444 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6896 u70 70),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u49 Z2682 49),Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5571 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1969,Z7103,Z1969,Z1969⟩,(R u128 Z2875 128),(R (R Z4416 u87 87) u126 126)⟩,⟨⟨Z1064,(R Z5753 u96 96),Z1064,Z1064⟩,⟨(R u43 Z2218 43),Z7550,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3211,(R Z4684 u124 124)⟩,⟨⟨(R Z1301 u90 90),(R (R Z5872 u124 124) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u49 Z2491 49),Z3613,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5307 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1412,Z6742,Z1412,Z1412⟩,(R u49 Z2524 49),Z3684⟩,⟨⟨(R u8 Z363 8),(R Z5478 u124 124),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1771,(R Z6952 u70 70),Z1771,Z1771⟩,Z2757,(R Z4214 u96 96)⟩,⟨⟨Z959,(R Z5685 u126 126),Z959,Z959⟩,⟨Z2049,(R (R Z7217 u28 28) u74 74),Z2049,Z2049⟩,(R u26 Z2959 26),Z4534⟩,⟨⟨Z1128,(R Z5775 u96 96),Z1128,Z1128⟩,⟨(R u43 Z2245 43),Z7623,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3325,Z5197⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5325 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1501 94),Z6814,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u113 Z2558 113),Z3764⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5501 u126 126),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1856,(R Z6974 u70 70),Z1856,Z1856⟩,Z2797,Z4252⟩,⟨⟨Z999,(R (R Z5714 u96 96) u124 124),Z999,Z999⟩,⟨Z2077,Z7412,Z2077,Z2077⟩,(R u43 Z3018 43),(R Z4574 u96 96)⟩,⟨⟨Z1161,(R Z5811 u124 124),Z1161,Z1161⟩,⟨(R u45 Z2310 45),Z7676,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3460,(R Z5226 u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z5387 u124 124),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1584,Z6869,Z1584,Z1584⟩,Z2650,Z3829⟩,⟨⟨(R u45 Z634 45),(R (R Z5542 u87 87) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 Z1924 109),(R Z7022 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2847,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1033,Z5739,Z1033,Z1033⟩,⟨Z2175,Z7475,Z2175,Z2175⟩,(R u45 Z3121 45),(R Z4644 u126 126)⟩,⟨⟨(R u8 Z1221 8),(R Z5851 u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7761 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3519,(R Z5266 u126 126)⟩⟩,⟨⟨⟨(R Z272 u14 14),(R Z5454 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6904 u70 70) u74 74),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2712 113),Z3876⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5578 u87 87) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1993 u70 70) u110 110),Z7116,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,(R u128 Z2883 128),(R Z4476 u96 96)⟩,⟨⟨Z1093,(R (R Z5758 u96 96) u124 124),Z1093,Z1093⟩,⟨(R u43 Z2224 43),Z7571,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3236 u64 64),Z4692⟩,⟨⟨(R u26 Z1315 26),Z6622,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u113 Z2507 113),Z3617,Z5284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5290 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1371,(R Z6718 u70 70),Z1371,Z1371⟩,(R u113 Z2512 113),Z3633⟩,⟨⟨Z320,(R Z5465 u96 96),Z320,Z320⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6915 u70 70) u74 74),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2720 113),Z3881⟩,⟨⟨Z922,(R (R Z5586 u87 87) u126 126),Z922,Z922⟩,⟨Z2020,Z7150,Z2020,Z2020⟩,(R u49 Z2902 49),Z4496⟩,⟨⟨Z1099,(R Z5764 u96 96),Z1099,Z1099⟩,⟨(R u107 Z2232 107),(R Z7578 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3246 128),(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5312 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),(R Z6762 u74 74),(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124)⟩,(R u49 Z2529 49),Z3713⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5488,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1780,(R Z6959 u70 70),Z1780,Z1780⟩,Z2776,Z4228⟩,⟨⟨(R Z983 u87 87),Z5698,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2057,(R Z7234 u74 74),Z2057,Z2057⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z4548 u126 126)⟩,⟨⟨(R Z1144 u70 70),(R (R Z5781 u96 96) u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u43 Z2250 43),Z7641,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3378,(R Z5212 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5331 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1572,(R Z6829 u28 28),Z1572,Z1572⟩,(R u113 Z2602 113),Z3774⟩,⟨⟨(R u107 Z556 107),(R Z5507 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1867,(R Z6980 u70 70),Z1867,Z1867⟩,Z2818,(R Z4330 u96 96)⟩,⟨⟨Z1017,Z5721,Z1017,Z1017⟩,⟨Z2086,(R Z7424 u28 28),Z2086,Z2086⟩,(R u107 Z3045 107),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R u8 Z1204 8),Z5823,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7693 u28 28),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3467,Z5247⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5423 u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1591,Z6879,Z1591,Z1591⟩,Z2666,Z3859⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5548 u87 87) u96 96) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1943,(R Z7029 u70 70),Z1943,Z1943⟩,(R Z2862 u64 64),(R Z4402 u87 87)⟩,⟨⟨Z1040,(R Z5745 u126 126),Z1040,Z1040⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z7502 u28 28),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u109 Z3151 109),(R Z4664 u124 124)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),(R Z5858 u126 126),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R Z2456 u64 64),Z7838,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3572,(R Z5271 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5295 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1387,(R Z6726 u70 70),Z1387,Z1387⟩,(R u113 Z2516 113),Z3656⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5469 u96 96),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1742,(R (R Z6936 u28 28) u70 70),Z1742,Z1742⟩,Z2742,Z3885⟩,⟨⟨Z932,Z5662,Z932,Z932⟩,⟨Z2035,Z7161,Z2035,Z2035⟩,(R u113 Z2934 113),(R Z4514 u96 96)⟩,⟨⟨Z1107,(R Z5768 u96 96),Z1107,Z1107⟩,⟨(R u107 Z2238 107),(R Z7592 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R (R (R Z3313 u96 96) u124 124) u126 126) 128),(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5317 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1488 u30 30),Z6794,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2550 113),Z3735⟩,⟨⟨(R u65 Z446 65),Z5494,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u107 Z1815 107),(R Z6964 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2783,Z4240⟩,⟨⟨(R Z988 u87 87),(R (R Z5705 u124 124) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u8 Z2062 8),(R (R Z7251 u28 28) u74 74),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2999,(R Z4560 u96 96)⟩,⟨⟨Z1152,(R (R (R Z5786 u96 96) u124 124) u126 126),Z1152,Z1152⟩,⟨(R u107 Z2270 107),(R Z7649 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3399,Z5217⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5370 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1576,(R Z6842 u28 28),Z1576,Z1576⟩,(R u113 Z2617 113),Z3810⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5528 u87 87),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1886,(R (R Z6994 u28 28) u70 70),Z1886,Z1886⟩,Z2830,(R Z4364 u126 126)⟩,⟨⟨Z1026,Z5725,Z1026,Z1026⟩,⟨(R Z2101 u72 72),Z7440,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R (R Z3077 u28 28) u64 64),(R Z4588 u96 96)⟩,⟨⟨(R u8 Z1209 8),(R Z5832 u124 124),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u45 Z2334 45),(R Z7749 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496,Z5257⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5428 u87 87) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1611,(R (R Z6891 u28 28) u70 70),Z1611,Z1611⟩,(R Z2675 u124 124),Z3863⟩,⟨⟨(R Z776 u77 77),(R Z5562 u87 87),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1966,(R Z7085 u28 28),Z1966,Z1966⟩,Z2869,(R (R Z4412 u87 87) u124 124)⟩,⟨⟨Z1045,(R (R Z5750 u124 124) u126 126),Z1045,Z1045⟩,⟨(R u43 Z2214 43),(R Z7525 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3181 u30 30) u64 64),Z4680⟩,⟨⟨Z1280,(R (R Z5866 u124 124) u126 126),Z1280,Z1280⟩,(R u128 (R u80 Z2480 80) 128),Z3591,(R Z5276 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5300 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1408,Z6733,Z1408,Z1408⟩,(R u113 Z2521 113),Z3680⟩,⟨⟨(R u8 Z357 8),Z5474,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1768,(R Z6946 u70 70),Z1768,Z1768⟩,Z2751,Z4208⟩,⟨⟨Z941,(R (R Z5669 u96 96) u124 124),Z941,Z941⟩,⟨Z2046,(R Z7198 u74 74),Z2046,Z2046⟩,(R u26 Z2950 26),Z4524⟩,⟨⟨(R u94 Z1123 94),(R (R Z5772 u96 96) u126 126),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2242,Z7614,Z2242,Z2242⟩,Z3320,(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1494 94),(R Z6808 u28 28),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u113 Z2555 113),Z3760⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z5498,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1837,(R Z6969 u70 70),Z1837,Z1837⟩,Z2787,(R Z4246 u126 126)⟩,⟨⟨Z993,(R Z5711 u96 96),Z993,Z993⟩,⟨(R u8 Z2068 8),(R Z7281 u74 74),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u43 Z3009 43),(R Z4570 u96 96)⟩,⟨⟨Z1156,Z5798,Z1156,Z1156⟩,⟨(R u45 Z2300 45),Z7669,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3436,Z5221⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5377 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1580,Z6857,Z1580,Z1580⟩,Z2639,Z3817⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5538 u87 87),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1890,(R (R Z6999 u28 28) u70 70),Z1890,Z1890⟩,Z2841,(R Z4376 u87 87)⟩,⟨⟨Z1030,Z5732,Z1030,Z1030⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7449 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3111 45),Z4620⟩,⟨⟨(R u8 Z1217 8),(R Z5840 u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7757 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3503,Z5262⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5449,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z6897 u70 70),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u49 Z2688 49),Z3873⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5573 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,(R Z7108 u28 28),Z1975,Z1975⟩,(R u128 Z2877 128),(R Z4418 u87 87)⟩,⟨⟨Z1065,(R Z5754 u96 96),Z1065,Z1065⟩,⟨(R u43 Z2221 43),Z7562,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3232 u64 64),(R Z4686 u126 126)⟩,⟨⟨(R Z1302 u90 90),Z6006,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u49 Z2495 49),Z3614,Z5281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5308 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),Z6745,(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,(R u49 Z2525 49),Z3688⟩,⟨⟨(R u8 Z365 8),(R Z5479 u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1772,(R Z6953 u70 70),Z1772,Z1772⟩,Z2764,(R Z4216 u96 96)⟩,⟨⟨Z960,Z5686,Z960,Z960⟩,⟨Z2051,(R Z7223 u74 74),Z2051,Z2051⟩,(R u26 Z2962 26),Z4536⟩,⟨⟨(R u94 Z1130 94),(R (R Z5776 u96 96) u124 124),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7628,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3328,Z5202⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1503,Z6816,Z1503,Z1503⟩,Z2574,Z3765⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5502,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1858,(R Z6975 u70 70),Z1858,Z1858⟩,Z2807,(R Z4276 u96 96)⟩,⟨⟨Z1002,(R (R Z5715 u96 96) u126 126),Z1002,Z1002⟩,⟨Z2078,(R Z7413 u28 28),Z2078,Z2078⟩,(R u107 Z3037 107),(R Z4575 u96 96)⟩,⟨⟨Z1164,(R (R Z5814 u124 124) u126 126),Z1164,Z1164⟩,⟨(R u45 Z2311 45),Z7678,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3462,(R Z5231 u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z5409 u124 124),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1586,Z6870,Z1586,Z1586⟩,Z2651,Z3830⟩,⟨⟨Z724,(R (R Z5543 u87 87) u96 96),Z724,Z724⟩,⟨(R u109 Z1925 109),(R Z7023 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2852,(R Z4388 u87 87)⟩,⟨⟨Z1034,(R Z5740 u124 124),Z1034,Z1034⟩,⟨Z2176,Z7484,Z2176,Z2176⟩,(R u109 Z3143 109),Z4646⟩,⟨⟨Z1240,(R Z5852 u126 126),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7764 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3521,Z5267⟩⟩,⟨⟨⟨Z300,Z5459,Z300,Z300⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6905 u70 70) u74 74),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2713 113),Z3877⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5579 u87 87) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z7131 u28 28),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,(R u128 Z2884 128),Z4480⟩,⟨⟨(R Z1094 u87 87),(R (R Z5759 u96 96) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z2225 43),Z7572,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3238 128),Z4696⟩,⟨⟨(R u26 Z1316 26),Z6657,(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2508 113),Z3618,Z5285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5291,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1381 u28 28),(R Z6719 u70 70),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2513 113),Z3635⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5466 u96 96),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6933 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2725 113),Z3882⟩,⟨⟨Z925,(R Z5653 u96 96),Z925,Z925⟩,⟨Z2021,Z7158,Z2021,Z2021⟩,(R u113 Z2921 113),(R Z4504 u124 124)⟩,⟨⟨Z1101,(R (R Z5765 u96 96) u124 124),Z1101,Z1101⟩,⟨(R u107 Z2233 107),Z7584,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3263,Z4708⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5313 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1466,(R Z6783 u28 28),Z1466,Z1466⟩,(R u49 Z2530 49),Z3715⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5489,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1782,(R Z6960 u70 70),Z1782,Z1782⟩,Z2779,Z4232⟩,⟨⟨(R Z984 u87 87),(R Z5699 u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u8 Z2058 8),(R Z7236 u74 74),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),Z4550⟩,⟨⟨Z1149,(R Z5782 u96 96),Z1149,Z1149⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7646 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3380,Z5214⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5337 u87 87) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1573,Z6833,Z1573,Z1573⟩,(R u113 Z2605 113),Z3793⟩,⟨⟨(R u107 Z557 107),(R Z5508 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1879,(R (R Z6982 u28 28) u70 70),Z1879,Z1879⟩,Z2819,(R Z4332 u96 96)⟩,⟨⟨Z1019,(R Z5722 u124 124),Z1019,Z1019⟩,⟨Z2087,Z7430,Z2087,Z2087⟩,(R Z3073 u64 64),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨Z1205,(R Z5826 u126 126),Z1205,Z1205⟩,⟨(R u45 Z2330 45),(R Z7695 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488,Z5250⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5425 u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1592,(R Z6886 u70 70),Z1592,Z1592⟩,Z2667,Z3860⟩,⟨⟨Z750,(R (R (R Z5549 u87 87) u96 96) u126 126),Z750,Z750⟩,⟨Z1959,(R Z7032 u70 70),Z1959,Z1959⟩,(R Z2864 u64 64),(R Z4404 u87 87)⟩,⟨⟨Z1041,(R Z5747 u124 124),Z1041,Z1041⟩,⟨(R (R Z2206 u74 74) u110 110),Z7506,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R Z3153 u126 126),(R Z4668 u126 126)⟩,⟨⟨(R u26 Z1255 26),(R (R Z5860 u124 124) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2457 u16 16),Z7844,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3574,(R Z5273 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5296 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1388,(R Z6727 u70 70),Z1388,Z1388⟩,(R u113 Z2517 113),Z3658⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z5470 u96 96) u124 124),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1754,(R Z6940 u70 70),Z1754,Z1754⟩,Z2748,(R Z4198 u87 87)⟩,⟨⟨(R Z933 u90 90),(R Z5664 u96 96),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2038,(R Z7189 u74 74),Z2038,Z2038⟩,(R u113 Z2937 113),(R Z4516 u96 96)⟩,⟨⟨Z1108,(R Z5769 u96 96),Z1108,Z1108⟩,⟨(R u107 Z2239 107),(R Z7593 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R (R (R Z3316 u96 96) u124 124) u126 126) 128),(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5319,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1489 u30 30),Z6798,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5495,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u107 Z1818 107),(R Z6965 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2784 u126 126),(R Z4242 u124 124)⟩,⟨⟨Z989,(R Z5708 u96 96),Z989,Z989⟩,⟨(R u8 Z2064 8),(R (R Z7253 u28 28) u74 74),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u43 Z3002 43),(R Z4564 u96 96)⟩,⟨⟨Z1153,(R (R Z5787 u96 96) u124 124),Z1153,Z1153⟩,⟨(R u107 Z2273 107),(R Z7650 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3432,Z5218⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5374 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1577,(R Z6843 u28 28),Z1577,Z1577⟩,Z2626,Z3811⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5531 u87 87),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1887,(R (R Z6995 u28 28) u70 70),Z1887,Z1887⟩,(R Z2835 u87 87),Z4366⟩,⟨⟨Z1027,Z5728,Z1027,Z1027⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7445 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3078 u28 28) u64 64),Z4604⟩,⟨⟨Z1210,(R Z5833 u126 126),Z1210,Z1210⟩,⟨(R u45 Z2335 45),(R Z7750 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3498,(R Z5258 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5429 u87 87) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1614,(R Z6893 u70 70),Z1614,Z1614⟩,(R Z2676 u124 124),Z3864⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5564 u87 87) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1967,(R Z7097 u28 28),Z1967,Z1967⟩,(R u128 Z2871 128),(R (R Z4414 u87 87) u126 126)⟩,⟨⟨Z1046,(R Z5751 u124 124),Z1046,Z1046⟩,⟨(R u43 Z2216 43),(R Z7526 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3182 u30 30) u64 64),(R Z4681 u124 124)⟩,⟨⟨Z1293,(R Z5868 u126 126),Z1293,Z1293⟩,(R u128 (R u80 Z2481 80) 128),Z3593,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5301 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1409,Z6737,Z1409,Z1409⟩,Z2522,Z3682⟩,⟨⟨(R u8 Z359 8),Z5476,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1769,(R Z6947 u70 70),Z1769,Z1769⟩,Z2754,Z4210⟩,⟨⟨Z957,(R (R Z5670 u96 96) u126 126),Z957,Z957⟩,⟨Z2047,(R (R Z7205 u28 28) u74 74),Z2047,Z2047⟩,(R u26 Z2953 26),Z4528⟩,⟨⟨Z1125,(R Z5773 u96 96),Z1125,Z1125⟩,⟨(R u43 Z2243 43),Z7616,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3322,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5323,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1496 94),Z6810,(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u113 Z2556 113),Z3762⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z5499,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1849,(R Z6971 u70 70),Z1849,Z1849⟩,Z2790,(R Z4247 u126 126)⟩,⟨⟨Z995,(R Z5712 u96 96),Z995,Z995⟩,⟨(R u8 Z2069 8),(R Z7401 u28 28),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u43 Z3011 43),(R Z4572 u96 96)⟩,⟨⟨Z1159,(R Z5799 u124 124),Z1159,Z1159⟩,⟨(R u45 Z2301 45),Z7671,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3437,(R Z5224 u87 87)⟩⟩,⟨⟨⟨Z141,(R (R Z5379 u96 96) u124 124),Z141,Z141⟩,⟨Z1581,Z6863,Z1581,Z1581⟩,Z2645,Z3825⟩,⟨⟨(R u45 Z631 45),(R (R Z5540 u87 87) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u45 Z1892 45),(R Z7012 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2844,(R Z4378 u87 87)⟩,⟨⟨Z1031,Z5734,Z1031,Z1031⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7450 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3113 45),Z4632⟩,⟨⟨(R u8 Z1218 8),(R Z5845 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7759 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3506,Z5264⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z5452 u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6898 u70 70),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u49 Z2694 49),Z3874⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5575 u87 87) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1990 u110 110),Z7112,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u128 Z2880 128),(R Z4420 u87 87)⟩,⟨⟨Z1067,(R Z5755 u96 96),Z1067,Z1067⟩,⟨(R u43 Z2222 43),Z7567,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3234 u64 64),(R Z4688 u126 126)⟩,⟨⟨(R Z1304 u90 90),Z6008,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u49 Z2505 49),Z3615,(R Z5282 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z6752 u74 74),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,(R u49 Z2526 49),Z3707⟩,⟨⟨(R u8 Z366 8),Z5484,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1774,(R Z6954 u70 70),Z1774,Z1774⟩,Z2770,Z4220⟩,⟨⟨Z962,(R Z5691 u126 126),Z962,Z962⟩,⟨(R u8 Z2053 8),(R Z7227 u74 74),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u26 Z2964 26),Z4540⟩,⟨⟨(R u94 Z1132 94),(R (R Z5777 u96 96) u126 126),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u43 Z2247 43),Z7630,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3339,Z5203⟩⟩,⟨⟨⟨Z88,(R Z5328 u87 87),Z88,Z88⟩,⟨(R Z1518 u77 77),Z6821,(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u49 Z2576 49),Z3767⟩,⟨⟨(R u43 Z531 43),(R Z5503 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1859,(R Z6976 u70 70),Z1859,Z1859⟩,Z2809,(R Z4313 u87 87)⟩,⟨⟨Z1005,(R Z5716 u96 96),Z1005,Z1005⟩,⟨Z2080,Z7419,Z2080,Z2080⟩,(R u107 Z3041 107),(R Z4576 u96 96)⟩,⟨⟨Z1166,(R Z5815 u124 124),Z1166,Z1166⟩,⟨(R u45 Z2312 45),Z7683,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3463,(R (R Z5232 u87 87) u124 124)⟩⟩,⟨⟨⟨Z177,(R Z5417 u126 126),Z177,Z177⟩,⟨Z1587,Z6871,Z1587,Z1587⟩,Z2652,Z3831⟩,⟨⟨(R Z746 u16 16),(R (R Z5544 u87 87) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1930 109),(R Z7024 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2853,(R Z4392 u87 87)⟩,⟨⟨Z1035,(R Z5741 u126 126),Z1035,Z1035⟩,⟨Z2178,Z7489,Z2178,Z2178⟩,(R u109 Z3145 109),Z4648⟩,⟨⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z5854 u124 124),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7766 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3525,(R Z5268 u96 96)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z5462 u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z6907 u28 28) u70 70) u74 74),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2714 113),Z3878⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5582 u87 87) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7135 u28 28),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,(R u128 Z2886 128),Z4484⟩,⟨⟨Z1095,(R Z5760 u96 96),Z1095,Z1095⟩,⟨(R u107 Z2228 107),Z7573,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3239 128),(R Z4698 u124 124)⟩,⟨⟨(R u26 Z1317 26),Z6658,(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u113 Z2509 113),Z3619,Z5286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1382 u28 28),(R (R Z6721 u28 28) u70 70),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2514 113),Z3653⟩,⟨⟨(R Z348 u72 72),(R Z5467 u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6934 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2726 113),Z3883⟩,⟨⟨(R Z930 u90 90),Z5655,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2022,Z7159,Z2022,Z2022⟩,(R u113 Z2924 113),(R Z4506 u126 126)⟩,⟨⟨Z1102,(R (R Z5766 u96 96) u126 126),Z1102,Z1102⟩,⟨(R u107 Z2234 107),(R Z7590 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3298 128),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5315,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1477,Z6787,Z1477,Z1477⟩,(R u49 Z2531 49),Z3718⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5490,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1784,(R (R Z6961 u28 28) u70 70),Z1784,Z1784⟩,(R Z2781 u126 126),Z4234⟩,⟨⟨(R Z985 u87 87),(R Z5700 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u8 Z2059 8),(R (R Z7238 u28 28) u74 74),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R (R Z2996 u90 90) u124 124),(R Z4556 u96 96)⟩,⟨⟨Z1150,(R (R Z5783 u96 96) u124 124),Z1150,Z1150⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7647 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3395,Z5215⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5338 u87 87) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1574,(R Z6840 u28 28),Z1574,Z1574⟩,(R u113 Z2614 113),Z3794⟩,⟨⟨(R u107 Z558 107),(R Z5521 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1884,(R Z6988 u70 70),Z1884,Z1884⟩,Z2821,Z4338⟩,⟨⟨Z1020,(R Z5723 u126 126),Z1020,Z1020⟩,⟨Z2089,Z7432,Z2089,Z2089⟩,(R (R Z3074 u28 28) u64 64),(R Z4585 u96 96)⟩,⟨⟨Z1206,Z5827,Z1206,Z1206⟩,⟨(R u45 Z2331 45),Z7719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489,Z5254⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5426 u87 87),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1598,(R Z6888 u70 70),Z1598,Z1598⟩,Z2670,Z3861⟩,⟨⟨(R u80 Z755 80),(R Z5558 u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1962,(R Z7034 u70 70),Z1962,Z1962⟩,(R Z2865 u64 64),(R (R Z4409 u87 87) u124 124)⟩,⟨⟨Z1042,(R Z5748 u126 126),Z1042,Z1042⟩,⟨(R u43 Z2212 43),Z7508,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3179 u64 64),Z4672⟩,⟨⟨(R u26 Z1257 26),(R Z5861 u124 124),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7849,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3578,(R (R Z5274 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5297,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1397,(R Z6729 u70 70),Z1397,Z1397⟩,(R u113 Z2518 113),Z3672⟩,⟨⟨(R u8 Z354 8),(R (R Z5471 u96 96) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1755,(R Z6942 u70 70),Z1755,Z1755⟩,Z2749,(R Z4200 u87 87)⟩,⟨⟨(R Z934 u90 90),(R Z5667 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2043,(R Z7190 u74 74),Z2043,Z2043⟩,Z2942,Z4520⟩,⟨⟨Z1111,(R Z5770 u96 96),Z1111,Z1111⟩,⟨(R u107 Z2240 107),(R Z7595 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3318,(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1490 u30 30),Z6800,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2553 113),Z3758⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R Z5496 u124 124),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R u107 Z1819 107),(R Z6966 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2785 u126 126),(R Z4244 u124 124)⟩,⟨⟨Z990,(R Z5709 u96 96),Z990,Z990⟩,⟨(R u8 Z2065 8),(R (R Z7255 u28 28) u74 74),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u43 Z3005 43),(R Z4566 u96 96)⟩,⟨⟨Z1154,(R (R Z5788 u96 96) u126 126),Z1154,Z1154⟩,⟨(R (R Z2294 u76 76) u124 124),Z7661,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3433,(R Z5219 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5375 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1578,(R Z6844 u28 28),Z1578,Z1578⟩,Z2628,Z3813⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z5532 u87 87) u96 96),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1888,(R (R Z6996 u28 28) u70 70),Z1888,Z1888⟩,(R Z2836 u87 87),Z4368⟩,⟨⟨Z1028,(R Z5729 u124 124),Z1028,Z1028⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7447 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3105,(R Z4612 u124 124)⟩,⟨⟨(R u8 Z1211 8),(R Z5836 u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u45 Z2337 45),(R Z7751 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3500,Z5259⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5430 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1617,(R Z6895 u70 70),Z1617,Z1617⟩,Z2681,Z3866⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R Z5565 u87 87),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1968,Z7101,Z1968,Z1968⟩,(R u128 Z2874 128),(R (R Z4415 u87 87) u126 126)⟩,⟨⟨Z1063,(R Z5752 u126 126),Z1063,Z1063⟩,⟨(R u43 Z2217 43),(R Z7527 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R Z3184 u30 30) u64 64),(R Z4683 u124 124)⟩,⟨⟨Z1299,(R (R Z5869 u124 124) u126 126),Z1299,Z1299⟩,(R u49 Z2490 49),Z3609,Z5278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5302,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1411,(R Z6738 u28 28),Z1411,Z1411⟩,(R u49 Z2523 49),Z3683⟩,⟨⟨(R u8 Z360 8),Z5477,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1770,(R (R Z6949 u28 28) u70 70),Z1770,Z1770⟩,Z2756,Z4212⟩,⟨⟨Z958,(R Z5678 u126 126),Z958,Z958⟩,⟨Z2048,(R Z7215 u74 74),Z2048,Z2048⟩,Z2958,Z4532⟩,⟨⟨(R u94 Z1126 94),(R Z5774 u96 96),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u43 Z2244 43),Z7621,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324,Z5193⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5324 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 Z1497 94),Z6812,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨Z512,(R Z5500 u124 124),Z512,Z512⟩,⟨Z1853,(R (R Z6972 u28 28) u70 70),Z1853,Z1853⟩,Z2795,(R Z4248 u126 126)⟩,⟨⟨Z996,(R Z5713 u96 96),Z996,Z996⟩,⟨Z2076,Z7411,Z2076,Z2076⟩,(R u43 Z3016 43),(R Z4573 u96 96)⟩,⟨⟨Z1160,Z5806,Z1160,Z1160⟩,⟨(R u45 Z2309 45),Z7674,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3439,(R (R Z5225 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5386,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1582,Z6867,Z1582,Z1582⟩,Z2646,Z3826⟩,⟨⟨(R u45 Z633 45),(R Z5541 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 Z1918 109),(R Z7018 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2846,(R Z4380 u87 87)⟩,⟨⟨Z1032,Z5737,Z1032,Z1032⟩,⟨Z2155,(R Z7451 u28 28),Z2155,Z2155⟩,(R u45 Z3115 45),(R Z4640 u124 124)⟩,⟨⟨Z1219,(R Z5847 u124 124),Z1219,Z1219⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7760 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3517,(R Z5265 u124 124)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5453,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z6902 u70 70) u74 74),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2708 113),Z3875⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5576 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1991 u70 70) u110 110),Z7114,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R u128 Z2881 128),Z4470⟩,⟨⟨(R Z1091 u87 87),(R Z5757 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2223 43),(R Z7568 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3235 u64 64),Z4690⟩,⟨⟨(R Z1305 u90 90),(R Z6454 u28 28),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u113 Z2506 113),Z3616,(R Z5283 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5310 u124 124) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R (R Z6754 u28 28) u74 74),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124)⟩,(R u49 Z2527 49),Z3708⟩,⟨⟨(R u8 Z369 8),(R Z5485 u124 124),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1775,(R Z6955 u70 70),Z1775,Z1775⟩,Z2772,Z4222⟩,⟨⟨Z970,(R Z5695 u124 124),Z970,Z970⟩,⟨Z2054,(R (R Z7228 u28 28) u74 74),Z2054,Z2054⟩,(R u26 Z2965 26),(R Z4544 u124 124)⟩,⟨⟨(R u94 Z1136 94),(R Z5778 u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u43 Z2248 43),(R Z7633 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3372,(R Z5206 u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5329 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 (R u78 Z1553 78) 94),Z6823,(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,(R u49 Z2579 49),Z3769⟩,⟨⟨(R u107 Z551 107),Z5505,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1862,(R Z6977 u70 70),Z1862,Z1862⟩,Z2815,(R Z4315 u87 87)⟩,⟨⟨Z1008,Z5717,Z1008,Z1008⟩,⟨Z2081,Z7421,Z2081,Z2081⟩,(R u107 Z3042 107),(R (R Z4578 u96 96) u124 124)⟩,⟨⟨Z1201,(R Z5816 u126 126),Z1201,Z1201⟩,⟨(R u109 Z2322 109),(R Z7689 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464,(R (R Z5233 u87 87) u126 126)⟩⟩,⟨⟨⟨Z183,(R (R Z5421 u87 87) u96 96),Z183,Z183⟩,⟨Z1588,Z6872,Z1588,Z1588⟩,Z2661,Z3854⟩,⟨⟨(R Z747 u16 16),(R (R Z5545 u87 87) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1931 109),(R Z7025 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2856,(R Z4396 u87 87)⟩,⟨⟨Z1037,Z5742,Z1037,Z1037⟩,⟨(R Z2202 u110 110),(R Z7491 u28 28),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u109 Z3147 109),Z4652⟩,⟨⟨(R (R Z1249 u87 87) u96 96),(R Z5855 u126 126),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7819,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3555,(R Z5269 u96 96)⟩⟩,⟨⟨⟨(R u8 Z309 8),Z5463,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z6911 u70 70) u74 74),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2718 113),Z3879⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5584 u87 87) u124 124) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2017,Z7146,Z2017,Z2017⟩,Z2889,Z4492⟩,⟨⟨Z1096,(R Z5761 u96 96),Z1096,Z1096⟩,⟨(R u107 Z2229 107),Z7574,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3241 128),(R Z4700 u124 124)⟩,⟨⟨(R u26 Z1327 26),(R (R Z6714 u70 70) u74 74),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2510 113),Z3620,Z5288⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18115 ok18115)
