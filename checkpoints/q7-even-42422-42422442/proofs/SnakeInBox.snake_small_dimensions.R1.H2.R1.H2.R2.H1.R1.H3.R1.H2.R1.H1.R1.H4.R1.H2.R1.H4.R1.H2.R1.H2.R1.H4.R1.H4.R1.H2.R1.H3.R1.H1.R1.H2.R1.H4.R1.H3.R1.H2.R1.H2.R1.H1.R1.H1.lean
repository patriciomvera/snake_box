import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s31432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326265) (lf 57349) (lf 57349)) (node (lf 4228259883) (lf 131955220676686) (lf 4228259883) (lf 4228259883)) (node (lf 5167996939) (lf 765699907113009166) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 1153051259730493502) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004101) (lf 3260777) (lf 13490004101) (lf 13490004101)) (node (lf 846777896962130068) (lf 1117002670294368328) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8855446076609906966728) (lf 792727003643379754) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507191877809)) (node (node (lf 14295408773) (lf 16644595832) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029082) (lf 950352989795991572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 7010555471708161441828) (lf 1007643) (lf 1007643)) (lf 13872496542763149099064)) (node (node (lf 15503646887) (lf 12214255646) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933595545760) (lf 7010501413119470108680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906709733) (lf 1153055656434892842) (lf 15906709733) (lf 15906709733)) (lf 17248821441))) (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 7449600039) (lf 112161729380382) (lf 7449600039) (lf 7449600039)) (node (lf 12249124496039062568972) (lf 7010510423617259749390) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127639725) (lf 140753864622196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 9150539923744552026166) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771141) (lf 140749300826160) (lf 134704738771141) (lf 134704738771141)) (lf 7986913395)) (node (node (lf 1269899) (lf 112161730093132) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 116012436766762) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 936856485638996004) (lf 778319) (lf 778319)) (lf 2072827)) (node (node (lf 15637815461) (lf 13825835086) (lf 15637815461) (lf 15637815461)) (node (lf 125907840344261) (lf 936856483759947784) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 9003074054247129382960) (lf 16040927463) (lf 16040927463)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 131954281685164) (lf 927847081589604382) (lf 131954281685164) (lf 131954281685164)) (node (lf 1062962225558880396) (lf 8560145012202737745934) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9298240007367613317292)) (node (node (lf 647183) (lf 3416479) (lf 647183) (lf 647183)) (node (lf 171531867463734) (lf 8855355995265201438784) (lf 171531867463734) (lf 171531867463734)) (node (lf 1777875) (lf 882809991307231294) (lf 1777875) (lf 1777875)) (lf 13724936103172250566740)) (node (node (lf 103364428988556) (lf 918841539252813888) (lf 103364428988556) (lf 103364428988556)) (node (lf 34638576148511) (lf 1062965523153518652) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 1153014974235623462) (lf 876645) (lf 876645)) (lf 14020088509751603462204)) (node (node (lf 10994736881380117200906) (lf 105565599039546) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503843527) (lf 114359947853836) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860044900) (lf 1062963873617641528) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 12416606357) (lf 1135030259721961502) (lf 12416606357) (lf 12416606357)) (node (lf 131405532684431) (lf 8707709960891962720276) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946225)) (node (node (lf 1204243) (lf 12483584058) (lf 1204243) (lf 1204243)) (node (lf 67624059232299) (lf 9298276022413756923988) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120967257) (lf 1062977066146562152) (lf 8120967257) (lf 8120967257)) (lf 8121147447)) (node (node (lf 1466531) (lf 1117004870861127756) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 720652915320127496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 8707709972986590625834) (lf 1925315) (lf 1925315)) (lf 16846282943)) (node (node (lf 130303739125901) (lf 138551351017536) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 1153024868095590412) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712081641) (lf 8707908141265799938108) (lf 16712081641) (lf 16712081641)) (lf 3326245)))) (node (node (node (node (lf 155655) (lf 3244349) (lf 155655) (lf 155655)) (node (lf 3288653839) (lf 131955623329876) (lf 3288653839) (lf 3288653839)) (node (lf 13758980235) (lf 114359947870222) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 140751448604740) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 1008922876307046484) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670280) (lf 114360619106346) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419347153)) (node (node (lf 2080563219) (lf 107214597963806) (lf 2080563219) (lf 2080563219)) (node (lf 68723839311931) (lf 14161674400) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 8781451909986754379812) (lf 1728667) (lf 1728667)) (lf 141303956185273)) (node (node (lf 11879637157) (lf 13690830878) (lf 11879637157) (lf 11879637157)) (node (lf 614467) (lf 936842190108573704) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1153024870511509552) (lf 16443613413) (lf 16443613413)) (lf 141304224686273))) (node (node (node (lf 1597579) (lf 3408201) (lf 1597579) (lf 1597579)) (node (lf 11142328842870677880846) (lf 131952938975262) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130306155323595) (lf 1153014972625010702) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 1153052362329145452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988683) (lf 3309941) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 9298023806540972556346) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098997070630109332) (lf 140749435043890) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16443662515)) (node (node (lf 10805797013) (lf 837769597188259894) (lf 10805797013) (lf 10805797013)) (node (lf 16980123837) (lf 1098994318964588586) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 1071971071530221604) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2056435)) (node (node (lf 12416589961) (lf 16644407416) (lf 12416589961) (lf 12416589961)) (node (lf 117111747289221) (lf 1098992667415445512) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 8707709977384637136946) (lf 16577847527) (lf 16577847527)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3490127) (lf 10000343173) (lf 10000343173)) (node (lf 11289920813158002606098) (lf 1135012667535654942) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12322920488879339946054) (lf 1153029266276384782) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7584211047)) (node (node (lf 113259295359110) (lf 3539325) (lf 113259295359110) (lf 113259295359110)) (node (lf 16711622839) (lf 9150666030031676768320) (lf 16711622839) (lf 16711622839)) (node (lf 1728711) (lf 1071961175657136190) (lf 1728711) (lf 1728711)) (lf 16980549875)) (node (node (lf 10551960982613777399822) (lf 1116999922857476160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575611) (lf 116012436930622) (lf 12953575611) (lf 12953575611)) (node (lf 942147) (lf 8707709970787567370278) (lf 942147) (lf 942147)) (lf 1153060609606975724)) (node (node (lf 129205167022219) (lf 116560715481146) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259987013) (lf 936838891842076684) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860028488) (lf 8707718990081450033212) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162395))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 12013838485) (lf 1008906383632629814) (lf 12013838485) (lf 12013838485)) (node (lf 1071971074416623758) (lf 1153051256911921172) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13577312605488510992432)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 950352988990685192) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885013) (lf 1071986464424575084) (lf 16711885013) (lf 16711885013)) (lf 16712130743)) (node (node (lf 1315106069256880132) (lf 1008922877850550356) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691389105) (lf 936826796945555464) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 8707718980185845383210) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140754267521214)) (node (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 936856484028383244) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 9003074060844199149628) (lf 1925227) (lf 1925227)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485327) (lf 136354475212896) (lf 7449485327) (lf 7449485327)) (node (lf 1679437) (lf 1098966279539032078) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 1153055658179723332) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 34638307680295) (lf 1117015864433901664) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 846773497706807344) (lf 1728707) (lf 1728707)) (lf 141303419314353)) (node (node (lf 12282159239) (lf 123158389325854) (lf 12282159239) (lf 12282159239)) (node (lf 173731159212093) (lf 140751649669156) (lf 173731159212093) (lf 173731159212093)) (node (lf 137453047988378) (lf 8707709969688055742500) (lf 137453047988378) (lf 137453047988378)) (lf 9187586568371679461560)) (node (node (lf 12416589991) (lf 16107044894) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 936846588155150344) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 936856486444302384) (lf 16443547813) (lf 16443547813)) (lf 141303956119745))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 532529) (lf 900819985864507422) (lf 532529) (lf 532529)) (node (lf 130305886871693) (lf 936846588557803534) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573)) (node (node (lf 13758734477) (lf 3408249) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 8855355991966666555450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 1062950677867495480) (lf 729111) (lf 729111)) (lf 2007157)) (node (node (lf 12684845197) (lf 878307492936286266) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 950363986791481392) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 1153051257985663012) (lf 123709622460577) (lf 123709622460577)) (lf 16846250171)) (node (node (lf 828759099600830600) (lf 109963377180726) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670170696942895236) (lf 1153055654153191432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 1153025970157371442) (lf 15503777959) (lf 15503777959)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 1135019264605519902) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644899552838074382) (lf 140751448162318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192090831)) (node (node (lf 113259295359110) (lf 1409059) (lf 113259295359110) (lf 113259295359110)) (node (lf 1581241) (lf 9298239987019668127816) (lf 1581241) (lf 1581241)) (node (lf 1630359) (lf 1044942876427747396) (lf 1630359) (lf 1630359)) (lf 16712114405)) (node (node (lf 15033958561) (lf 1008916280780783688) (lf 15033958561) (lf 15033958561)) (node (lf 1581121) (lf 134154580263028) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 936845490925207594) (lf 1990885) (lf 1990885)) (lf 1153060609204256956)) (node (node (lf 8633913990596238000266) (lf 138550948364346) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101460469257547055112) (lf 1153012773467504652) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16712016103) (lf 8781532987974186729532) (lf 16712016103) (lf 16712016103)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 12685090965) (lf 954865387127341114) (lf 12685090965) (lf 12685090965)) (node (lf 132505178595533) (lf 114360216453156) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 13825761358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 116012436520972) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 140753461575790) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2023607)) (node (node (lf 15369347237) (lf 1080987068958376032) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744801) (lf 792721504474628104) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258181) (lf 1153029268155433002) (lf 7047258181) (lf 7047258181)) (lf 17249050865)) (node (node (lf 130303739076749) (lf 113263388508236) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 1071971069919608844) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 936856487383826494) (lf 16040960235) (lf 16040960235)) (lf 3162419)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 4228210703) (lf 138555109113976) (lf 4228210703) (lf 4228210703)) (node (lf 51132458639373) (lf 6936714440123032567822) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314358860) (lf 1071986467645800556) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 9298023804341949300790) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 1044931881311469616) (lf 64327135043605) (lf 64327135043605)) (lf 8892402629997261095088)) (node (node (lf 2080595979) (lf 138551552344094) (lf 2080595979) (lf 2080595979)) (node (lf 12685107373) (lf 950360687853895722) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 8560145024297365651492) (lf 6241820749) (lf 6241820749)) (lf 8389615731)) (node (node (lf 15637880999) (lf 12483657786) (lf 15637880999) (lf 15637880999)) (node (lf 97926681079912863791333380) (lf 8707709954294892953608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1062963873080770608) (lf 7986815079) (lf 7986815079)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 1008908577555300382) (lf 12953460909) (lf 12953460909)) (node (lf 130305886822541) (lf 936852086116024334) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368016167084)) (node (node (lf 122891) (lf 3187075) (lf 122891) (lf 122891)) (node (lf 1515577) (lf 9298239979323086733370) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 1044938478381236284) (lf 974919) (lf 974919)) (lf 68727329300565)) (node (node (lf 12684796045) (lf 954870335869190202) (lf 12684796045) (lf 12684796045)) (node (lf 4362592311) (lf 1071972721602969648) (lf 4362592311) (lf 4362592311)) (node (lf 123709555343520) (lf 6936741474914936373286) (lf 123709555343520) (lf 123709555343520)) (lf 14020088513050675347548)) (node (node (lf 1044936280432230536) (lf 123157516910646) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217785703672605851654) (lf 738678309214519308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 1153051258925187122) (lf 62129454243913) (lf 62129454243913)) (lf 3408145))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 133603213631667) (lf 1008922871206674462) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858267791) (lf 1153052356020912142) (lf 114912858267791) (lf 114912858267791)) (lf 16040911055)) (node (node (lf 3288440841) (lf 12214255651) (lf 3288440841) (lf 3288440841)) (node (lf 1531963) (lf 9298167931624653324364) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 129756332032108) (lf 6510288981) (lf 6510288981)) (lf 16980549845)) (node (node (lf 417827) (lf 927853686511222860) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 1071986467847127148) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990887) (lf 1153019372550635562) (lf 1990887) (lf 1990887)) (lf 17249001711)) (node (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 1153018271025725452) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 1062963873886076988) (lf 136904835899593) (lf 136904835899593)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443187349) (lf 1080969475228827712) (lf 16443187349) (lf 16443187349)) (node (lf 123709085556937) (lf 792724804620124198) (lf 123709085556937) (lf 123709085556937)) (lf 132507192074449)) (node (node (lf 151738241949700) (lf 15033983072) (lf 151738241949700) (lf 151738241949700)) (node (lf 138001528610987) (lf 114358739427342) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 7010528450110397169700) (lf 680011) (lf 680011)) (lf 13872496543863466164312)) (node (node (lf 15369347237) (lf 1117024662070427760) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695649) (lf 1062937482117349384) (lf 141300197695649) (lf 141300197695649)) (node (lf 7315693605) (lf 140751448391722) (lf 7315693605) (lf 7315693605)) (lf 17249018081)) (node (node (lf 8707709976289488486540) (lf 136353133035596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443753096) (lf 1153055654421626892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 1062963874020294718) (lf 16846282987) (lf 16846282987)) (lf 3359031))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 3288686607) (lf 136353267253326) (lf 3288686607) (lf 3288686607)) (node (lf 99740291179273090748661770) (lf 792721504877281294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 1153052359242137662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960357789828) (lf 3309929) (lf 109960357789828) (lf 109960357789828)) (node (lf 1098981675520901284) (lf 927853684967718988) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1008921229322191048) (lf 801734202898137130) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 141303419347177)) (node (node (lf 1745045) (lf 16912769148) (lf 1745045) (lf 1745045)) (node (lf 9224227824150619963546) (lf 116009886548010) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608356753915930) (lf 936845490522554404) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141303956283625)) (node (node (lf 15503515783) (lf 12482723870) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 936838891573641224) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16443580645) (lf 7010609521500759752752) (lf 16443580645) (lf 16443580645)) (lf 141304224751857))) (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 7449403407) (lf 113261241024542) (lf 7449403407) (lf 7449403407)) (node (lf 12249124504285601153036) (lf 936839991487938574) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307900154029) (lf 1153051262549065832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489035) (lf 3195253) (lf 5167489035) (lf 5167489035)) (node (lf 105015642841255) (lf 9150593966940080570422) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 846774597218435122) (lf 134704470204565) (lf 134704470204565)) (lf 7852679219)) (node (node (lf 1532059) (lf 112163273670732) (lf 1532059) (lf 1532059)) (node (lf 1581245) (lf 1044951123436044330) (lf 1581245) (lf 1581245)) (node (lf 778271) (lf 1153029267752779812) (lf 778271) (lf 778271)) (lf 16980599027)) (node (node (lf 12416491657) (lf 14228488276) (lf 12416491657) (lf 12416491657)) (node (lf 112713432342661) (lf 1044949471886901256) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 1153051258790969392) (lf 16577798375) (lf 16577798375)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 954868679756480542) (lf 1466419) (lf 1466419)) (node (lf 1062963875027648652) (lf 8707718964792682594318) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1957999)) (node (node (lf 2080497675) (lf 3441021) (lf 2080497675) (lf 2080497675)) (node (lf 171531867521081) (lf 9150512907644345892928) (lf 171531867521081) (lf 171531867521081)) (node (lf 1777863) (lf 114361961283646) (lf 1777863) (lf 1777863)) (lf 139104933028083)) (node (node (lf 103364831641740) (lf 954870336271843392) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228341791) (lf 140750105501756) (lf 4228341791) (lf 4228341791)) (node (lf 876647) (lf 936845490656772134) (lf 876647) (lf 876647)) (lf 141304224768237)) (node (node (lf 102815948431499) (lf 109963645616186) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165191) (lf 1071944681640542220) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040712) (lf 1153051259327840312) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195157))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 16443187379) (lf 1135039055815114782) (lf 16443187379) (lf 16443187379)) (node (lf 1071971074416656582) (lf 1153024868632461332) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129856913457)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 9150666047623862812768) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 1071984265401319528) (lf 8120901705) (lf 8120901705)) (lf 16712130803)) (node (node (lf 1351717) (lf 1135019269370642508) (lf 1351717) (lf 1351717)) (node (lf 1441187618913452080) (lf 936825697433911304) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 1153024870108856362) (lf 1925283) (lf 1925283)) (lf 16577847487)) (node (node (lf 103915728511141) (lf 112163608428616) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 936853185493450764) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 9003056046445689634876) (lf 16175145161) (lf 16175145161)) (lf 3162407)))) (node (node (node (node (lf 548871) (lf 3277117) (lf 548871) (lf 548871)) (node (lf 7449485351) (lf 136353669906516) (lf 7449485351) (lf 7449485351)) (node (lf 15772278987) (lf 1044923084010487822) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 9003056050843736145988) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930803) (lf 1080980470345105492) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080987069898653896) (lf 1062942981286101034) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 141303419347121)) (node (node (lf 2080563207) (lf 109964249595934) (lf 2080563207) (lf 2080563207)) (node (lf 173727132655674) (lf 129756533358700) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056395) (lf 1153019372147982372) (lf 2056395) (lf 2056395)) (lf 9445854497302812360920)) (node (node (lf 12416508069) (lf 13825064990) (lf 12416508069) (lf 12416508069)) (node (lf 1614019) (lf 1153014972222357512) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 936853187909369904) (lf 15906676933) (lf 15906676933)) (lf 141304224555201))) (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 11142328850567661961230) (lf 136350985551902) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912724082829) (lf 7010555459613533536270) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 1153055660864077932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472331) (lf 3342709) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418983) (lf 9150485882748046737466) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 846777895753318456) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577880243)) (node (node (lf 10805797005) (lf 878304194132918326) (lf 10805797005) (lf 10805797005)) (node (lf 1548461) (lf 140748897542186) (lf 1548461) (lf 1548461)) (node (lf 193520556818524) (lf 1098992669294493732) (lf 193520556818524) (lf 193520556818524)) (lf 2056427)) (node (node (lf 15637881009) (lf 16912842876) (lf 15637881009) (lf 15637881009)) (node (lf 8412670172896167502018) (lf 140751448113160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 1153024870645727282) (lf 16040911047) (lf 16040911047)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 11289920815357025861650) (lf 1135017065582231582) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12322848423038629232654) (lf 1044949472289554446) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 7584211023)) (node (node (lf 113259295359110) (lf 3383707) (lf 113259295359110) (lf 113259295359110)) (node (lf 12953526455) (lf 9298276011418640646208) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 1098982773421408318) (lf 2023635) (lf 2023635)) (lf 16443662549)) (node (node (lf 10551960982613777367054) (lf 1135014321366990912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575607) (lf 140750239719486) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1153024869840420902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1153060609606975676)) (node (node (lf 837764100167843978) (lf 123157785346106) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57730333745221) (lf 1153011673955860492) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803303) (lf 1153025970828460092) (lf 136905372803303) (lf 136905372803303)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 16443138213) (lf 1116992774689718326) (lf 16443138213) (lf 16443138213)) (node (lf 1071970524325265550) (lf 1153052356423565332) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1657386792662171696)) (node (node (lf 12013707411) (lf 13423108168) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559987) (lf 116012436488200) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 1099008062188847212) (lf 15101272265) (lf 15101272265)) (lf 2023667)) (node (node (lf 1315106069256880132) (lf 1080980471888609364) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691389089) (lf 1152999579059339272) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1153025969620500522) (lf 1876069) (lf 1876069)) (lf 140753999085758)) (node (node (lf 130304812916909) (lf 131954818023496) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311039013001) (lf 1153029266142167052) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 1153051259596275772) (lf 7449976939) (lf 7449976939)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 4228210727) (lf 138553498501216) (lf 4228210727) (lf 4228210727)) (node (lf 59928551710789) (lf 140748226936846) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314408036) (lf 1062977069367787624) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 7084387493895012302902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 855780696961564720) (lf 1990867) (lf 1990867)) (lf 132506789224625)) (node (node (lf 100065692762246) (lf 131954482479134) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953559227) (lf 950352991003951142) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 8781496945983028166692) (lf 6510321749) (lf 6510321749)) (lf 9445854497302006923448)) (node (node (lf 11879637129) (lf 16643981342) (lf 11879637129) (lf 11879637129)) (node (lf 46734412161093) (lf 1153019370268934152) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 9002893910262034235440) (lf 15369543845) (lf 15369543845)) (lf 141303419248833))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 1008906378532012062) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 1153019370671587342) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845)) (node (node (lf 918828891447050372) (lf 3424633) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 9150503897146556252218) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680007) (lf 140749837697080) (lf 680007) (lf 680007)) (lf 66528306159701)) (node (node (lf 10805747853) (lf 900822190994817082) (lf 10805747853) (lf 10805747853)) (node (lf 35738356244535) (lf 116012436815920) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345441441) (lf 9003083054849314373668) (lf 141302345441441) (lf 141302345441441)) (lf 2072701)) (node (node (lf 1044936280432230564) (lf 112162400469046) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172895966150788) (lf 720654015100207116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 8781532982476628590642) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 954876376337989662) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967755) (lf 9003056021156922195982) (lf 131405666967755) (lf 131405666967755)) (lf 16175194343)) (node (node (lf 1006739465) (lf 1409187) (lf 1006739465) (lf 1006739465)) (node (lf 16711688377) (lf 9298276015816687157320) (lf 16711688377) (lf 16711688377)) (node (lf 2023575) (lf 1062957274937262148) (lf 2023575) (lf 2023575)) (lf 16712114389)) (node (node (lf 303139) (lf 1080973874818842696) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 1062977069569114216) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 8707655929791062081578) (lf 1876163) (lf 1876163)) (lf 17249034487)) (node (node (lf 1053944578863022218) (lf 109964048269376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12101532526851584983048) (lf 936842190377009164) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638257865) (lf 9002893916859104002108) (lf 15638257865) (lf 15638257865)) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 16443220153) (lf 1008908582655885370) (lf 16443220153) (lf 16443220153)) (node (lf 123709085573321) (lf 1062939682751217700) (lf 123709085573321) (lf 123709085573321)) (lf 141303419363565)) (node (node (lf 1220629) (lf 13826023502) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 140751649472524) (lf 105015911276699) (lf 105015911276699)) (node (lf 761931) (lf 140753864228980) (lf 761931) (lf 761931)) (lf 16577781943)) (node (node (lf 1351813) (lf 1117015863829921888) (lf 1351813) (lf 1351813)) (node (lf 106115557105825) (lf 846764700003172360) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258149) (lf 1044949474168602666) (lf 7047258149) (lf 7047258149)) (lf 17249050849)) (node (node (lf 6936768500368374268044) (lf 116561923440716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 140751448145932) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 8560172060188781084734) (lf 16846266603) (lf 16846266603)) (lf 3195187)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 7449600043) (lf 102266124582942) (lf 7449600043) (lf 7449600043)) (node (lf 59928551661581) (lf 7010501416418004992014) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 1099008065410072684) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 9298059833138968330294) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 1062946279820984368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818464106941382832)) (node (node (lf 3959676955) (lf 102266125443130) (lf 3959676955) (lf 3959676955)) (node (lf 1548475) (lf 950362886877184042) (lf 1548475) (lf 1548475)) (node (lf 8389369941) (lf 8707718976887310499876) (lf 8389369941) (lf 8389369941)) (lf 8389615723)) (node (node (lf 15637733513) (lf 12886310976) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115941660810297348) (lf 1153024867827154952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1071971072335527984) (lf 7047274567) (lf 7047274567)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 3440973) (lf 1409392645) (lf 1409392645)) (node (lf 16174686381) (lf 1116994970222805022) (lf 16174686381) (lf 16174686381)) (node (lf 1062963875027697860) (lf 8707709957593427836942) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8855504637150434525356)) (node (node (lf 2080497671) (lf 3219847) (lf 2080497671) (lf 2080497671)) (node (lf 66524816023607) (lf 8855337980866691924032) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 1062952876890751036) (lf 581655) (lf 581655)) (lf 13724936103172250681444)) (node (node (lf 87971266199692) (lf 1080971125435793466) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356211743) (lf 140751649767472) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589619360) (lf 7010528451209908797478) (lf 140752589619360) (lf 140752589619360)) (lf 14020088513050675347516)) (node (node (lf 1044936280432214152) (lf 131953610063926) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893181639) (lf 792721504743063564) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642341) (lf 936852088934596664) (lf 66528037642341) (lf 66528037642341)) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3473751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8929061901273685835922) (lf 1117009263874179102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 1153055654555844622) (lf 131405666967695) (lf 131405666967695)) (lf 1080995317913796814)) (node (node (lf 149536802717708) (lf 12215148598) (lf 149536802717708) (lf 149536802717708)) (node (lf 34638710399027) (lf 9298276018015710412876) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 130855843659886) (lf 5973385289) (lf 5973385289)) (lf 16443547861)) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 1099008065611399276) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 936849888971784234) (lf 1892547) (lf 1892547)) (lf 17249001663)) (node (node (lf 130304007577771) (lf 123158187999296) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 1153019370537369612) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016101) (lf 1071971073140834364) (lf 16712016101) (lf 16712016101)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 12684927125) (lf 918844286689706056) (lf 12684927125) (lf 12684927125)) (node (lf 132505178579145) (lf 855775199403425830) (lf 132505178579145) (lf 132505178579145)) (lf 132507192074417)) (node (node (lf 1220755) (lf 16107462768) (lf 1220755) (lf 1220755)) (node (lf 138001260109995) (lf 116012436537358) (lf 138001260109995) (lf 138001260109995)) (node (lf 679963) (lf 936842191987621924) (lf 679963) (lf 679963)) (lf 13872496543863466164280)) (node (node (lf 1368103) (lf 1135039060579942512) (lf 1368103) (lf 1368103)) (node (lf 141300197630113) (lf 1071944681372106760) (lf 141300197630113) (lf 141300197630113)) (node (lf 7852564549) (lf 1153049059365027882) (lf 7852564549) (lf 7852564549)) (lf 17249018049)) (node (node (lf 8707709974640019669132) (lf 138552156323916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 936830095883141134) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1071971073275052094) (lf 16040943819) (lf 16040943819)) (lf 3178809))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 155653) (lf 155653)) (node (lf 7449485355) (lf 138552290541646) (lf 7449485355) (lf 7449485355)) (node (lf 13893214411) (lf 846764700405825550) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1044949475913433156) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 1098981675118133396) (lf 1008918478260535372) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1080978823360118984) (lf 846770199171924010) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507057856721)) (node (node (lf 14295408773) (lf 16913031292) (lf 14295408773) (lf 14295408773)) (node (lf 9224218816401005428890) (lf 116010289201200) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 1153018272636338212) (lf 1728715) (lf 1728715)) (lf 141303956283577)) (node (node (lf 127005875298439) (lf 12885426206) (lf 127005875298439) (lf 127005875298439)) (node (lf 9445602263833815416992) (lf 1153011673687425032) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638241477) (lf 936852088397725744) (lf 15638241477) (lf 15638241477)) (lf 141304224751841))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 7449600015) (lf 116559775957022) (lf 7449600015) (lf 7449600015)) (node (lf 12249124504285601103884) (lf 1153012773601722382) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091621) (lf 1153052362060709992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167489029) (lf 3228021) (lf 5167489029) (lf 5167489029)) (node (lf 105015642841239) (lf 9298167919530025418806) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098997070630109380) (lf 855781796473192498) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16577896691)) (node (node (lf 12550627475) (lf 123158389948512) (lf 12550627475) (lf 12550627475)) (node (lf 12953559213) (lf 1062965521945559082) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1044949473765949476) (lf 1843297) (lf 1843297)) (lf 16980599019)) (node (node (lf 15637880997) (lf 15033794656) (lf 15637880997) (lf 15637880997)) (node (lf 125908377215173) (lf 1062963870396416008) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 1153052358302613552) (lf 15638257863) (lf 15638257863)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 11289668611578869858322) (lf 1008911876090232862) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1695823) (lf 1153025967741452302) (lf 1695823) (lf 1695823)) (lf 62129856929871)) (node (node (lf 5301854223) (lf 3473789) (lf 5301854223) (lf 5301854223)) (node (lf 12953526455) (lf 8855446067257749012544) (lf 12953526455) (lf 12953526455)) (node (lf 2023641) (lf 1044939577892864062) (lf 2023641) (lf 2023641)) (lf 16712114419)) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 140751649865788) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 7010609516003201613862) (lf 942183) (lf 942183)) (lf 139105067245805)) (node (node (lf 129205167038635) (lf 112162668904506) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 140748226920460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 936853188714676284) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 12685041829) (lf 864791195556511798) (lf 12685041829) (lf 12685041829)) (node (lf 936862535504150670) (lf 1062963871201722388) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129722695729)) (node (node (lf 3422724115) (lf 13087752250) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 9298240000213807661152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 1099005863165591656) (lf 15101272277) (lf 15101272277)) (lf 2040055)) (node (node (lf 160531180961796) (lf 954876381639639118) (lf 160531180961796) (lf 160531180961796)) (node (lf 106115691421873) (lf 1152998479547695112) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990851) (lf 936853187506716714) (lf 1990851) (lf 1990851)) (lf 140754267586798)) (node (node (lf 97318390243469) (lf 113263120072776) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 8560145011103226118156) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016073) (lf 1153049060572987452) (lf 16712016073) (lf 16712016073)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 4228259855) (lf 138552693194836) (lf 4228259855) (lf 4228259855)) (node (lf 13893197963) (lf 1062937482520002574) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662989) (lf 1153049061109858372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9597722763) (lf 3342701) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1117009267364134996) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 140748898172970) (lf 696403) (lf 696403)) (lf 132507057660081)) (node (node (lf 3691241495) (lf 112163272884254) (lf 3691241495) (lf 3691241495)) (node (lf 1423205656265465914) (lf 17181597856) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1663131) (lf 7010609514903689986084) (lf 1663131) (lf 1663131)) (lf 9445854497302812360888)) (node (node (lf 11208532105) (lf 14227767326) (lf 11208532105) (lf 11208532105)) (node (lf 1630403) (lf 936845488643506184) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 8707718983484380266544) (lf 15906676901) (lf 15906676901)) (lf 141303956250849))) (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 11142328850567661928462) (lf 837769590141796382) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130305886871749) (lf 936845489046159374) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 1153055660998295662) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988677) (lf 3252619) (lf 11610988677) (lf 11610988677)) (node (lf 105015642742935) (lf 9298059835337991585850) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 855785095008075832) (lf 729159) (lf 729159)) (lf 16846315699)) (node (node (lf 12684894363) (lf 918841538581725238) (lf 12684894363) (lf 12684894363)) (node (lf 2072765) (lf 140751649718314) (lf 2072765) (lf 2072765)) (node (lf 193520556818520) (lf 140751448342564) (lf 193520556818520) (lf 193520556818520)) (lf 2056379)) (node (node (lf 15637815433) (lf 102266795671606) (lf 15637815433) (lf 15637815433)) (node (lf 7822338331541218279556) (lf 1153049057083326472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 936853188043587634) (lf 16040911015) (lf 16040911015)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 12550856883) (lf 927853678659469342) (lf 12550856883) (lf 12550856883)) (node (lf 12322920488879339945998) (lf 1062963870799069198) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13503521126143666995278)) (node (node (lf 13825597578) (lf 1335326) (lf 13825597578) (lf 13825597578)) (node (lf 136902151184567) (lf 8265096218100487585864) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728663) (lf 140750240350270) (lf 1728663) (lf 1728663)) (lf 139104933028053)) (node (node (lf 86441664369572064459407374) (lf 918844288233209928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325111) (lf 140751649931332) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 936853187238281254) (lf 1892581) (lf 1892581)) (lf 1153060609606910140)) (node (node (lf 1053944578930204834) (lf 131953878499386) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259970569) (lf 7010510422517748121612) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 936856487249608764) (lf 16175145191) (lf 16175145191)) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 16443138197) (lf 864793394579767354) (lf 16443138197) (lf 16443138197)) (node (lf 114912858317001) (lf 792723705108496420) (lf 114912858317001) (lf 114912858317001)) (lf 1657386792662138928)) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 140751649439752) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950553) (lf 140753327358060) (lf 16711950553) (lf 16711950553)) (lf 16577880247)) (node (node (lf 1315106069256880132) (lf 1117009268907638868) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691323553) (lf 936830095480487944) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315726437) (lf 936856486041649194) (lf 7315726437) (lf 7315726437)) (lf 137455464202430)) (node (node (lf 130304007577741) (lf 136352864600136) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035209) (lf 1044949472155336716) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 1153052359107919932) (lf 7315742763) (lf 7315742763)) (lf 3359023)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 2886000655) (lf 136355548954736) (lf 2886000655) (lf 2886000655)) (node (lf 42336231399437) (lf 6125057700878335901710) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144652) (lf 1071984268622545000) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407757334) (lf 8264979114614571089974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 882802294725836848) (lf 1728659) (lf 1728659)) (lf 141303419117745)) (node (node (lf 1269787) (lf 136352529055774) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 950356289807319082) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321741) (lf 1153024869706203172) (lf 6510321741) (lf 6510321741)) (lf 9445854496202495295672)) (node (node (lf 15637815463) (lf 16912449566) (lf 15637815463) (lf 15637815463)) (node (lf 46734143692805) (lf 936849886690082824) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892455) (lf 1153029268558086192) (lf 1892455) (lf 1892455)) (lf 9482761497348356702400))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 925745) (lf 864793387331960862) (lf 925745) (lf 925745)) (node (lf 114912724033677) (lf 936849887092736014) (lf 114912724033677) (lf 114912724033677)) (lf 139104127393965)) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 9150593969139103825978) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974931) (lf 855787294031331388) (lf 974931) (lf 974931)) (lf 68727329415253)) (node (node (lf 12684894357) (lf 900827140340645946) (lf 12684894357) (lf 12684894357)) (node (lf 4362592315) (lf 1044951123838697520) (lf 4362592315) (lf 4362592315)) (node (lf 141302345375905) (lf 1153052357497307172) (lf 141302345375905) (lf 141302345375905)) (lf 68727732084797)) (node (node (lf 1044931881714614408) (lf 113261912113206) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 936826797213990924) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1153029268692303922) (lf 1908841) (lf 1908841)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 16308986035) (lf 1117005965339246622) (lf 16308986035) (lf 16308986035)) (node (lf 114912858300559) (lf 1153049057485979662) (lf 114912858300559) (lf 114912858300559)) (lf 16175194319)) (node (node (lf 3288457229) (lf 1409091) (lf 3288457229) (lf 3288457229)) (node (lf 2039993) (lf 8855446073854818779212) (lf 2039993) (lf 2039993)) (node (lf 1108004269683425430) (lf 140750643003460) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 139104664461525)) (node (node (lf 319523) (lf 1117002671837872200) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 1071984268823871592) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 1153018273038991402) (lf 1876131) (lf 1876131)) (lf 17249034479)) (node (node (lf 97318390292645) (lf 112163071557696) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098123534344) (lf 1153014972490792972) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803301) (lf 1153029269363392572) (lf 136905372803301) (lf 136905372803301)) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 12416491669) (lf 1080966176693944378) (lf 12416491669) (lf 12416491669)) (node (lf 132505178595529) (lf 1098968479770247204) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107217)) (node (node (lf 151734014066692) (lf 14228676692) (lf 151734014066692) (lf 151734014066692)) (node (lf 138001528610995) (lf 950352989393338382) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007709) (lf 6272640672762163413028) (lf 1007709) (lf 1007709)) (lf 2039929)) (node (node (lf 1876133) (lf 1117015865977405536) (lf 1876133) (lf 1876133)) (node (lf 141300197728433) (lf 855771899257929736) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852630117) (lf 1062963872678117418) (lf 7852630117) (lf 7852630117)) (lf 17249050817)) (node (node (lf 8707709976289488486564) (lf 123158993305676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 9003074034455920082956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1153029269497610302) (lf 15906726091) (lf 15906726091)) (lf 3227955)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 7449436175) (lf 105564659515422) (lf 7449436175) (lf 7449436175)) (node (lf 12249124504285601153092) (lf 936838891976294414) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507057873069) (lf 140753327751276) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 8265060179407863906358) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762089264516544363790356) (lf 1071953479075741744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445818463007429755056)) (node (node (lf 10404224882845061103626) (lf 107214867365946) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107373) (lf 950363986388828202) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 8781505953182282924068) (lf 8389369933) (lf 8389369933)) (lf 8389615675)) (node (node (lf 12416589989) (lf 13423181896) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115943859833552900) (lf 936853185225015304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 140751448440880) (lf 7047274535) (lf 7047274535)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 900825483422728222) (lf 132504104607917) (lf 132504104607917)) (node (lf 936861435992506508) (lf 1153024868229808142) (lf 936861435992506508) (lf 936861435992506508)) (lf 9298240007368015970476)) (node (node (lf 253967) (lf 3375485) (lf 253967) (lf 253967)) (node (lf 171528109367350) (lf 9150485886046581620800) (lf 171528109367350) (lf 171528109367350)) (node (lf 974871) (lf 1071960076145508412) (lf 974871) (lf 974871)) (lf 13724918087124272316500)) (node (node (lf 103364831690900) (lf 1116999922454822970) (lf 103364831690900) (lf 103364831690900)) (node (lf 4362592287) (lf 1062965522885083192) (lf 4362592287) (lf 4362592287)) (node (lf 140752589553824) (lf 936842192121839654) (lf 140752589553824) (lf 140752589553824)) (lf 14020088513050675216444)) (node (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 846764700271607820) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227529) (lf 8707709980683172020280) (lf 62129454227529) (lf 62129454227529)) (lf 3490065))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 12685090995) (lf 1135023662652096542) (lf 12685090995) (lf 12685090995)) (node (lf 113813078204559) (lf 114359947919380) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 149536802717704) (lf 13087719478) (lf 149536802717704) (lf 149536802717704)) (node (lf 34638710399019) (lf 9150593980134220103758) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901717) (lf 134154378543220) (lf 8120901717) (lf 8120901717)) (lf 9298276040563618513108)) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 140753327775852) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 936852087995072554) (lf 1892515) (lf 1892515)) (lf 17248936127)) (node (node (lf 95119232770189) (lf 131954281152576) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 936852085981806604) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 1098992670905106492) (lf 15638241481) (lf 15638241481)) (lf 3260709))) (node (node (node (lf 1188989884648439812) (lf 3211625) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16443220133) (lf 927851485944463432) (lf 16443220133) (lf 16443220133)) (node (lf 132506252353741) (lf 114360350670886) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363537)) (node (node (lf 14295408787) (lf 16107724912) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 140747018493966) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007691) (lf 8781415881189735350308) (lf 1007691) (lf 1007691)) (lf 13872496543863466033208)) (node (node (lf 10847144912192639614982) (lf 1135043458626453624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7121298999747529801888) (lf 1098966279136378888) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852564517) (lf 1153051258388316202) (lf 7852564517) (lf 7852564517)) (lf 17248952545)) (node (node (lf 8707709976289488437388) (lf 116562057658446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 738678309348737038) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 140751448555582) (lf 16040943787) (lf 16040943787)) (lf 3211577))))) (node (node (node (node (node (lf 90119) (lf 3195197) (lf 90119) (lf 90119)) (node (lf 4228259879) (lf 123159530176596) (lf 4228259879) (lf 4228259879)) (node (lf 15772262603) (lf 855771899660582926) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 1062963874422947908) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3195245) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675520786580) (lf 1117005968829251662) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1080987069898670284) (lf 855777398426681386) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507057856689)) (node (node (lf 1237015) (lf 13087637534) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 116011228725310) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 7010564478907416199204) (lf 2056403) (lf 2056403)) (lf 141303956185305)) (node (node (lf 1035927981061849222) (lf 13422362654) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 936839991085285384) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8707709976285125509168) (lf 15638241445) (lf 15638241445)) (lf 141304224686305))) (node (node (node (lf 1335435) (lf 3211591) (lf 1335435) (lf 1335435)) (node (lf 11142112670088564097038) (lf 123156845821982) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 114912724082885) (lf 936842190511226894) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 1153055660595642472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1207006482449645572) (lf 3277173) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135802505322675) (lf 9150449853951027707962) (lf 135802505322675) (lf 135802505322675)) (node (lf 972894631594852500) (lf 114361155977266) (lf 972894631594852500) (lf 972894631594852500)) (lf 16846332147)) (node (node (lf 12550627467) (lf 131954482970736) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472877) (lf 1071972721200316458) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348696) (lf 1062963872275464228) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16980598971)) (node (node (lf 15637717129) (lf 16107536496) (lf 15637717129) (lf 15637717129)) (node (lf 117111478853765) (lf 1071971069651173384) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1153055656837546032) (lf 15638257831) (lf 15638257831)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9463472261) (lf 9463472261)) (node (lf 11289920815357227327522) (lf 1080969471201902622) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 61028197556239) (lf 936856484162600974) (lf 61028197556239) (lf 61028197556239)) (lf 7584211051)) (node (node (lf 9597698182) (lf 3506557) (lf 9597698182) (lf 9597698182)) (node (lf 1515703) (lf 9150593972437638709312) (lf 1515703) (lf 1515703)) (node (lf 1777815) (lf 1062953976402378814) (lf 1777815) (lf 1777815)) (lf 139104664576213)) (node (node (lf 10551960982613777399830) (lf 1080971125838446656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405495) (lf 140750105600060) (lf 106115691405495) (lf 106115691405495)) (node (lf 942187) (lf 936852087726637094) (lf 942187) (lf 942187)) (lf 141304224719085)) (node (node (lf 129204227498123) (lf 113262180548666) (lf 129204227498123) (lf 129204227498123)) (node (lf 1646665) (lf 7010501415318493364236) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044872) (lf 8560145037491505184828) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293461))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 16443220147) (lf 918834391085056054) (lf 16443220147) (lf 16443220147)) (node (lf 1071971074416656526) (lf 1153049057888632852) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1657386792662171752)) (node (node (lf 1812127763) (lf 12886237248) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550600218) (lf 9298276029010826690656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 140753058922600) (lf 14564368585) (lf 14564368585)) (lf 16712130791)) (node (node (lf 160535408844834) (lf 1008919577168183374) (lf 160535408844834) (lf 160535408844834)) (node (lf 106115691421857) (lf 720654014831771656) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990819) (lf 8560145027595900534826) (lf 1990819) (lf 1990819)) (lf 140754267586750)) (node (node (lf 130304007577765) (lf 116561655005256) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 1153025967607234572) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 8781713131959281877052) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162411)))) (node (node (node (node (lf 548875) (lf 3375425) (lf 548875) (lf 548875)) (node (lf 7449600049) (lf 131956428636256) (lf 7449600049) (lf 7449600049)) (node (lf 8634004080183119200394) (lf 1071944681774759950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 1153051260133146692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 3162479) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930791) (lf 1080987067414872160) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 828759099197292592) (lf 1745107) (lf 1745107)) (lf 141303419314385)) (node (node (lf 12282159251) (lf 116561319460894) (lf 12282159251) (lf 12282159251)) (node (lf 173731159187514) (lf 950352990869733412) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056347) (lf 936852087592419364) (lf 2056347) (lf 2056347)) (lf 9445854497302812229816)) (node (node (lf 15637733541) (lf 15033171998) (lf 15637733541) (lf 15637733541)) (node (lf 1663171) (lf 1153018270757289992) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 9002866888664269963312) (lf 16443547845) (lf 16443547845)) (lf 141303956250817))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 864791188308672542) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 1153018271159943182) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605)) (node (node (lf 13758472325) (lf 3375481) (lf 13758472325) (lf 13758472325)) (node (lf 7010591510958326464662) (lf 8265060181606887161914) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 114361558630456) (lf 974937) (lf 974937)) (lf 9224480056519836713138)) (node (node (lf 10403094669) (lf 954870335600754742) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 140748897640490) (lf 16980091053) (lf 16980091053)) (node (lf 141302345441489) (lf 1153049058962374692) (lf 141302345441489) (lf 141302345441489)) (lf 16846315707)) (node (node (lf 15637880969) (lf 105565330604086) (lf 15637880969) (lf 15637880969)) (node (lf 8412634141899923931268) (lf 1153051256106614792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 8707718984583891894322) (lf 16577781927) (lf 16577781927)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1008918473160097822) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879339913230) (lf 1071971070053826574) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16175194347)) (node (node (lf 13825597574) (lf 1597470) (lf 13825597574) (lf 13825597574)) (node (lf 16711622839) (lf 9298113886230101524552) (lf 16711622839) (lf 16711622839)) (node (lf 2023623) (lf 114362363936836) (lf 2023623) (lf 2023623)) (lf 16980582645)) (node (node (lf 15101075617) (lf 954873085252239432) (lf 15101075617) (lf 15101075617)) (node (lf 105565935583414) (lf 129756533751916) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925349) (lf 1153025969352065062) (lf 1925349) (lf 1925349)) (lf 1139548161054703804)) (node (node (lf 1053936882281627786) (lf 136351925076026) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101532535098123534404) (lf 936839991353720844) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835915977) (lf 8707746011679214305340) (lf 136904835915977) (lf 136904835915977)) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 12685090981) (lf 900822191598796858) (lf 12685090981) (lf 12685090981)) (node (lf 123709085573325) (lf 855774099891798052) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792527921200)) (node (node (lf 12013756563) (lf 13691805772) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 950352989259120652) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 1099009161700474990) (lf 16711885001) (lf 16711885001)) (lf 2023655)) (node (node (lf 1417381) (lf 1135023667417153620) (lf 1417381) (lf 1417381)) (node (lf 141300197744817) (lf 738678308946083848) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 8781532978078582079530) (lf 7852597349) (lf 7852597349)) (lf 17249050873)) (node (node (lf 103915460010125) (lf 138551887888456) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769540) (lf 1062963870664851468) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 1153055657642852412) (lf 7449960491) (lf 7449960491)) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 7449436199) (lf 138554572243056) (lf 7449436199) (lf 7449436199)) (node (lf 59928551710733) (lf 6272631653468280750094) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590604) (lf 140753059315816) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091763) (lf 9150422830154240180278) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 114361021759536) (lf 1744981) (lf 1744981)) (lf 9445818464107210014896)) (node (node (lf 2080595987) (lf 138549404860446) (lf 2080595987) (lf 2080595987)) (node (lf 12953559227) (lf 950357389318963242) (lf 12953559227) (lf 12953559227)) (node (lf 8389402717) (lf 936853187104063524) (lf 8389402717) (lf 8389402717)) (lf 2056315)) (node (node (lf 12416508041) (lf 12215222326) (lf 12416508041) (lf 12416508041)) (node (lf 55531042086981) (lf 936852085713371144) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 1044949474571255856) (lf 7449944167) (lf 7449944167)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 954865381221548062) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323533) (lf 1153022669206519822) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368016167116)) (node (node (lf 2080497675) (lf 3506553) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651826838) (lf 9298167921729048674362) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679959) (lf 114361827065916) (lf 679959) (lf 679959)) (lf 68727597867093)) (node (node (lf 12684894349) (lf 918841538850160698) (lf 12684894349) (lf 12684894349)) (node (lf 35738356244511) (lf 1062965522348212272) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589619408) (lf 1153055656032239652) (lf 140752589619408) (lf 140752589619408)) (lf 68727329366077)) (node (node (lf 1044936279761125512) (lf 116560447045686) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5302198343) (lf 1152999579327774732) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642343) (lf 140751448457266) (lf 66528037642343) (lf 66528037642343)) (lf 3375377))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 102816619585683) (lf 1135020364117164062) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967751) (lf 1153051256509267982) (lf 131405666967751) (lf 131405666967751)) (lf 16040943823)) (node (node (lf 3288457225) (lf 1597612) (lf 3288457225) (lf 3288457225)) (node (lf 16711688377) (lf 9150593979034708475980) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 127557308776552) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 352291) (lf 1135017070347386952) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 140753059340392) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925351) (lf 8707664936990316838954) (lf 1925351) (lf 1925351)) (lf 17249034431)) (node (node (lf 103915728511147) (lf 113262583201856) (lf 103915728511147) (lf 103915728511147)) (node (lf 12101532535098123517960) (lf 936845488911941644) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175145189) (lf 1044949475376562236) (lf 16175145189) (lf 16175145189)) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3228003) (lf 13356032135) (lf 13356032135)) (node (lf 16443187365) (lf 1116994973712973882) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353743) (lf 140748495519780) (lf 132506252353743) (lf 132506252353743)) (lf 132507192107185)) (node (node (lf 1243039678052057092) (lf 15033720928) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015911211163) (lf 950362884998135822) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 6936741473815424745508) (lf 761883) (lf 761883)) (lf 66528306077753)) (node (node (lf 11611185285) (lf 1135030264486920288) (lf 11611185285) (lf 11611185285)) (node (lf 106115288670369) (lf 114359947821064) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693637) (lf 1098992669697146922) (lf 7315693637) (lf 7315693637)) (lf 17249018097)) (node (node (lf 8707655931444491223180) (lf 131955086458956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 1153051256375050252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 1044949475510779966) (lf 15906726059) (lf 15906726059)) (lf 3309875)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 4228177935) (lf 109962706092062) (lf 4228177935) (lf 4228177935)) (node (lf 12249052438445024641036) (lf 1153011674090078222) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127639757) (lf 140753461969006) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015777091735) (lf 9150512902146787754038) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 1098975076840013872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1990771)) (node (node (lf 1269907) (lf 112161729380387) (lf 1269907) (lf 1269907)) (node (lf 16980091067) (lf 950367284923760682) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 1153025969217847332) (lf 794719) (lf 794719)) (lf 8255266875)) (node (node (lf 11879620745) (lf 13691617356) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 1153025967338799112) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1153049059767681072) (lf 7449927719) (lf 7449927719)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3539277) (lf 4630618117) (lf 4630618117)) (node (lf 16174817457) (lf 918839882200645662) (lf 16174817457) (lf 16174817457)) (node (lf 1062963875027697804) (lf 936853185627668494) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9298226494919463764140)) (node (node (lf 5301854223) (lf 3391869) (lf 5301854223) (lf 5301854223)) (node (lf 1405189058732695606) (lf 8265060184905422045248) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103367511432038938879508502) (lf 140750106132540) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724936101522781798484)) (node (node (lf 103364831690892) (lf 900827140743299136) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228341815) (lf 116012436914236) (lf 4228341815) (lf 4228341815)) (node (lf 843877) (lf 9002776811174164250662) (lf 843877) (lf 843877)) (lf 14020088513050138345532)) (node (node (lf 7181131819) (lf 138550679928886) (lf 7181131819) (lf 7181131819)) (node (lf 13490512007) (lf 855771899526365196) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 1153024871048380472) (lf 66528037642313) (lf 66528037642313)) (lf 3522833))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 12416606373) (lf 1080987063388209182) (lf 12416606373) (lf 12416606373)) (node (lf 131405532717199) (lf 936845489448812564) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946281)) (node (node (lf 149536802701320) (lf 12482723875) (lf 149536802701320) (lf 149536802701320)) (node (lf 33539064487979) (lf 9298239993616737894484) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 17181573280) (lf 6510288969) (lf 6510288969)) (lf 2023543)) (node (node (lf 1400995) (lf 1080976073842098252) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 140753461993582) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 8560136020396645777450) (lf 1990891) (lf 1990891)) (lf 16846348479)) (node (node (lf 130303739125925) (lf 136352327729216) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 8707709956493916209164) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 140751448539196) (lf 136905372803273) (lf 136905372803273)) (lf 3309861))) (node (node (node (lf 13490004103) (lf 3228009) (lf 13490004103) (lf 13490004103)) (node (lf 16443023509) (lf 1080973873275338824) (lf 16443023509) (lf 16443023509)) (node (lf 132506252353737) (lf 1071947981517602854) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363505)) (node (node (lf 1220741) (lf 16644333688) (lf 1220741) (lf 1220741)) (node (lf 9224227824150620029098) (lf 140751649488910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 614427) (lf 1153014974101405732) (lf 614427) (lf 614427)) (lf 13872496543862660726840)) (node (node (lf 12282290311) (lf 1409054) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545776) (lf 140748226887688) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778560549) (lf 1153052357899960362) (lf 6778560549) (lf 6778560549)) (lf 17248952513)) (node (node (lf 3288686631) (lf 123159127523406) (lf 3288686631) (lf 3288686631)) (node (lf 7181279307) (lf 747685508603494414) (lf 7181279307) (lf 7181279307)) (node (lf 16846250155) (lf 1153049060707205182) (lf 16846250155) (lf 16846250155)) (lf 3277113))))))
set_option maxRecDepth 524288 in
private def p31432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e243088ba90f322e1c0ce8b9500762e741478611175205542ba8b6d012e2da40d0826b00c62e8c5c883f901ca03423ccc15b060e072c733826b0c3f048c18045498442087c74741c980762e741098b8681a32284122403b8c222ea430f827d172e2e9401d8b890bda2e1c0aa857516da06745ca826b1722039414682df048a1fd43cf87e914ce070201dc6111752187c5c381550aea2db40bb819d172a056c0e481a104d62e8c5c880e5051a0344042809701222da45b1806300760fe43f2879b0f321fcc0088549049103465b68b9101ca055457581cf0396158430085fd05b20bdc5d382450fe61e6c3f283f9044601745b4802f01e2134423180d083932e940ad801500a201640e78b631742110c2fe841b03922e9a3fdc27d172d1ec63f888b90ff5187e5d581770c3d1e8e1358b908c232e1c30887a303422e8a3d1c1770f622e440ce8b95051e2e741328b970f461cdc5d28bab0c3f0dbc30f47a38f622e44132819d172a1bdc2b7857516da167440385c5078e228c36088a50f3e20243d185c09d3b0e2c02c8593075d1e8e0bb819d172a0a3c5ce8e9d0f462e9274ec65f1ce32eac54fc75d174d228e24b8499174222061c580590b260ec2403c177033a2e5437b856f0f622e442ba8b6d10fa1e6c403888711461b0435d84970932151c5d0838b00b2164c1d9841104ca1e8c30b8ba48f8f0bc472047a3972e0c441a88bab0c3f1a2c1204611970e1ec45c8857516da05dc0ce8b9503422e8c2b786f70b3a187c24b849917420e2c02c859307660ec420883c704ca17145cb887d11021e6c3d188870ffe2eac738865d0d1619fc5d28ba70e6e17ac308461f970e06845d1859d033a2e5437b856f0f622e44358857516da056c57587c717420e2c02c859304ca3a742e085c50cba0f1c1d883af0952130c26284e909ca187c15f87fd0f36228c360873317562ddc1bd87948c3f19745cb838b17462e5437b86b106a22eac1a98795173a1d5c3ae874f174e16cc216861f08c609443258a9e9d3b055443d887d0f2e1e6c3f187c307f2000474e47c783422e8c2ce819d172a1bdc2b781550aea2db402187c70cba170443d887d0f2e1e6c3f187c307f23a7600480f68f8f06845d18177033a2e5437b856f1ce21ff43cd88a30f8e1b02738cb95057e0d4412047c782ee1ec45c887330f8e2e9439b8265172d1f1e2c68e708f4f1e9c3e34e9391721f9a3d8c177033a2e5414681550d4615d45b680e504921fc43cb887b0ff606845d1856f0dee167415f85c106a21974120457582ee15d45d2858d03120684134827f170e2e8c5c88ba90ade1ec43998bab0d1639c631c85f10bee39c2450c7e511761fca3d8c6a302b206743d88b948aeb06745ca827b04d209fc5cb8b9117521cdc0ac86a30aea1ec60c481a1170e2e8c14686f70d7622843cb87e30fe20fe40048248873b00740e741e39cb605020bbc39d1742164c0f38ba503c62e5c0f28b6303aa2e240bb80890bda3a4c5b687b1172209ac5d4857517521cdc5b6803b011217b45758e9d0c2e029c44587b590c61ed274ec38b08220ebc1d987c189ce12a23d8c03b071602240ab82df01ca07043f387970f621f0405380f70822125c1d94e938bda055c13a826904fe2e545c88ba905be15d439b86a303821f9c3f487970f3e201445087f5061a1aec15d8246873b07945b181d5171202240f38ba50bda055c0f18b970aee106c01f839d17220b7c0e08e930fcd0e7601f838704d209ac5b68ba90932029c1ce8e9b8f66208645688209d271e5c7494e918112029a533c217174e299c33f8baa94cf084c5ce808916c6079448fc24106da2dda0e4c921042e088c5c48b690392025c0e541c98bfa2e9c2fb8ba50bd207245c38e9104422e345ce82f11722247c1a68a66923f247c1468b95033a06ac5c18ba30af2197c30a81671d332224510c8ad0fb507262fe86011442072474bc071018d28865b48467150603145104e958c0202740e84e938f62029a43bc79f10ee152a748cb87124208bc739820904163a3e5b48ba7012e3a362fe81ce8c83139429c463d8c7a153c3204e8b8f6e033e46587ca819b033400e80ce9c5b389c715865f1c593a262f381a10b0207ea743c1211d0b02742884e838d52160c36e4e81829e0c8c73fc2d1070939f626080950132144273dc0970bee074a73cc3611cef22cc45a88129ceb14cc29887650a16118a416c89b105939ce5c38b8d03fe2e22738cb89042e2e9a737c48f09ca1352736c46f080a11921f3c3e707b61352735c5fd0cb539a6178825b0abe074a733c5ff039d39961828e638e621cbc2b443f98b3a05f21f9c3f909860fca730c38b0946163c1d94e5f817a39722fcc5fb0bf2144272ec0c11315396e08f8121005d396643385c99182213a2e3c5c90a7e171a72bc8c110cd39561fe841e9ca7056c0ae81b68ea713543a98510909313543af85108f571eac4244e518eba14da727c3bb080a11b42324e4d88e6392e1dd84689c930eec23984649c8f1cb43b44e4588f214da721c7270e9d39062fe81d29c7f0cbc0a142ff8396073c09185ff0c02144217ec2ff0a1e0bf271ec5ed0c2538ee32b80ca9c73160c2f3461f8c3e18be31785689c6f188431885689c6b0cec0494e338a3e136428985289c6314542954093821a051a047c08f01261442717c15302d1) (ReplayFast.packedGroup 6 0x22b4404835306211f1e01d8b830af2005402b8ba10836185c2f481d28d6700ec5c181530af200f40058b9502da1f6c456880905b20bc45ce860986a60c2a217c097039d0da62c4874a80173b1c01d8b8306d22d8c01e842f174a098c5d4857d00160b640a987370d650da62178ba500762e0c1318ba90afa002c16c87c702a60da40f48b970e6e1acc01d8a9f17050da601d8b83153e10bc5d2803b1706098c5d4857d00160b640a9816d0fb622b4404836917120bbc7548b9686d31f6c4568889085e2e9401d8b8304c62ea42be800b0f8e18245ce836905d62e5c12087370cba38f2217c00b1046048c2174ea18026031a411c72d0015201e4318822885f002c16c87c700762e0c0a9842f03d6076c0f6830317122d8c0448ea1100e0702750c03b170600f40a987e9115a1f6c1318ea0885f0584575842f0bee3a140e74ea78f321f5a217cb8900161f1c12e830306d210bc1204ea1975215f40b6442f8cee2e9c10b842e953f01041308b6c8d6705b4345c7db115a2024187461988621442304c213085f06445c34299842608845c48e41174d0a5e217851081df16742e2400b84c62ea41308b6d04ba2e5c3e381610c12002c077825b052e0a645ce8b8704262e240ec83f98122072a077c03b1706054c2be804102da1f7444887c502c2038407780f7004a2bac1fc861917110fe60ec83f91d2a3a9230cc499174200ec5c181530afa01040b687db115a202444486190b0a162c5d18ba50e6e0c3c74782dd14f1186624c8ba1092e00b400b803b170615f41d98ea108222e9439b85ed0c2d002e0058b62801f058401d8b8302a6074c012809704b62da4144806302f9002e1308b6d04ba2e5c304803b1706054c1318ba90afa01040b687dd11221f143ed88ad0f661f6445d887d0fae22e443987c702c206ac0c882c717462e1c12d859d002e00b407080f7092e12645d0800b0a9e17a41d983b108220f1c05385c5001e1acc2a5400b89322e8424b859d00762e0c0a9857d008205b43ed88ad0f661f6445d887d1d4e029c20883b3075a162c1e38ba50b8a170c39b86b300162eaa304c03b1706054c1318ba90afa09845b6804102da1f6c45687b3111209745cb87c702c215442af85650d3e1ab40d5819117462e1c5d5868b0c122e9430c87330c6e18e420881db03da3afa30cc1610f8e09845b6825d172e098c5d485510abe159434f86ad03562e8c0c88b87175618245d2803b1706054c2be804102da1f6c45688890d161f7444888a710121ecc35f861916c60c3c75380a7082218ec0ed8b8905ba2e7410b8a9e9d4f02140448eb88c331264761460980762e0c0a9857d008205b43ed88ad111216743ee8891114e1f6445d887d15d61cdc35f849709322e8430c800b16c6014c1d984110c2e023c2f68b8907f307640e8400b80762e0c0a9804102da1f6c45688891d1e2e9c2ce88090f661f5c45c88730fc60c3c18883f90016001c2a58609014d0fe601d8b8302a60fe41998ea68c33170c30c83c708220eaa747c65f1d811a2e01d8b830afa197433f868b1d1d3b361df802e9d7f2d8c7488b889d1f2e9c5d287371d8139ce1c3849907351f1e5c687c71ce60a640b08e8f030e16b45d3820517120bc41078b9c9d1f01c45b4825d172e3a3c3ed88ad10123afc1018b889ce71f1c14c8e7317193b2e0b085570abe061c00f825a9d9305847644e7382c239cc764c01d004a061c2ac825a9ce705847398187003e01c412d8b690abe080c75c4e738aae16b40e98ba7040a2e223e3cb8d02c22e1c1048e730416081c5b48ba7173a025c3e34ec784ba2e5a09cc041007a2db409c8b629d1f00ec5c18ec504c62ea2018c58900762e0c0188045008200f45d08b6d16c60e2c2518e8e9d8b054c2be81669d872e840298ea09d8317ac3094ebf85b20bc45ce8ebd86aa0c2a75dc7db115a20241854eb983a62e2275bc65d0c6d3ad627384d49d6700ec7308b829d6300f4730c15302c922ae01e887f82a615cc0b647a980ae398238ac7a911551c3638684c50e29062e456887e807700ec5c6818b171208045ce818b171200ec5c68eaf840a39c2092c127024a00ba755c071030d3a9e3ae8b9c94f339c45ce42ed919622ba0c5c18b172a00ec5c68a7906ae2e741ac8b9705da05bc0ad8eaf039529e601d8b8d1d5e3a9c5ce8eab170e063c0b7803b171a056c75981cb039e17dc2fe8ba70d3229e41a382111d622da2759c18f174605bc01d8b8d02b619940e48ba49d6301c40e78557030d3a9e753803b171a3abe04880971d5d3a9e01d8b8d1d4e17f41078ba69d4f05bc7534eaf96d203545b14ead8b1a18e20c5c18b170e3aae01d8b8d02b608241058b69174e025c2fe816f039d3aa639b830e9d4f056c0e74ea58bfe1442751c13716ed3a8624b849917423a7e1c58e8f88720eca733c42d0a211fc645c87f094cf142c21f48a98d7e03dc3d388a89147104424b849911430ecc5d0488d80e61352403cbab0bde2a7a3fdc38b07651fce44888a68f472e9c5b480971c811e7e1ac830a8f371ea4446479991721f8a3cbc6370c2317cc2fa8510830b15a401781850ad200bc379857582220ada01dc189007515263f88797100a0c2a0e4c5f7039d00ee3088ba900761fea0bbc0e5048903461098549171100ee01d8b9d0c222ea406882db0f4503460bb803b0392)) (q (ReplayFast.packedGroup 6 0x1b942e585690e56193c3b2439d90de1f4a1bac7850a750dbe03d80dc86d321b443788b685eb0d74177c7cb1196203a14cc6e50da613a43874169808a05a2112c4e7094d08061cf84a683af024474641398b6216bc26a40d18e5a00c63788766801f160431d400b8076003c00581b10062003c0058161007603445ce82a31d963b2409c81d316d216545c4413982ca06ea068c00f171a03441008b8881a300c40078b8d02c2083c10687a28063002c5ca800f171a0b640688b9d06ae04e45c482ef172e3aec01841658b4e3aaa09cc00f171a03441008b9c81a3003c5c682f11d5e2e22007c03b170604e45b1803d01a2003c0a981d705b20bc45c4816501121f5c45c87e7038217b42f78ba505ea2e9a0ebc2251712075c5d5422581a2003c0b081cb039a009404b85fd10462da45d38223170d075e068836f03ae19fc5d38217170e0a8c1a741d781a20dbc451413982c2003c09c83f91712075c7518b9683af08945d280d102c20a641b48ba7042e2e1c151807103ad0da6068800f05eb19dc48f42f38b4206da14cc225174a04e401887d711721f9c068800f02c22da40458215170e0a8c14c821d174e16b433b81870cb6007c03b825b08ca1544218863a844b03440b08369001e0894179822501a2003c0b08215170e08741518ba70b5a061c00980b2844b17b401d8b830af200c43ed88ad1112034400782f482730344007803b1706054c16c82f1171200c43eb87db117222b43f3888902722e942bc85ed038202140458b69044a0bd620886150cba247a179c22516d104e657580d105ea0bcc30c82f117120bac007816102720da600e808d16d2087410a8ba7170e16b41518186827308945b4821d027217c45d342259d4202ca09cc21d174e19dc31e863b0eba0da2068c80b173a003c0b0813901a22e1a09cc225171204e41268b9d02c20dd40c385ad04362e9a1bacb9d00e208645b4422582722e74007800b172a058417782fb172e0d4c1268a65051e2e1c1ba8ba70eda08942d787e286eb16b42fe839d030d04e65ce800f00162e5409c8b9706a6202c5368343143904e65ce88a106ea002c5ca8ba304ce2ea437b803b170615cc09c87d9117621f44518bab00762e0c2b9865d0cfe17042cb8ba69147003c120416b8bee073209cc03b1706054c09c816a914306545c38161001e03421bac3751755202e5bb837b17551f8e7558b688f8f1b9438846b385b20c2a2cac21d1ce10aae16c834e83af1f8c0c3400f82c21acc5c387c700e2075c0078b8900162e545758595172e00c43ec87db117622b43fe8809047208ec3f1818705120a8c15482ab173a0d4c16e821b057e0c345d386f517561ccc32d879508c213542998b768fc701c401887d711721f9c2ac81810b5a2e9c2f787e3004a031a3f1c16100762e0c0a9825b05b2070404280c68b2b003c5c481e916c6022401d8b83007a07ac5d285ed0af21acc5c3815302d21f5c3ec88b911761f9c3fe81c10b2a2e7419f8335032a2e8c0058b9504ce0afc37b8ba88b2b003c5c481eb174a17b401d8b8302a607a45b180890fce070416c888f0d662e1c3e3807102c20a8c0c381950ab216542d68ba304b62e9c32f80250c9a111406547c7801e2e245b48219043a29e2018c03b1706054c01846b3801e2e243598213173900c60b38ec502ca15e45d4803117491ace0078b89042e39c230bc06f09a9128626184c51ce90ece448880a86231c843a541d7801e2e240eb8b87042e2e9c10a8b690cae03320ebc03b1706075c5b181ed174a15e40078b8902a6059c0f48b970bd200ec5c181530fae22e43f3831103820b6414c43118aae0584042808b16d201c40c382a3173a086c71d8ba6853317a401d8b8302a6070416e82991739075e2f4800f171200ec5c18153007a02240eb8ba50be22e9c75987d711721f9c0e0821b05b2085c5ce8b8705330a8c76541d7807602840078605065607ea0b6c6e909de1794388400f8016058401d8b8302a6075c0ed81d9172e2e945b18579007a05b43ed87dd115a224444487c50d66003c5b683110532096c0128017005a038414381d31c8203dc2a785e9174e125c1d986170c2a1ccc32f86dd17561c0c5d143b38822106c450431180762e0c0a98579007a05b43ee8891114e1f6c45687b302c215442af85650d3e1aa40e98ba9002a021439b86bf1146029a14cc1d916c6075c01d8b8302a6076c5d28579007a002c0b687db115a1ecc0b08aeb053200540148085038e029c143841108362e842c783b3075e15a425086f3077a0fdc26a85a70b420a945c38ba704422e7214cc1d916c600ec5c1815303b62e942bc803d02da1f5c45c87e302c2074c72085ff174e0c445ce8299170e0aac3b6429982c20a62188c28900762e0c0a982a3170e167c0be822300ba031c5b4400f80762e0c0a981db174a15e40ec8b63007a075c5cb816d0fae22e43f186b30fb622b4444816101d609b45d487370f8e0c445ce8823170e2a7c1448251001e074c7208561174e00bc2cf805d02f9003e01d8b8302a6076c5d2857903b22d8c01e816d0fb622b444487d711721f8c0b08029038e003c2ca85430b3a15a430b8ba3083616145d04a9f81d60584575825b1cd21ab4743409b81361442411c1610546096c7348559003a061a188c73700762e0c0a98579007a002c5ca816d0fb6) (ReplayFast.packedGroup 6 0x1dcc7344e8f8ee60342718c585075d15d60bf8574897312e437c48c19072230471883910d6212aa734c6f11dad12e625c83ce9c6316fc38048cb819e219429648c1905620e42df83cf09721bfa45dc7210ec922e67998764916b0ff422448b388521442456c585075505ce0ba81730ff5229637487109137012402684a6912301b426a488f8d62181439c4887821e00ba442c41d089221e6784883690eb1ddc79145218a423ce2439c51f1c6121be28f88a490db147c43642ff82be0bfa1fcc77707f11f6e28987da90c70584734485588ea21520b4c57f02d121862b68e8e82d7057c0b5417782b205da0a4c523029114b628f852c84930564124424782b2091a125c159049509160ac82448383055c0e04399870e0e621cdc3870735059e0a9816688971484225449f891a127a24dc48d093514ae28f852a829b148c0a641458a4605120a5c523029511462908450889f148422744498a421122226c52108991ef643787bc905f21bc417479d915a1e7241ac8bb1069207e45d881e8f8722ec3e147d991761f6242fc8bb110d20f644d883c8f77226c3dd4827916a209a41cc8b5116520c646088309067230441c480d919620ca401c8cb10051fb646587ec8f4320343d0485d901a2212412c80d1049100e43184028f5f218c3d747ff91221ffa3e2c8910f89152e45c854a823b22e408e485b9172223a2a5c8730a95216643c854a906b21d42a5450390c2140a419c85d0a0520c642f8502897f216c25f482790b212fa201c83308051f2641884028f4320d420143b9904e0ee208ec7c9023900463d080108f3b1e740084f458b3a05f60aa817c8a4f147c2934f43821a051e29181469c6b148c71a4225891e08920b2c15d02c910be0af842e82db0b3c0b641d782be075a73dc15f1cf53d062d68e6a9c83057c72043ab87160eaa1d8c38b07611abe24986ae81e31254078418782ba061a0e5c15f039512ae24784aa894f123c253440f871e103a1d6c38b07590ebe1c583ae878b0e341e241d382be074a0e6c15f039907460af81d0839f057c0e74b9180162e4212dc16104b53c9e2758f269e031c847804ef586963bd274ac15f1d2939162758e449dbf1df476f4f3f809a10f279ec01501913cee3bb8712895313a4247810309513ce60a284ff089512a636984a89e6f101421f4f358d9e0cb4390876f0e95165637785949e671b54363891e9e633cac796874c9e5f1b2448f4eef891e040c7774f2d8c363b82795c6250dae1d42794c3bb09a93c9e23c85389e4b206c4634f238e1e1c4c36283f88a53147c2944f1b88de10ea44cc813102a22d444d88b311321bfc33686df0c861d92420c4b11e350bb617688409e431c9439185689e3f143c3a7482b916a20aa3fac8ad0fe92e9e37486cf174d3c7624a84d49e0f1bc41a7449d891a12723e5cf070f953bae2918eea9e37148c1b0880f1026232c45a87cb1166051c25e86fe9e3317c47704f178726383278acf090f6d3c4e45988b5112d3bfe2748efe9e231b943874f0f87260f3a3d2c01110c61e92786c1271d1b057c7464f0b891a03cc24f40938a460d14049485587763a8240dc86f10a91efe40d87be9e13232c4204f079196224a0e4c15f03911e1e3c38ede9dff123c77f4201891e0802782c89b11313c0e26384d30e1d3c063b786e50ecd3bfe36684a8917f01ec1fb47ef91361fba17ac52305e90ac615888be873b148c11880bd073a0d7a77ec82310213b9677286fc9d5704147554efb880a144277cc50d08812996396812314c90ac646088b0855f0abc26982b09def1dfc1c04eb98b7e3ae437c4ef58de23bce3ba8ed69de3123435b849e9ddf1b642544eed86120d72068c34d01a13bae0a382ef85de0d82774c45b01993b9e32f87389dcb172445847c1891e1f02771c48d0726126a3fcc8cb0ff1215e4658857097d3b8637586ef0ad1214619d88511cad3b7e23f8edd89d614da428c7cb0612214240cc81b10313b6e11883609db30cb409e48479136211a76bc7210ecd3b5636c874a9da710142314ed18f1614ea767c5bf0c1e3782763c7730a753b0e27185bf0dfd3b061a3831706f93afe24985109d7312e41ea4eb38dd21c3a5b6c47d0a6d149e26f852690db203c40b88cb10de1f2c4368b6d028d1f5640d87d49d5f183c71546e38dce1b8c2b44eab81fa00ba754c727063e1d2a17ac2f5028d22964078817119621bc3e5886d028e13dc29446bb861e1aec40488ad11493a8e2028ea18caa118a45bc8b70f95228639587290ad11f4e3e988a106bd39d618d81409ce3123c2544e57821a202a71ec5170a3e2194295439d902e0e740a44e3b995a0d6464944a5891e12925d4c86f10d92e9e164870e97470cb43a54b95877e13521fcc5d507f12e1e321866c9707140c225885f1182210a5b6c4b10a512a7e36286d10ad129e6119836094db1c74184873c94cb09341804a1d8eca247e32786530ad122de4658864914f38cc1ae88a390da228643788168bbf13bc2ef87128f2313b43c846298c521d323c8c14f0f212146465880f06b9213e27687790a7520a61dd83f69047230445f480b8a460cdc08d81468f231e4429d47e7909e230441447e3916a21423edc48d09b2127c3d1ce591c6516c639686e50ef60d243b345af909e23043e6437589da0dd22cac5a10ec910c672b88be87f3))) (q (q (ReplayFast.packedGroup 6 0xb2e1659038a07f268c4d2897f207b265c811c10d204638ca81dc2d1207308fc1bf50378f1e177a81ac3b70182113a819c4ef0ef61b94812c2d32049408645b8e32a0370b4c2ef40b79336053c05b89a49eeb174479040b7816e266c77a901b1346265c289852912fe23564328801821a408205bc0b713491e863e887bb046a02ee05e80dc816f02ec05b84f1098e13144cd89a312fe38cc432886b019e3c143d08997059a235c469877b06961d9c3b582b70e56190c2d68323153e0dfc386822f0b6a19b23d0cfcf0b622662303c6d10bb61c3228fc7130ece1dac36885a1114102de28f80bb2036266c81988d5133a268c4d5897f1eea16fc24685131c661adc432886710d2033c784882310721c0437c84bd0dc214844cb90351332046c38e82bd028a1ce44068801016e181c3d0503586960c5c53250339336268c4bf89a91c66219406788d711a61dec37285b113323f3c4cb834b059a1d9c3b5870f0e261cac39490318b42160c2b4502390ca40860678f11868a3c421dcc8a10ec902ee4cd83b90176269426289a312fe38cc43280cf20423bd44cb50219de60cc41a48f4302362662468c601013a073a05dc0bb1349024e06780928177266c80d82d10772266c27784c7098a0f1c4d189ab12fe26a47198865019e1fb405d834b056e05ec05e823520423f644cc40bb91aa234405d8996a0430c5c091872d06061db40de864304513d5e30782350cd50ee61dc8f57133540762e985dd0ad13d5e4d28ef511a6235c4d189971d6638cc1a4886512fe266478cc0cf1f9d3c4605e814a9d6720d419487210eea1d342c48ef31e321da241ac7750e420ca43a547c98b121f0e2f8856887730ee44d1470f8ef63c421dcc3b91355182e157818905050ee628d848d1336406c16883c711aa2694191851f1c6625fc43388710b921efc1dc89970e1e1f0c811849b093e010c079882306961bc41bf8767045e1c5c28781410e7220c4050860f0c16181c06d8399016e02fc41087c88f871ac435b8eb313511c3e1e3899b12fe38cc43385c90a3e146c246870f2046126c24f804310ca033c4cd877b135202f40a284bb0f851c3e35b877b13510ee67198865019e219c46a88d11336043405d89a90ef61b9438785b10d6226648118f568177043471988691072219406788670a3e123435b8f610dc2408c81086f910ae051c05f80bb0ae216dc1a083b9203a1c6438d8834a0570054815502f849a40b63968300a05702ac0f150298182288a813c0a1028140962f28712a047140408d901ca043052c1a081450a02407280fc0bf0289407641185c90a36126c24f873d0e72010c185860f0c1620244108398a037268c26c89a4a03338bc412c8250fc1405e2f0870ca02b196432b8568a027162c1d750118eca1d9c3218331200a113a807c8c30e71403645e8738a01702fc7b64f5f89363d7c21250098e3a2032803c0a10285401642587d502913f467e88144a007033c0a450018b1e0eaa7ffc7791e213ff620484409ff72ea429448c98f7e23227fcc72d0ed93a8e2388ea29fef0eec2314ff589fa108a7f9c839105612e27f8c6550ec93cb63128f2c9fdf014c1d64fed8a1a10fa7f5c58f07613fa628984d907263d6a7f3c3b10b1610fa76cced91e3f0cb478f4fe58e421d22290c3b70a411f0e25e87c29fc73eb43a74f638e4e3d8a7dec32d1f791ff61a6876c8f8721a441c88650dfa215c0868109057a03d43e187fc90eb1b9443a4fe18ede1c847efc6e50ec93f6608d8fd89fbb176c2b44fdb970e05127ecc34302912e1e05a80d7170e11aa7ebc40508d53d4605e83b71ea13f561408e83050d3f4e423886a9fa312ec2254fcf8682046c7a14fcd846a19ba7e5c44f089a12ec27f81449f9301ac0d94fc78a161d3a7e2c7730e953f0e2d0865a9f833b9424f4fbf8f4a16dc42c4fbd8e421d3a7ddc053075d3c9679287389f730cc43b54f718bc23dc27dbc2d51e753dc616a8f709f6b0b543e34fb3884613f439c4fb18d62126a7d7c52502a13eb628584408de7060437985b29f57181434b4fa98a6a05427d3c04d01053e9605e81449f47192c2264fa18bca176c1d74f9382460c7c3938f929f3f019c0414521817e14827cec72d0ecd3e6e0608c2e9ebb048c3968f5c9f331b947c54f978ece1d941988643029611347cac8470fa12e560378b949f271d343a585110b1217d431d4f0b8d623c2a7c8c45b0ed93e3e16a871087ab16d41ea4f8d897a1bf27c5c2d50e251bb637682510d5d3e262728eee9f0f1dcc7224f8589ca14da42fc85f10f93e0e02480829f03160c71c85590db91f9e1eb810f8fce126a078c10f01e13dbe0558f6e9eff025c7464f7d8f9e21142904f7b8c0a19aa7bcc5f908be103a7bbc4e71ddd3dd61c98f609ee71bc426a4f3b8dca3cea7b8c7770e193dbe204843c9edb0edc2254f6b906a21f27b4c04d0759221e08888869ecf13b43c285369ecb1fec2c5858f0e9d3d8e18f874e9ec3144c35b8e599c66396424d4f5f907a214a7aec76508a614427adc49d0b92219c29447ab8f5622727acc60f0cd53d5e1a081469eab16d438840f1849e03c27a9c58f075d3d46325844e9e9f0ff42254f4d89fe112a7a5c5130d6e14a472c849e9e9316b40c34f478bf2196a79cc4ab1d3a0a1a799c7210ed13c8e5108e608077002c01d82829cd3) (ReplayFast.packedGroup 6 0xc640b78282a2031ddc7ef50ff9daa18dc2f987649e4b146c792849ea1fb128c1d84fdd8ba23f7228fc4ed0ef21b9428f8ffe8e771cec27a87409e9713847a54e9f80a6162c74f50fb80f6037a87cc0c114ad43de0b0815f0609419e048906691531a8c45450f5a1e238ba879c079005d1c5638a87e0a1e31ebc3ef4a3d94860e4c51e40e181c21fc412250ef8fc21e6c30950ed8bd61852875c54f03a543a6030817ca14315cc33185972142059a873c66321cb165c2e150dd80d600ba86dc65d1da943463118568a16f025c72050b58686046c4655073806e38ba03bc07700e21192217c5f703b610ba835c57920763a6430a504d8b2e15cc850903b807a38ba7afc53f0a861852465c0bf11960522779c31f2161134e26987650ece16b415681869dab17c431b46cd89d21b342524eb387d2161402683b09c9f136c7af4dc78b0216243854d678422088c6a14d5f89be14b269dc071052534e618c902e9a3302c40a04ce389c616fc7f9492f839a074c04881fc8bb7176c3884929809a16141f483ae921317dc2c681df0c75092e6748c9d0cca338a001c7750e420ca43a6800306521dd41258eb3125224bc3ba83290e421da433b862b121124be2b0855321c618ea495c1d303e524a639083290eea3b52001c24b1d6615840148635039e18d4001491b89c2246c296491d9e0a21aa001c24b1d663bcc01686eb1dea000c81f825a923742dc435400384963acc00183290eea0bf448e8d591b560b746d847f5878e179a125c24b11a51a762c5858f0ea118be32a84830d390016075825a80071dd439087691b8e17c400183290496090c7798ef51a3218bc002829305a224bc402462f84860ca439087750ed2092c6e385f11daa242468c82fd0cee3bcc37786eb123618ec36b858d05a20a0a002c0051a760b6c69c40038eea1c84194874d0eea1c843b485f100060a44194824b04863bcc37786eb1dea0b4481d892f1a320bf431d90db125224ac31740038fea371c3ba87210ed217c41948ed50496090c3998351121234646af904d0b1a162c0018d669abf3bcc3ba87210ed217c4402824306520bf412586ef0dd6132c78086770c76246c6af85e70cb6101472785111e870254063491b923624743174dc78eea0ca46a2c7210e9924261a880b707051fd619487750e421d3477986ef0eea1c843b487f50cee17c432d83290486092c26282d1125e18ec86b8ef30eea1c843b487f50cee17c4125832904860b441c08d1905fa08bc7808908925f05d436b828292131bbc2f8865b0c0a090c32186eb0dbe132c26287211dea20d477786b10dae18ec40284050a22045409481210502031c0ad8e4f202a41cc47e8df31a8a24bc6e3851312120a348354df392ea16fc4a84dc79e8623726a2d0b70fa1346685a90d0900b00840118ee08feb1dd419490dc84970ca43ba90e28007000c68c400585be0b8c6a240039b8e37cc2bf82df061a0014404880514423a4c7178003038100162a3854105be0c344048a210fea38bc002824aa1c70b44870c23906fd437e16f8d6aa0d741ac48a492f925e24e47e7890ea0770ca43ba903aa1bb0b441bf50db85c60b6c6b14d5fa1b60b8c16d8d5ea1b7371c16f8d66a1b31efc43850d788de14da86ac15b02be33fa869c2e3191943462fe81cca19f139429d50cd87de06bc1f850cb89c214a245cc8b90e99432622684f30a51431e3b4876b0dde2282862c5150a51430e06b8c12a183120c85fc69d08b61a5a85ec15d02b606d202ac055095542ee2ad85610cb542e62a7865a8527061c37785ad0ed905660aa8159052542de782866aa16b0bf41808127039d42ce28b852889f31f4442387cf0a4602fc1db882709f2112a858c123027d04e609c8186a15f1034017420189ce0802856c5f5081d31fe1048c7ea157013c02984a691731c8479688b8897f112c42384bea1533b843b550a78e3a1cf2852c08d0195428e6ce80d917e542862e1909f90ba1f8284ec7cd1f9d426e8108f42a13302b4017462f8be218ba84bc6350e9942563d78882a127116c243509187fa1132847c62b0e99423626e84e313cd3b9635b8ee4a117183c38e873ea1130e4c66a4ee59dca126a822d0450299421e091831702793d7e28c83931ebd421606b8c10a1071cac3b6508194421eca83fc1f31cf607f2074c0e9022541e62709078a0fb015c3fd507b821a264a83cc4dd140d41de28c849ea0eb16942d184d4a0e741c450584e109c627a2838c4d909b627a2826c583209941be236843ca0db0e4c24e506b8dfa0da42944fc18d6e3f02834c4770a79419e0f081c8a0cb02fc61e5063847207f2830c4dd0d6e146c7e0505f88fa14f25d9c4eb0a752d9e5d98b6701b2300a437c33b021a21bc1ae505d824640b282dc2af04d206c282cc3a702020892820d04107dd3c460868f10a0af03341a280bd188941562d38186a0a7208c3e65051812e00ba827c07f005d41362c08750a09716d4117866ea093183c211504788b61222786c24d0e5a40bc37882fd1e1a1db2756c5f71d5902de4cd814f016d41167ca844ea08702440e74f2f9e5e1d9250ecf2d1439410602687faa07f20d419487750e421d342c481230692391c1818ef30be2057c2658ee120730e3c28840b7933602dc81f834b0de2269c4bf877f01a21dac4cc86551342033405f83431889)) (q (ReplayFast.packedGroup 6 0x46fe1a48e46a36b190c32a898b1cbe42427f9cff303753fc63bf8ff0a33f1dfc06848b98e4222e225ac24f096a2604162832312fe44be11e8fb9869644ba25ac24f233e3ee425a91b3869608fc19182c5225d466e883816f1fe73f2404144b5a3660c8c208877f236e26b446d88dd1362265c11e91b5096a0b4479c44b58e3a138428a852910d220e443388230d621b2c39c891f0c0a1a5c2da8ff30df212d48cd51b58db6189c25585850c5f18bc34b51b3891e0c8c20881230efe0d243968e471e3214443278655081d3ee619191b31f7103c608f80f0a3670b141a591309f73467c3e086cb0db6139c893848f0a2a138429488691072219406786b1064646cc3bf91b505721bf436f84bd135a236c08d891f1f72051a8dad131066246344d651b38646048c1a4905d04c646ca17dc28105f607d28d9c77f06921cb48d88f191c8e0c0c11e8e8ca33f467c16283231def46cc1a58ef6a3670b14191834b0efe0dfc11e80b6a33f467c8d991b5136d46f6168837ca36b1dfc27085150a5221a441c8323236e1adc37e82b907020d248da51b3a366467e4db86df236e26048cf877f135a46ee1a48f9ca3731954798c7211e621d927b5c71b1ed546ce4db8323236646de3bf832311b623744df8a1d906a1c8479586c9143a1d328d9d1b3236b26b48cf8980a3671454270852910d220e435b86fd057202dc11e91b18efe0d241bf5189865a46228d7c4e1235b145446a8528a35702fc808424f849e27728d4c4c51f39469e2c5907c8827208c2e4851d09ba1adc24d8413079d39661c98e58849f26441278a0ea34b142c8d1c46708d60eec24551a18b12465676a90830c6d426624782fe9e331cb47428302849f465478c84e10a3a14a443385c9049e03cc0818ef11411093e20888fd11f61474270852910ce208c162832306961bc453289cd0e3a467c50491990d621ce430289a7058a0c8c11c816f0aea0a040fa9063049e024484c519f8a3a1384294848d1ec21adc8cd5199a33239c28cec23906f9466e433882310ca148c28e811b0e3a2034209c4130e7146568ca8f18a333139c79c5197a02a3fe28cac51d09c214a443280cf23273c444dd519180d6061a78ccf19142d463e0ad8280a31b046c8c54f1993223bd45078515141e13844dd8529207e219478c89cca31702f40a4518982061b6479c51878c0a1ac43a751859e0a20528c1c9ef13ca183c8c0c0c522f936a67f78da9075945fe08d830907391bfe26e90771e4a21342809002844f02f4119833d22d60d8425884bd021a042c4078813102a033c3f688390f76052437f8ec301b6037408c85b7014a01f43d687991d2643a411682270c8e07028bec64b22ea45ee3d5866aa2f31bc427584730a6e2e543ae87550aea30fc5a480c7024244aa5cac47309d639347fb8505081a2e5406351778c9645d43d58f58a2eb192c84851738a3a0c2471d91719dfa0d7a8b7c013002a031a8b6c4eb08e620a28b5c0bd067a45a6177814a9083046c19b88411fe9459e1fe80bf028a45967ca844aa2c703cc35882869c37386c6d14dbb9b7632aa7fac11b066e3baa70dcc9b0a6a3662632ce1b18ca12647034dc19b8232c26e1cdc3197513d627a8ff4a2c3183c39d515f9922362429a8d849b8737ac29a8dd89b83370c29a8dc0a24b1394892504b883636426ddcdbb0a6a36fa2ebc7731dad0ac615887388b9b17342eb88a096b306c482581b6966f2cdc5a9866316b136be056832b1b5303fc0a14d69824202a409f4d579aae35a46d782df1b91355e6d48d6105b6355a6d4c2e305ba36a28aec38d092213528adc16102ba0ad28acc3f707e2455e2c287fa9b6f35e46db82df1bbd1bee08f816104b6159472d43cf891a1464418410f89c614741c986b7021e0f3a257c6fb095e1c02804c11b20113c9626e8f24826304c4059816f22ab0a1c14086a904b51d0641188330d6e3d2c0798740a2a7048c18d8103027945463588ba2a29f0ff430785bf1075453653289bea29714741c98ee4a2931ac48a2483b89c6147435b83931fe620ec20e5147898614e28a2c4e52287040c73851418a3241b2845c51d21150e7619e839ca2230b5c888510785a2441a871c32121c544fe2b981669a730d3469c502fa0f2282a7b0c4d91ec1100e1a6902e87130e2420150fd8b1e43f2269c07509a544f603480e8a277025c0e54a65869a29927ffc4ed1ffd05a60a98168a2731aac2af85590cb61ab43b64f5b89b2144c7ad513789ca129a857c7d3029111a62348467078642ba89ac52710d644ce782866ea26308fc897c77f06fd1bae37786eb1142247c3b44eb5891e3ad2896c0cf0a461c74405811b096e2032532c31b14c944ae2888f7981323de2442c3fd110921e643c841ca2530a1c14086a90db9449e1c591258206129a891c3fd1ed9448637284d49c770c2484549279c760d4c1aa8c8e8e83147439c874109fa0c1c80384229247248c3078926a23f0c5c816c123069240b278dc38b071e3c6a88ec4e50949446e19083849e4b1adc7924ed982061b6476c51199c26365c3308e14a22f031c23551158a1e1d32889c9010b7e23b26f9cdf312e1444611f85e10371443e11f838485ef0bdc288510d925e07d2885c38f0922442609187270a213a861c7838d1d4140868108146a20f05bc11c81baa20b16c41a5825aa207) (q (ReplayFast.packedGroup 6 0xa8c0d881b30b0218dc2ab8561209e179a6abc4dd1de11e2625a865d0e66104437a87a91d2a1e24191826d04fe40b4168814f0c1e0d443c083851c1e37ac6dc8d31047201142bf8e2f039a1f746be83b305be0c2a45cc1311aae04d4099919d06a222e405b906382de418a45cc131096a46746ab91bf05a204a409a81330c1e197428e8733082218f411c88b906e2440c396905d0606058407581df0bee070c31b85530b0206cc0dd804921b9440e30780f3236d22e611c82d106fe22e40b7910305e207ca8dfc13502661974399835108221bd474a827f20c602da8dcc123221f1cb41814d57a33a04c425a860f0cba03cc39984111aae443c1688325047246e41be4d57a33a0b4409884b50c1e1974079873308221bd474a8789064609b46ab91b9869246da6abc37d20ba08e40e68d5714e546de4e5871d1e4a281a8dac0bd046a036a8d7c58b0bea18da8cec1030261443e31e8ceaa1871ca42884eb989c63ae284ec0450afe40641cd50998bee18da83bc5570c6d12d616884b4a0af17dc0e9460b96fe430c65044b586a212d40a7860b064a3f263c08ec184720e12305cfc9134d0d1e1a38ec1049a182a7e4d05706a212d40a7879320d214f419183850d1a1a4c7e490770dee3794843c7371c4541de06680bd18b5415e1a884b5029e0c8c13c8781070a415c11c89a6a0af053c3c0910ea01b131426382b29f93033405e8c369e6302fc2254d8d8f0233b2018c34b006104c616881308f13153c2af86dc8aa3137450441318f12053c0988323027a048408f8143210e154440d4bf58696053c1918bf48aa31ccc20886f5047202cc028804722523f5414081b70aa2096c1518bf58f020e0240dc14f06461e041c2478985a21e2440d813106460d44143816f016d1e2616886f502621ccc20887891d2a206c1a884510c1e2fd4798836d1b192fd637a81310e660c8c20887891d2a206c1a8837106f602dc5fa81230e5a4174181816104d63a0c12981c3225207f42a980ad005e3f248834bf586a21e24098881b0dea1ccc191837b016e104474a816f22522fd40fa4f39836646440dd4bf58a9e24ba40dc2d1210e104428e878902620d44228860f201a415c83c8a071396123435b871d0e2e1ce4463881b093610545fa90771e7226940f28286a0ef0c944d250578e6618f4192814303e20a1a806c35108a20c8c84386b11e72402611c89a49f5707645a54f398c1e147445c837c9e47163c02987fa9d2b27fc8da413182620ba60a78781219d0a9e15382a509a9072e791880882630b440e5832306a21144307848f0f1210448cc86b10db604c41748e9502463cc41b691bf0e5a41747ce85f90a2205841c78ee09e6308d46d14e958c1e147445c8d8da1c626926a9c6f10ed522e61a589cb0e3a1ce445e80cf1f9e26e238bc71d0e2e4032174c48f0e6618f476a86370bea17dc2f9851102563bdc1b68768848707b431e41cb85a21e24191835108a2123c208813106e20dec8cc86db0d963cc40e5900906a21144191878902620dc41bd8411091e466436d8f310396272c7d584112332123c35886db1e62072c45c81dd05d2090c14042e9837a183c28e811b0e3a1ce445e880306860ba245cc16f03e9072e24788b90c1e354c6c681410242072a6c6c48f02563a526a9c2351b1a361c79c8d529d2b3a5404885110e560742804c1230e5a417478c83030a2205840e2838f081e3b848cb4fab82de07f2798c7330c7a18dc39585f50bee14440958ef782de07ca566c5890b1612aa4ffc5510abe18da45cc1230e5a3c6484c830282630c8c1a884510c1e1e243998411210e04f445c813106964672098cdaf0242047c0988142917304f409081430c7a02cc82c848b19b11e261a8865d096a053c3c9853d0a761314191813d0a1e0b441c286810ec91c5e29190088c5713742718acc896b093c25a8451131e18ac4ca83290f12138428a852910ca3c24798462b81e63d2c081898c88a311448d78451096a093c38b8a130f120ca445c87270e9a18ac4d248b9821a03cc4e5834102360ca43c488f711f222e441a91b920f2281c35889ff20ee031442680cf02991c5e82b85231396046c38e8103140e104c84e4451896a093c2288717236e03cc7a58103136d1c5e127871709690ac615886fc969702440594717858a1c5a50ec1c306051c5e19181031ded1146291824f13721dfc8cf834b0de23bd44e5876b0ece284c08d86430caa1c5c28e834313fe2d2c1fe80c510621f34421814d0976114225ac4b5131e3eac25a824f143a415e3bf834920ae46fa8dac5890db9415e32a9056943b0c8c8da88f911ee284c3c48a1ca36b0c8c08685230dc2104428e88f911ee272c1a0811b0e3a1dfc4d2823d017a05343e687cf1046104c41c8a0705a2466435886db0d961ce448f86050d2e16d437c84e30bc627a27dcc3c308d522e63c488b910693eae25a89b9049e0b141918fb9047a269279cc2dd14e512d625a824f238246bc27085150a5221947848323236a1b84168832308223eac35886b71e7226328e1c833083d470625a824f235e0c8c27085150a52219478491c1236b26543c48f31919a233c8da8f30a3830c8c37091c11f5725fc11e886910721bf415c88651e121dfc8da91b11f561c744c151c18d621adc3e0898c9f5721a441c886710461be439c85b51f55) (ReplayFast.packedGroup 6 0x449c25f841313ca20bc259c0bf07fa1474291811b066e1c740a484b30f9a12dc41844138a3a22d420982370c1e1cec43c44138822104a45ad17f09ca10448a2810323a22bf436588e113320cac8fa850f23bd21e6208912515fa0e444e383fd10f22e0a25fc10f097e22d483489ea916b104411b873b105f2bf44e1473b866e45ca25fc10f097e4524380c2370c1e16fc3378897107222744178895104620cc44980cf09c6147439d87391d721c0428084f501a60d4c0a444bf882245fc83484be907708ec0fe47e7897a202a38bc6e105763b0a209ca01082612fe57e89cc8827452438e8309066e046c1db83fd0a3a148c53688bd10063c2445a82e7043a112a087c9e1097e27743078fcd13c212fc4ee810f107627644cd84eb0c1e147429183bb08e61c5c4e08123063a02f411a84130fce20cc2e48423204e355a3f3c7b9112a037445f866e882713fc27e87e70826190c44a8f588e2f1adc246860f0a3a206c38b88950fce190c7ab483b93c212fc4ee860f10763f368fb89d69077278425f89dd021e416424784eb0c1e147447388e923ba26bc41d89c102461cb428883fb017a08d478887cd0fa220cc3dd841d01ba0e4403d8ecc907747fc8298fce8fcf0fec1fe89d708e63fda087c9e1097e2774307851d13a6138c2df8fcd13b2453c1c986b7021e20ec4eb8ce30fce0ed425d84ff07f61f3c44b8fda9f9b10447e68afd13813f364f084bf13ba274c2df860f0a3a47fc4628f051f9912fe76f84bf13c12e0e1fe900a95fb048c18d91f4897f274c2718b831382148c05e877d20d203444eb80cd135e0ff41db8afd0dc2043425f4b839dbe274c38e811b0a3a148c05e877d20d2275c06683fd076e2bf45c151ff8e3a452439c51fd8ee63aa4396831f0e9a162431d8f930be247ee265876485370a6c26a51f989ca39c2766c4eb077611cc1f84e8384a63a0c1f7838d1d9947de05e8fc09f6720cc4118fb2a04f03cc8134fc1846a45f245fc5b5117d0ac628c860f0d6e3f0437e82b101e622c40a08833014213d28fac103028244ce27290ab226547ce3be80d08d8f3c84363516d8ee614da820c473077613ac820916ca3e318143a6832f133547be2df866ea3db02a444351eb858e0d3a8f4c501028945668ac83f701fe3f528f3ce8b01b547963e88847239941a63be865508ee41a42508536a3c740543b244b38a4612ca8b3c6f10ec912ce1fe80bf22ce051425991e190621f328efc91f0efa1d947838768a3bb1bc479483bb08e6044444385371cb61034288875508c5476e05a8e48a3af0e44358911ca38b03cc792449d893a04c44ed8a6513723bae15d8e85821a45aa032ce8505fd00460328117023200443e280f49c7f1b8415d86fc893b269419591d71426423c507849d1372043409889db0576272c08d91c504663baa47bc5810bcd12764d2832b1396046c09891c513b623dc47c91d71426423c507823323b60ae40b781511b5e02f40a487cd0fa217243dd8f0501b60374050807b1c7e04fc07981031cb641e424e8a06a3b726948eb8a130656423c507813113b608cc4e5811b238a0d8440791d9819e462a8ebc9cb026245fc4ed4fbf8b763efa795c32d0ee21d347968f2aa3ab0a1c2c49128893b05fc28c849d08362d628e9c16f13353cbe28681409e571c8419687711e563cbc5d151d18db639c214ac14b052a08241b0516b846245aa647c231191d1b5636a86310e9d473e2df866ca11f1c843b8908ea39b03148ba51cb818a05347ca91748d8f1d343a586c71c6d4726720904f238f04842884f13908e214a257c4af1e26199a45ac3fd1e12203425988b4a38b276c19b89caa37f143c0a05089830e0f042d6846aa0ef153483b4f178aa6156c2f34165836205940dd4da988d619f42324adf811a0f3a40dc52302361c74209478983b618f21e7c067018d04c620881310f120f3c0a7881b0cba2b7c1948ed10f16131441a87210e9a1d942c485f115a218ea56fc131079e053c3c089ab064a2b461688ec094ff16fc78b481b9036053c5688ed10f1613ac20883291aaa08fc11c8a7f19aa0e4c5454ad19036053c208823f15be0c8c3c08bb315a236a484451518cea1d92804c39313913a063c98e8090370b4440d4503904e140a6aac69d07550e160a783290f160e121e7d00906a211443c48a070a3246fc19190790a4640fc3ba8ef50e42272c3a69151137208d408d8fcf017a36243e687d1185e17243dd8e7b0936036c6aa841505c20f3a8e0c11f04b546fe0988a12a36f02340634acd89561f040a18acd1f7546a67f9807f03754676191810323311e261748788a26713947388f53226d440e0818142a1bb04bc288478982061e22827c09d03a540b60ad815f03e5095e0b0825703091e261688788884b1dd43a64421884213cc2124789826210441918789142536363ba8d448f131b648cc44b5898a131c15a413182621e24816814f096a27fe3c08349235214ea25ac4b513fe183c6c64db9a26623126c6c14f1b1927fe168814f0d6212d432e873308221bd431e89ff064a08e46b48db906f940b63c4919d0d6e281a7e4c34906f938c673d8343017a08d46154731a35e162c28887310c6d22e61f18e308f1304c48ce88b9029e12d4307878919d6104425a865d05a20c8c0a787331f9218f26dcc0fb01fe05bc1418161000a))))) (q (q (q (ReplayFast.packedGroup 6 0x39de119835e9ceb08dc05f90ae817708c405d4e4d82461442704c33b1c7e39dc1ae4dd389ee14a26aac0b1027d1cee068873b0f291eae801880e889f19b43d5844e9a7302fc27186e10676043427c814a972b1df482f4b8389623e325a8c45709a929fe292813091db147439f84fd083923ae15d89be917f0cdc77648b582360cdc465486f89c20aec43748b18caa1c5a456c39310f1104e28c83930b7e104a44cc307073921e626e8519093521163908f2a9083206c288483b97b22e3c0698c2e896f02fc1fe84b6906f07745a547e78656266a3c3c31d02811cee33e87178de20d347fc45518b160eaa209c4e308251276197908e883f0cb40a142ef869e1d9a176c3931ba50ac6091831f0281089e0918e74826304c424e810f0fce0ac4390877305da107c17782310e2e089c15d89ad136226ec18f84eb0f0d089e1188773044e154441b47178822107c11887730e423a3c39d89c3139a0ae4196833d017a1d348bc860522fa271a177c41f0ee61c8417782bb04621c5c4d889bb09d60cb43c3c5370e9a11cc302918113691c5e19b811b083e1dcc39086f10eca190c38b832d0e9a1814422866a8e2f27ac27580bd0a6e052423987d11402211c848441f8e421e1c47688eb1e550bb608787730e420ac43f38411078e107c176884105761c5c4d688db11ba26ec4db831f23fa3aa46aa874d0c6218843648a7f0b2a15a238bc3c70ee61c842088e8f0de2272441d89cd0eca0e4c38b832d08b602f46aa8c48908308c427187730e421cec41b85bf11320d8419d8878906f27344dd8ea90dc20cec3588d388e773a3c41b42ed821e1f9c3b9872120d2210437082bb065a2e8c84786b105da268220fc3c70ee61c8420886f505de0aec420841f137626dc196873a883f0bbc15d884104620cdc08d84e30ee61c8437887650c86107c8e78845a3b2224a20fc6430e4223f447d841f1746196432b88438dae1b242b448418ee61c8483488410de203343b28231017a31443408c2e85df08c417748418e42236c46e8f2a90770f1c20889c907260cb46aa8e08905f0ff479847e7821e1c843b9882f13a613ac76f87e70a6d20be158810f0ee61c8447388e91e5627641e3872108221bd44ee899b065e1cee3a5874d1aaa162439d8a7e8fcf11cc4ee89d723e247da39dc5950bcd1c5e20883c70b7e0e4c2428e17115a382225fc32d0e99107e5008a0907fa0edc28c83930892221442186050b923ec43a442b19f12043e08782b1083e285c25f8a0d0e76281405f87e70e2d1cee208873b05720aec4df914d13a2046c19b882f13de02f48bc482f93560cac0b7918b0726146426e87cd0f9e1724671916320d91cee113823705df02f417744bf821e0ac420f8a17097e281405f873b0fcf0aec8a689d102360cdc8f281488e77281405f8a170e2f08dc11382ef82360cdc1778148897f139424782b1083e043c4818905097e0aec4df914d228a44944e8871720b2477238bc33702360e443588a1713de338c3e7918a897f1394247810f0562240c48284bf20b2477437fce85137d12fe08782b1083e285c11b89ef0b7e210411344b989d611cc29b441f821e0ac420f82bb229a41a476f89d1140a27bc08d8337017e40145c1441f821e0ac420890691dbe28144f783fd1706210c422884b106620e43ea84b9141a14641c9841d083e181405089ab065605bc41d44b993de138c8a28afd0d6227443f386fc896f45940a542ed89c62e0c17686fc8827126c42985c9105a22c425c42b1821e0ac425b84130d6e3b7c50482370e7620ba209c4b7021e12fc209871705762e5437f4717916a1c5c37fc8b5138e22fc4e64413897e12dc08782b109d6147420886f5077611cc2098e4d05720aec5a8812314ca0c6c4dd88db136e183c4cb816f22b20cf405e80810dfe03cc0a0828705023c8c0548e8296a311cc1dd84eb08221bd447288e1139a26b43078999065605bc8ac808123ba2d4474a8b4e9c9b12fc158810f0a3a104c25b88370e2f2994118871709ba21e4370833b1a7339e437e4879844e26ea41bc227139912de8a484b7091e043c25f912502060e4443c82bb116a20dc5caca65136a26ec45fc0bf046e45da45ac3370966280411b917290f314742088879106e048c396831b0282144405083fb10360cc411883612386204241bc51d138e27341fe80bf0c1e107441b883d019e3c24462844b0e7212ec8f4487986120cdc5368efd06b9206e3968f1906061c06300840e897f3b7c15844b7a2920ac4275912720b2123c087851d20d2104c8a2810323a21b2c25b81230e5a0c6c28890f7081640547708b94896f13ac47089cd23ba405411b89ad1c9a0aec19d810d016a45a2209c11b066e29b445e80cf225a0fec8ed81488563043c209908d096e279c15889e50966270c25f89eb046e460a25fc77d01a23bac4d842b1897e270c091906913d60c6c53289b10dc20aec15844bf866e0c2440d881106be41a411b89ea896f423425f887922fe1c0425b48798d6e27f4259882f9392048c4d18d390e2d1c06846851d22fe1df438080d10e2e0e4c24d884d019e3c245c18f1113691c5e77589b68e0327244e3839317063c4c24d44bfa11a45fc83484b70d6e272450482370c1e16fc337889714ca20e438b89b6896f1c0450489cd14ca26ec37082bb2295104e087841109ca) (ReplayFast.packedGroup 6 0x1c6c38c87a7012626da3d3c51709c23bc47b0838700862564084810d01ea23643d3885892b3033c7d248c189c242cc4358f0510ca033c7ab86fd9e2226ca114c31706922994091872d060608a4247908d01620192114c4e1216621940678123062e1bf427090b310ce172428b835104511ff63128a6509c206e48598865019e1ac435b87fd12b21bf23fec6b70d62299439682970dfb3c444db437985720de437e86df0ecd1fb61bd87690ece132c3778efb1cd508a64608ef08373189481f84e1142e14b4432887110d6033c3f687bf1e0a3efc09183170e5a0d2418181bd01a21ff41bc837b0c8608d405e866d045203742da817b00f606e27dfcf11137d2ac605f8fca918303cc68c80b6852f048c247908d02060a5c255462589c24024312462986a211444fb40f181f603c2312c62909c21494558852d10ca033c46089d11dea1892460c4e10a5a21a441c88671046219406789c50a2a238c46f83510a4a183c4608e350e72028c05285010e361c647d284bd021604247df86f89183138435886b71392040c8ce87c1057223044e14ab186a22ac288bc2c523392ac62288ab092b30b448ce462989c218a488b852d10ca033c49084e10a5a21ac78288710f7e219478480cf13a2145c11a80bd01b602848a489c712b2270c83086051332418e192906292b310142368959087e190c7bd5149817a192c7e54593816218cc0fe85930881355e6ab8140a28f040c2554ee79dce1be288bc9cd211f1384804c52d1e5b2194541c0cf12412566202846d1fed24861a1918c8c53138477a8003066214b443280cf231a189678889ac8c37142c21f847b0a1e142c8048140884b000c19884e1231a033c43290c50006423c3908629084a186c7f88a828c37186c312908f099e1d8c40289211e5a00a41c7911712b143263b287670c860cc4864814909ee13fc2948fd308993afe2b48e631d7d43f6378834b0ed543de05f8fd08b9b3a8c26785cd1fe143263e880cf108e219486445cd88e2142c32a84671d463a843b5807306da031c34d80270b9940864e8834113a2283408d9020a11b040c113506d8936127c1c880f31e5f3cbc21e50618b7e44d282cc7210ee218a2375c6eb0ecd414e2c587faa04f048c87b500b806e38e62bc8e2e91ef15e40b347498b2a23dc71c87488ffb1bc43fe50098882401602b90fca00705fc03c4ffb8466269a7f7c86d06bd3f9e2538f531ce1205e7fd88169fb740244e24fcd821a0cec0a54fb1923a19b24f1c13113c5175e76384c50bad3e061a9835719213cfe66f875d19853b964938cb49db705840af82fc9cf30cbc6b44acd82061b641968acd1db10f461db83d09c7f162c2c484a4828b212c3ea814495530d0c5544e358a2e1384228860f0a523ecc4334d578a1a3cfc72d4d398a1a04fa30bc0730c2d323e348879494db019c01746ff8d6e104a1cec10d137d043e7f3843c80230e7400883510462043c50b80110dfe0cdc08d839d0a4a04c44fd8f2713de16fc05e81490fa23c1433686430c9639e450249fd898639b2087c77d20be043c4fd48eba27e3a9c7a246ff8dfe0aec008914d13a11fe621a8fee8dff1fe400886fe8ff329943fc439d8022284c1ce801111d60cf44fe80cf101e3b6a4fec4e1002227f400888eb10e2206476d49fd8a5213dc71a89be873b29941ce801113a2283408d83371c66476443247f9802227421cec10300220e7418387f906a60d644e881430236028405e91e702911fe600883510dea0b1c6598795135608ec647439d8022274417ac11b07390a5628d86b714d904ee11880dc802334e409d82f5052a26e40089153140d0a5627090b310ce172428b82f51a72454c14a89b713fa355a14ac4e1216621c440c88650ff2033c00882949a73299417ac13b1a72138428b90b310ce172417a8ee51aae03cc71f42f589c242cc438881910ca200c06782f49dcb27240818e3f90e2206443280cf067a08c41af8307027a04548c54d39a2fe272a17ac11b066e0c2417a4b9581620cac0a148af8656269a14ac9b70dc20aec19d810d05290bd638e82e70292080c1af415990320d7a008c6b70a36137424685230dc20aec19d810d1c7e3b9483088af070e010c06787f910ae38d40a58159002104ee17a8b9502760bd244cc0bf0fa70334609413b8fa604ec69c86b71b763c9c7c0917f0dea22644e14f819b763c9c237917f1386271c2df82371c1302fc1db844f8c96113a6ddd17f139934e68bf89c88fa704ec3e949fd81e6204a3e9c72d0fa6299469c8539098227f42028e4c93fb3c9c84689fc9a733c9c846846f13fb27f40918d39063604fc15d80b1132d34e679381230d6e34e4183813d027e03cc05890610dc2265a69cce0913620c6c2df82371972457c0d58dba93fb26dc4f38d3913f91f4e504831b14ca048c4dd813d0dc20aec3e948998b7e33747c08cd6827719048928103086a04ec0a1811511312e0e11b80bf066e42ba409c31b024604f217aca7f10260bd245fc08f081d204e532917f13890bd617a82bb13650bd64d982f50dc20c6c8a9812313e604f43e9c0f320c10bd64e2811b066e0c2445f82f5102620e45c186b10d6e45144f941478fa6051a7c6c33d1ce93cae118835e9dfb146c6ab4eed863a3552761c4c90a213ae628d8a6c9d070c2438e91710e7939e623791471da5)) (q (ReplayFast.packedGroup 6 0x48a639b8420a40311bc21e51e382121ec28c5c33106bd3a2e3a88e8b0ff93dd60b792008ea30cf48c5470f8d9e0cb43a88ba319563dd4386440f8bf6103a169c2d309de1b9438787130da21b142e791e28707053c3c083230705489e2c2870a9e5313bc7944fe38c6a3f8a8a5cd3908810abe0b0815d055d09262b8914a801b0034003828d049215162a2817ca44b489469381e517dd48960f681e71791488e6258b69079a311a910cd6d079a2e2290fc093026148762c08636a43737b46b182171a95486618491f68c3702c430d52178d9e485616a9016a4271d5c288521186560902227c0c1089d3bb60918eec959304c4564520f8462266a0b8c02902e222825ddcbbb01a62dc2516c33d06720cd4516520b8eaa023c90585109d373a6c053520d812a0322905c5f908a6103a904c6950481481e2df8d9680cb048c17c8064a40b1b3c7e2c32d1f89421e8438e26a40740641cc52018472441c0d9806b052528760178125143941161db80bf208947fe33c91fc8f630b043d891ce8b6f00d42b783cd09320e6c2db85c49d4f00dc8748ea71c5d2ea62bc903a918f2ea4463505f8f26417a40bc81706bd47f61fc8729220147de119833506bd47d67e780cf1c7947c604980109dcb1c9c0918ee51de53e062768ba78f0a2e9a772c61922b12cc6598875d167532ae36885810e19249e77289271f0232aa8f4c6e50ed5479e2c283b0990b479465a82db05c632128f2c2db05be321a8efc5ed038131fe74c8e2e97ff2ffc64e8c7f181d2ffe5ff8211044631e25ffcc0304162ffa8eec46b0909476e6508c1301aa2f128e8c66121d9473e3518248a38715f40208e2ea3070a348c14dfb9bf6332429a8e02a37703fc0568140a1a733348698ca8a367039407a51af97360f346ea519f804e0064059519d89de13b4245518f881611aa8c6c6630cca38a28c3c41b20d5436643990d901b5460e3cc87f121d21514124436989c216fc29383690df146066ce86631c2d45f608d810d068205328bcc7d91c5d45ce04b81d290831cb4420516989c214b28b2c6550e4244028b1c4ed0a6d457e23184670786031a7e2c7211f894566393831f0e9943de78480cf21ed454619c8a789f971bc43b64ab181a21bc40e985ff0ec911365588865089a3f2a8a7c14f0a7545363968764806700cc2b6841b22970f341cc514185e2390287dc11b066e0522864c635065e1d3a830c635065e1d322ecc33709ed173e2ec85cf1141374e0a581490962374a558cf09019e2ac281cc5171e5a14aa7e5c52b0a5a13cc81c4e35817e033c7848e3506623f2c3b544f79c6a219427b46fb82461bea7bcc50d1ef10e7626c839c8c571384315504f885a46ba765c4db22811806300904e9d930a8c1788ec91d96074a82dc2c720b538ee28e8e3aa06f0b4c81b4fc7819a3142798c2b906c113de05f8fc70a5a13dc27984ad02923e547985059812e3a5a81cc4b10289113627b852a828b02fc0a2844c845b0cf411880bd0459408628b88b69f97190c7e550098ece0cc405f90c9096212b47cb84ff208911c632a847082b305644384ff38c5a11027e3cfc70a553f4e091831d1a313f467198fc79c6a21927dfc0c521913ee62f087129f4b0b3c3884f658dce1c4a45bcf11116e14aa12cc38f0716110212bc25904ad3d865da80d918593d5e39687ed087e10f42c58ebe9e9b1ddc0684ba9975242ca225cfd3089530ae2028fb891ab14940a885b1207e024c53289bd11aa30aa778c5170a262b82761c02300520e3406384649c6b3c2406780bf0296052425d8f4c985714ac28b8a1888e310142388ec31da521e643c918708392e7e0298f6492b3034c5cf48d986862a4a460c33d046202f461544038636100a42cc409013d207e31a81fa8ffb08c405e80da8fdb124481c47a7846e41823c3c0a121f51bf607984508dbf16fc33346298d124542312c0af028117360b0918e8b7710142334521888610fc2518fc688a3048c3c343a982de0a021cec51309350c5e24a849304b5024e292809302a108062f183ee81270804194852506a2024c32e8451207e416418b89c4840314941a880930cba1144270820113f642cc43280cf0dfa467c49089c486f302fc14bcf09019e140427e8fd084530ea4253420181261dfc191820102461cb41a48296840308a4049877f0b9a13841bc810304020e748598865019e3c2449089c7135a270c0868520873b13844df89d1140a0e744f786e1084b13e47e743798452024c29283510cba1144270852306f242cc432886710d2033c2e48839084a1adc31289ad021a1b842dd86f88c4b138479690b2884b26dc7e789c886f326fc1ce9020862f000c198877f09c2046c4658424852f46ec82e830309960194316823d0162346413481fc845346cc04941b99bbe1cdc70e40af8a1a04ac22040938c4a048c3968349062e0c0c29280930c521fb41a8845109c206e485988691072219c2e4886520ba148c53289bb021a1b8411483790df216d42dd8a09052e4234081826b015e08047f945bb8a2e13842468ef11ec2215c02185710b360f242e183990b6f207c43e42298d621adc14b8a08812713840dc90b310ca033c31283510a4a29943fe8229012642340508e350df9024e27090b310d220e443388230b92219428b83491182190c7fc86df0df23b9c2db85bb0a02) (ReplayFast.packedGroup 6 0x333a125c24b0f2619843318ce08f27326c32f8c988f170f1c1e241d183a225da315ce171c3a197c70f45d9989a14d462b44df898a22ea25ece2b1c1e126463443838bb2253a165c6e50eee4532100c4ef07e9052677288e50292137a0e8c6b712d10526100814903a21e4c0a7853b098a14f482f801b00520b2c740823d0d020d9405987650a1e04fa165c793029e14ec262853d0ed61a041c141d183a2233c0a4813112490746467809309c2052416582d9005a159412d82010ac200a43bf8ca9097a0cc416d90d3197e0c940e844bd8236232c47942cb919e0524100877f01260b642b080290696074c6668c8d05ba0c8c65f414991fa23cc31588cf012613841658149023608041c68029004645a4432886710d2033c411883901921e2c05f844d06f2407c87b87750de2302408384bd09e624142448eb51dce1adc47a478b9f9e2372315c14911f10b2e0a488f9119e45a443280cf1f9e2374467916910ca23cc3788e34829308040a482cb0f0218aa3b8c8f50d6e241239ec96b0d6e25ea315c2cd0aca154c36e814f17663c5c1688cb28bb31adc4ab42cb8402053c2b0855b0f163b44262862a8403176410084df059623a447988cf11f223f408d83371cea04c418489051f0e23ba315c65b11750d8615d83608bb323a42ec88f2840323cc47482010bb3176446742018596080447c44df82922402165c77108760b2a240c9110262257221dc10307161b6425542cb859623f439e82cb087623a448388f30c9605242408f1709be16fc85d8e1489bf25444a7894d1c66219478488f3239a242a21dc8f311d21cf4483862b087625a445a890e887723a439e890711e6137c486851311d20b2c39e890711e62434315838b071e122421d8605116a1e9c489490d8ee21cf40a482cb1e2e37cc39089110fda23cc011920d091202fc6254907829223cc4ba896d1c6621940678915018a43ea3b8c14905961cf43ca88fd02923c5c88984891c2d1cf61658023029223cc01480c90e7a0b342b285530dba3c5c4828901119e23f447a80bf22261adc629473d9e2e1dcc46788fd017e444c62a42cb829223cc01480230596032439e8733093a0dd239ec77d0aca154c16686dd120a240447a88cf0d6e02fc62d42cb91d2052447982cb12aa137e4a8890b09c222d2165cdb7059623cc26f90c510ca3c240609122859723cc6db88e9029200a401182cb0906357c43388230e7a258c3b8890d019202fc628473d8e3a0c2428b895b0e790b2e6db82cb11e6137c85a890692b71ac41c589610d6e451c4ad4db79b6e24964ae82cb124936de0a4897502622442416c6b712850b36272912685970e2c1c780b11fe508061c5838d09d611fc1004149829223a416c882d1cb20b34372801b0046020c3bd85610aca00b4014855b03a60b2c12d81872222122432d876b1b6e0d9c66f42cb85ae1dec372834b21fa0acc85d82cb04ce405a166c6e50ef63e0416684c70e2615842ad85e10cb50b36011802d059a044a72cc77b0dca13bc8ae8e591f0300b401190fd02253966372903721752e9e27790249707136472c4b6d996a4794652482d82921e444744149829213b44168b6d120a2e9c46e4b6d82920a2427686e5248520b60a488cf11e60c2408d8337096623bc3c68e7511f91b3608d8b82829323e447988cf0d9a145c295811b066e219406780c502911b3646788f30716241436688f509b21b943b787211f7d0f4641683d08f1b13b43c68b6c9ef721c440c8f2b866a0c247954f0d8236426a12cc0b104b13b9639681230fd93a6628384d49d0b17ac2bc86131d3241ca5b0c56f079a39ca540c4ed0ef21c2a511c0d518791e1606a8b608e93056c0b08d0b02b6345416f90d48e1f06c482a81ba897f0aec4d44425a30a19aa1bac375029e25fc25f89ab133610944cb8eeb133510962128f3514d5109646b88d313521e1474282b90e1d0dd64d584bf12fe265c91e87730a4a0dd44d48131133e1b8427d84e30a7a2c342378ee5134210944cc44bf93561dcc39091671dea266c540874920d2288c33b84be944703344ce8a2304623e6a4cec0bd046230ba3a4c99b0482269c3b982330e92267427585371dd211cc8148c2e8e931c8437a83c70b7e1d246cf4a819f0226a253ec2331ef51c8e364872291331ba4167889894f7143421d4a1f86260d24786489989da1e347dc44fb933a13ec275899b17663b1c3bc89a9002225fa27dc4fb09d61e048a74347858a0c4c1a344fb943e1e042928791150204c453d853d08de226453e44f989f2209c27d901ea3c3046c8f0917ca00f0fb4245449f8a36127a124c0f3200d00e601c8248a487008c016811322b949061a582b6a47f1b9427785cf0e25127e26d849ea05302f4814523d932e04344bf47ab8f560d6a338c5810ce218e291dc5f10cee18ea04ac09522be033245cc43511713eee2c28fbaa47300d403e4fe7875a3d4c8fc8fe70916120c261868108d548de16c825aa46b1a543ca523390b61932739c0431ce5460e0729182a46301847a2522f87ca020a3e0c053075e1f043fd400f8d0e003a809c04d202542562e2909500f932ce6798ce70dee32ca392c3c70105023e31e863b0e4a023a454c4990086039445451f18e6647c2916c0710195105e20b80da80ab016402a4b558cc219945aa47238e461bb2915c6e51f39))) (q (q (ReplayFast.packedGroup 6 0x36a424540018002123c0bd857f0af215cc58f8b2516463a7c759854515dd05ee00081e902f6091604c8b0282f7091c0bd828d162e00042498289092a096c1758b1b05b21f741d9879f162907a657a8223164e20a4000417b85562bbc12387d70f32000415c8163057e2c6c0bd830b15d243a42cf8b2706ce2bd41048b1506ca07a412243679dd22c82185c1ad162a082456f8af482f705ec2848507164616747a290e900ba018c5748af5011a29b406581b306ca07a48cf847104810afe58182470fba1ffc15e8f4300010aae1238373163e01143ee87ff0f8a1f5c3f8800102c602843f282ab1f022ca4185828916063d0c183848f057e1bdc59180b7035a07ca185cb030fca000412387d70f321fc43ee87c506e62c7c02282ab02c612542498367162e096c16c83b31e860c2a7c0c1630002091c3eb87990fe20dcc58f80450fca1f743e282ab06ce2c5c18380a10a1209b40a04f4386b22c54596809915ea088c78d4367851a02841838509091e04fc1b381f3162a0d6405b436781322bd403181ad1e8a2c8a155cb1b16060d9c09a8b010556099c594849901f10aae0bd82b90996133415a8b17051a0aac0bb47e58a8a00023ecc74f0e6e26aa1b9c37315de1f643f0885d0002123c59087e515d23acc1f28f6916463fac219859d16522c9437b85c1165a197c78dc75d164d1f9629f80008fb30004026854595d214fe06980d915ea2c0c04c8b1486e71f8442e8b2100a6123c45c843516463c8c1d6859d16520f1c37b85c4848f091c247853e8003123c00087e50fb20dcc29fc57f0af22c7c5928e9f1d622bba1b9c0010fca1f64123ce2f008200f45808aef001304cc5814001963a0a3c24780090fe21f5c0008f4502fa2c8c29f8e2f008a00dc58f8eb315d10006247800100c238bc43f8ae90afe2c8c7598b1e80132c741038b1500122c0a122c67b048100260048b1b06e62c741108b270996141c3b3867f2421002658e828f09960ae4266817b056e14242838493092a0c1c181825b162e0b6c122824700121512771c37b165929b60238491092a02345364e51963a20a63ae8b2c88a313042884171a3061eb204cc0cd013205c4228836d02a211cc299875d1051117634a848a812b118c04a845c81330db404c834f0246054406681710eae11743ae853508c61414728409986da05440b8836d0eae1d74228916f019a1df429a824101323e7c163816f036d02660388e971e86026422e84629c9b023474b475f891e144222fc15108e6020a0b8c0cd08be1164774845122de0db43af8765229a141c287834f02a211dc23985311f823efc1208e7d055a031c04186f3036e009c0b8475f819a117c22a836d09963c1c3af8e4c9d6b136c7714e7d853e0a8474c445f86da117c0a848299fee20a420683ce88bf1144066836d20d2090429b816f0982128422f87611cfa14441e78e97024647ac0db445d899211742884451819a11448348eb49d53459c1a74e519f7e1034063445186da0904195836d034209040668451026604a47288ea9069e3c6c0fd85811f021414285840522ce3f843cb4f818b020d3c094815109423e0426485071f0d3e062888f810eae435a78dc0970c022ac47d4915e9d533944228812902660db40d08241019a1cb478d81fb060a09b47cd8405081648747548fe18ee605427cdc72d0252144426584c9229a3ea42314f1b8e5a3944228812902660db4120916f019a076c04b80c700e63e6c2e985951fc2123c28291e71e36118a7f0c0cd06da3f827cdc097018e01cc1b68241038a076c3969027019a11440948e5102663e6c2828fe182a23efe037807309423f027cdc72d0fda118c2888ebf099616142ee914d1e37110429a848a9ca31144094836d019a117c3b08511098239440a8445186da033422884c10992141428381511e363e6c1a74f1b86da114426081510a0a132426580cd1ca2118c29a914c9d6b0db40a8445186da05441b681ab048206548b780cd1f7e031c0378fe1098a14c427684eb08a20d3c15a84a12282117c2d08f1b1d1111467f084e509da14cc298916f1f7e0db40d081ab0482033409184511d6a07b4285874d1fa93f868b78fbf018e01bc039836d019a135478381231f8313543ad884908aa14da7dfc01d004e00a404681e29f7300dc73090f100f93e6e7288f8788c614d48b34f818a221c843cb4f798b3e3a9a158cea90f520ac2728cee91ca13c6e0958eb49e3300dc7304ed18bd641aa761c41b0f4d3ad68af82f98ec2144217bc2f905ed3ab61d59001244d3a8680a8fe09d0300a401180c70caa11aa456c6b7115939d623788f29c930e2c1c780291c920f3c7664e73879a2e9272cc0290046031a70ec231046a251a6dbc2bf061a0a2491b4861811a116c916485f8ada165c430885f0b8532ce3409092921b08d448647a7808a1e9a454c097079d15ee2bd88a899533ddc8c44b838a2a2e0a47ac02911e9314e0ef8eac95031b9454046718be219c25d9c57b1ce523ce1c788f280231ccc00847018a0a3de204ec09d0e01256e7508148929f3c6c0a448798a3221e2492c239233506161578184922b17f48e442fb86320bea487c013235124360609176921703047e04907824e3c6247ac027205523ce761814891971edc3dd80cf10d6374a45ac11b0a2e0c247f747a78afe480a3c9ccd90836) (ReplayFast.packedGroup 6 0x1840008b0f04fe2c0401a848f11020f1c135807d02e22c5a072c09500022c3c283848f0992130459480e5031206740d08b1316322c8c2b786f7030e05cc44083f704f610cc58d87d91649061e591859d15d201840008b0f163e0f342e2887b0f3205f41468269162d03960008b0f01ca067458c40e5812a2ba4580803500022c3c247818903422c4c59180610b3a15bc37b85b7163e22041e39094812b00040cf8b0e8003000458c8187035203945808001163209c404a8163001207ca072c18700022c640d480011632061c0728af5162a082415540e581ca2ca40208247164615cc0c3809500022c640b184c9098207dc58182b3162a39843f0885d0522011c5368f9f02ba0f1c8668b1321ce0bac07b8b270cba0b0484942b380022c640d4818683ef000458c81f7030d0aae0cb8b12852309cc0f9425d809a414a072c18700022c640728b1f03ef097458981a9030e013404a8163091e2c541048af503ee07a41d841f78aaa162c53681f684bb061c0008197163103de2b9859d0b85039604a8041048e2c8c2b98e2f0fbe201c3ee87c5030e000458c816309322ecc1e381a9032e2c54589820915ea3e7c02380f701ca2c5c12e81f2848f061c00081af1631061e0c382b3162a00040d58b18830f0acc58a82ab15d22c8c0c383c7048e2c8457780d30a7e2bd428384cb165a1a547c88488830f2c8c57480371cc21f8442e857305662c5404a850709962c840c38b270b2e170c32f8b2503da2bbc29f876c830f2ba41598b15055602540008b190922123c24a84c9099a1304340818715ea034c57782eb091602b405483f50ff606442aa90f2830f0acc58a868116462ba401b8e610fae1e64155809500022c640b184c90982116c849848905d60fd457784330a7e07ec58e8191162601847a28291030d0ace5908ae90566035c57a42b395d208bc18682b316460af433c83c70556411a15ecae9045e0c3415982bc861b2ba418680d915dd0c3657480d715ea0aac1868b2305d60af41b2c67921250af6591800116322c9c10582bc861b00dc73080d715ea1f8442e857321ce2c9c4308b130b3a08d42e142b3812a058c12382b303ed0bae20884350f4e2c7a160c53516590af60cc8b1285572c841558b2c8567123c1e383cd163e10cc2a842678b42099a155c5351605091e24782aa812b2c84596824724120252123c09500022c641bb8b0282f714240a0409580022c6458a809502f609cc594417b82f62c52122c32d135505ee04a857d00022c640b387dd0f8a09c4580804102f6061e12e8b1682f72c6413891b31601025658d800116320b444cd8355163a2cb478d8095164615cc0008b1902ce1f8442e87dd0f8a198c2cb85c102f609e41318b01162e01048d9417b965a2c6c2478b29030e26ac39b86b7164a05ec5454187965a141c3a789a702f71a24590409596362cb40008b19012a2c4c168899b06aa2c743ae820b164d02560008199163100060008b13012a09140bd82470fba1ffc0c34267892612442c087c2841f0dc45964187962a083c0c38af4841f035c0cd8ae8830f2c6c58a835900e2169c0c38289057905ee1228b15012a2c6c1ac816302f607d44cd8b2d04ce2bd45818b2106e22c74774820f164d099e1068b0306e22c720bdcb0304ce2ba41228b15164615cc0b387e110ba1e6c175826715d2091458a809516362c8c1ac8163091e2c7c0bd81f3016d05ee0008b1302ba29b40998b0105660f1c590843702f62cb2159c245162a15cc0b387df100e0004589815d092612448508bb3164e2ca42d687c884cf091415c816300f606ea122c2b3048a2c9c04a8b1b04ce0d4c728426780022c4c1228b2703262ba42d6815d0572124c24884c90996130413385f10ad216042c4858b16462ca43888b1f07ea1bdc1e68abc84cf00045898245164e064c5748037012a2c6c0b18b251cc2266c3ee87df03f61ffc1d987af165a0654591836505822c844308af500be099c2df807c84cf0c3416c8493092a36dc3ae826685830004589819315d200dc73087e10f3615e416085430c250d962648163012a2c6c4cd81fb00022c4c1228b2703262ba4596867f032a2c8c01b8e610fc21e6c3ef8807164a123c260873716520d941608f5f08223c8c58f83f5079a2aea1b2c48f0c1e2c8401c8b1f086a3c8a185c677058717c432d4245965a190c0008b130a0a13240c981951646165c160865d0cbe2c84592824508d60b0a122c507099609143b642c3960613242608535090e122421983f485832ba401b887f0fc221742b9809502c6123c2e085c30dee0f1c1e68b2916422c7c34a8feb2002014c21981fb134d0ace7718b0284cf2c741a982b90996133458b82b305b60a2c5494095960604dc04a800116262bbc01e830b15d20d94591887f0fba1ffc0698af51606026458e836704ce2ca437b82c306720b021b3c2b90a0e132c26682b31a750d9604a8001032a2c4a185c0950002064c5894095960604dc04a42ab878e0f3458f87f91641025658a800116262bbc04a819b05550bae0f4804d091e3fac7b483b1165210442c586f7164a19947af85c0857f2c5457782ab81b22ba204acb150572058c04a81ba83d30f94590409595de000458980d515ea01ac2838505091e0c8c19580b706ae2cb458e80cd22de1d7422f809482f7141426485350906)) (q (ReplayFast.packedGroup 6 0x442c422481b8a1a206a234c57b08d1091e368824696270cac8dd44318ada10c2587c6f12481137e3b984de90ff00dc43f43e788360f9a0e6c72f039909f63bc827c91eb007447a48b980a622e2583c6530c9e19540a4856896070b447ba408f8152023a492c2d112490b4e3bd82d29037141440d478596ce2eec06b878496030aec4c04a5581aa2daa526c0c1149909c605e80c114a908a61388b00820b04141144b0184e647e257ad1e305c91c561c6838f0e292bbe77d8f46828f0cdc0a34ae98c1e20cc411841d23ae4582570c7031ca51e0e3c192168e173a0c358870a957b19548804abb8dd23e92549c48f1c7e1e5a495c623125529e653c8282951b1ac47274a8b9022462a53ccf0b050129b62378ed294d73d543374a35830206ca517c63321a10d5e6e583571b7d28b62378f3686cf1bc4396834d06cd28a639591728bab22ec3108ee085670e3c15945cb85921ddc38685cb0baa0fe445086ec943f008400c80831ca523662ac88d8923f22847ef491b81823e8a46cc55f0cb523461fe80c5202212ec7cb48a385aa3ffa145c2330c1e0a2a441c64b206921ee15d915087533cfc66d431986320ea2227c3b7089d180e2058602841f083c0fa486d99da07b45e248298cca335a3ffc55d0ac6196a3fcc6e50fcb371c87f47d9817e0edc80846eb8b421c4a15fc2bf0dd51e763ce8d8906da372a3cec3710f39113e11a844e8f9302dc1c0467189c219c20acc1590a551f0e285843c864308f419047ad847a446a3cec37b1b051e4e19386351b190c86190837e8e2b11ac0a446fb8f3a1fa48ef46c18dca1db2357c43503f919c629688a314f1176e0a783250f022b420acc23702b1170604e82f68b6f130c26285b28b0703b4089457b871a0e3c23181488adf146475a45519a6a086c67f437d87261082189c7150d810a4e8518baa82fb08bc06b8f6082e30d241898349052631bc0b88cc7207e0df4665873702f90df61838349052631bc1688cad06fa08e40c48c7b143e09ac4cb828d19490a4e1a48313069205c46638579052505c60b8854586920c541a3c23923790a4e1a882d90a8905c61a48b070e5a05c42fb812682e30d242a88c6f207e33343bf863d0822321c2b785f10ce205c431c854d0b16196c660829318f6330c10a845b180d0a4e1a48cc50e5a0d1c149806b0f4e0f345ba456f86921cb438b8cc9042e087463d8d3b180d15461a48ccd0efe40fc2c68c530c72321c2f88cc9042e081463d818919250c4e1898cb48a93048c18144df89be14ea2a2cebb02cd14fe321891a89d30a048aa813d003e1bea25fc50f212d0b065b68c8505820b7464141cf8a161d8423541cd84aa1aba093c1cf11a207340938510893328b424c833f068a28d224cc8d9145d0d7608d833710da0d72238c8431e422e8a16bc2d71fba1c3222fc06708b60dda218c65f21d90f9e2bb803f07310dde04b80ca86e7325c5bb80d917810d9e3b6867f0ecd0d663d98a2110fd0c362c283e709aa179c27483b0853f0a7c26a42eb8f262f02171d02f20f2136450842c1990a328a15ecdcb057a36aa15fc7290e56247c85442bd85c6358a159c38d1d020522155c4310e710a4627084d915c10a2e8b8873e84fb1b942768fff0b061c4a13dc335130509d60f989aa84df0cdc74142698c1e36e471d4265846e28a212fc57918fe1852123c2d50bb5083e143874723a907de16c8e7a83df141c8fd4187830e2d4a0f4c4bf132d061e5ad86f7167905de2498491206105c62f885890e8e18e2072c2a31e91025633a8ed4806b15f47174009892612443e4400180022c3c01a81a700122c0c09a8b01012a2c7c5918001161e123c26584c104fa09bc5948b190e22126437b816f151902560008b0f006a123c0c3403580120004587803504de2c62030c8071116220c7af85c2806b00d45918001161e002415c84c1099609f459487110dee05bc4d4403595d20184577803501b22c52030c001161e0ae400484cb099a07bc0c7826516260ad458b828d132d002603080090129018604a8b1b006a2c540008b0f0a12141c2478b0100c203941ac83091632097c13b830516521cdc59281f11d3e29c424c8b1e81cb039400091d3161d01860728b1b006a2c540008b0f00c22c040bb8001161e097c58b850704ee2ca43a789ab012a00040b88b0e82ef2c0404a8001161e123c74f8b1f02ee097c13b8b170af62ca20bbc17701ca2c6c01a8b1516320d644f08747165905de58d8035162a2c641ac8095091e3a7c58f80e516022ca424c89d881cb2c040008b0f012a123c072826b165207a458f849902ee07c44d141779602000458780e504d62ca40bb81e9163e1264283848f0e9e28320f4c001161e02542478173086a2c820c3c1e9110105f60b789aa82ef2ca41a8809516360004587848f0e6e2c940f880b71605039658d8b0106a20b4458c8b1701ca0a2c16d854902ed05c6247857b163e02c40b9409582e202540008b0f0a1205bc168818d034e05045918b131632000458784cb099a130413f826916521c4458b82b50dee0a345354171806a0afa072cb03041e2c7204ac035162a2c6c0008b0f02f609d4030cb1906b2474a01ac001161e05bc04a8ae900022c3c072827f160200d40c4819d03422c4c58c8b2300c216740b88b1f079a01f43d6879902fa0a341358b1682e3) (q (ReplayFast.packedGroup 6 0x424a475cbe1047e1cfc51e8deb00ca14945a28ddf0d1a23ac6b18a471bda085c0c98d4a948f32cc0c98a7c91d7076c4758788873300fc1cc4a3d9a2a15fc01f83c720320f9a4b9c3ed08be37942188dec8e7f2f845cd873f120f03646c4473f8e7e2e6c5f080650a4a034c61e8ddf197e32cc04c81891bda372c1108d4a8e7f2e6c5f0823f078e1cfc6f587e98fd2377a475cf9302d51fa6032852501a630f4659842f197e37b46b180990436372a39fcec31a2908fe5f0823f1b121fa439f8dd5009a03547cf8c3c915337b440dc18d0416352a39fc73f10362f843f4823f1b12377c33a8ded01aa30f410288a8917b035461e80a7011222a64548d62903b34542bf803f1c5d206e5f087e9047e377c39f881b1b12019429284831446069c85f481b8e7e2f8411f80651a2a37ac20d8d890cba377c292848301aa30f422d8ed11bd91fa611f8d89167a2f8211fc73f0fd208fa1ccce9b073108fe39f865d103a01942928deb1bbe1a042418ded0bd6067c68a88bd1baa01347a98f9f1f4e08ec11f81a91036266c6df901703d122f68c38be0903b2f8439f88bd0cba01942928ddf0d261a046f6881d088a120a40ec5eb1bca165c5cd881d1baa3a7468a900b24661f5a40ec5eb0b2e00cc919881c8e7f0194292873e8c5f106c6ef83e51ba90dae6f6845f18790a3e1478f4485af035c61e418381b22f82032c36b05ae01940c1408b811a30f2032c065011623ac8348972811718bc032c23b197e0194091910f168a241c17f406584760b645a2809900ca30f46b1808b117b37ac3f4c68d1bbd022e04591df042a1fa46a58a21032a06240c98de51a2a2e6c2b6907283070dac0c188bd11d7053c73f48bd830636241b588bd0972033461e8231153922f65b381831b120b5c1b58b4511d6297c45e8235148d22f611a88bc91d718bc0c1c2d706d62ca4068818290370a2402e811102fe0f0c6a58079035a067c6f288eb1a29060e16b836b0306206c25c8973819a2a7461e481b96ce090416b836b0306048c5a2872d197e14442068a3d103625ca51ec72d1545206e04c8c3d00262bf41d68dd5017a28f20c1c123168a1cb4288818309d612e440d80cd0b8230f46b18305154e2d141298113042a04e46a54aa78e5a2d14288881b0b82358c00e840f043a37b20c1cb4502461cb42888b6703062a8e3b48f9d08a6131429b4183997e026461e8b67168a048c396851108160d441208aa3004600840098afd075a2a9c6a5819503062aa454f8a80954f088c5534aa9832a01ac6f291af13c7278c4c34aa79bda114c6ef4aa382462d143968511081a25ca52fd1630dca3d724b9c1230fda409c589802f04a603ec18281d903c518be1188d8889fb034c5f0436b85ae0dac4b98d890c5e297c05e8c3d019a1954165823109f9297e1188a448c5f03444c783491b9616c41a2862e92e708fc59048c58caa0b2a408c45b1cd51f9604c8cbe884b15e4753436b85ae1f941b58d89046208d4562436b8fca109465f809906d630f2212cdcb084a0cf491584fc884b291419c80d114650dae05e87e5084a297c522836b1bd645645918a608fcb1f946c488c50b6225ca3f2c239084b2d147c9881086d71f940ed836a85af109416b8aa293c7278c4f64aa3964241a40668c3d017a033472e8c3c953b02f40608a40946f273c09889c48c5f2a740988aa289fb2afc0988ac685af13f43c8842505ae13f21b5c21d1ac50b5e65f8a3705ae120c6ef42d785661b948b286551fe247a428587290e560dac1b685e1143e0b5c79d862f09861624235863f22de249251bc6e5203513f65948b1e884b13f479a84248fcb0cc451b41478236051a212c4fd0fca109245ecac9158110965908425150a32fc45e8231155239a2542c9d50262277a53ecc3d147708546a54a379cee20547828a7c884b1c843a68605130a264411b8983130a22f4212916692e725cc0988b1c92e708d456a48c5846a297a3f2cb290fc920d62fb86010137026c0e947e589fa263c79a883500060cc477a89f5026225d43f28a90917b126458c4425a3ee190c21247e58e421d34310858902622b8c55a89731546046c2ea810d23962b7432c884289fb32fc3f284fd029e298451c8a5f149e2c9c59188c51bd63c1411a8d890f3a3d643c4821b1ac51f9627e87e5197d204631e8a851bd51f960a787e515b204c44088ae68fcb0d443f28ad5049e2b8c408c6e5174e1cfa3f2c811155e04c43078ab50fca37aa408c9f521162a0c45e47e58dca43fc6e3919d1bbd1cfe2458dde89fb32fc5538ab9132209ec4c48b21132a183c28e8deb0fca39dc40888231c76458439f8a3b0d6e13f45748a3695732d4c6dd82f515712d4e19e8dcb046e2aa66c48099017a30f2553c9851642275409889dd16a62aa4198860f1bd62d6c1a18aa696b713b45ad4b67890a377a5adc6e51b8e46525a9c9e10c1e37ac5a98aa70fcb1b9427687e496a7046c84591d911792cf606c8b9a965b28fc3078a489653053c65f4b2794c2422c5274b258c023a92591ca5f0c1e293a542ca8513552c860a88cbe963f27d44c7813114212a16547860f150928f651e8a3e963b08d4571471f944244fa0dfc71f037e0b9a58dc2bb0ce12c661a78dca89a7134c0db444f8b7e113a58bcdff1bee14d466248b5866e22d242fc65f10bd186e316861a962b) (ReplayFast.packedGroup 6 0x38e0308059001e10440f681db17c2358c07a87b31442486c0ca88ab1bc901866f58059011e3794071806101ef067c5cd406181c637b40078411086222244108059168a00e46ea80f71a96088c6ef921b044230f421381d500c2372a07bc18900b1038e0718dec81eb00f474840e3801e104421888891442345443f8b9b0316197c0718d4b01ee088c0b483c7187a37540338fa681c7345443f8b9b0326016205bc1d92085023e6f6808f0116352a047c0590446088461e87e51b95022e0ca80599bbe023c02c8d89011637b40c68d4b04123ba461e408b8116023c02c800f086e2f842148d89168a08146b181df0346038c17b913b1445023e045800f086e2f842198dd5007e01646c48411103a1f7c3da88bc8117377c6c4808b00b2023c5f080b71bda06346a581ff1ac6117c51140b780b2022c40d8d88811f023c6c4818d1a9607fc6b181dd03ad023e4548d888117377c6f58d891a2a003c208808b17c207f401e808f1a9602dc6f28665115641ac3ef85eb0bda1ed46f68d63014e0214746408f807a36242bc8059001e104471c87e10f3607fc04740b783360162047c0d523a20dac6b1408b9bd6362468a857900b2003c2088047086a3754022808b1bca199471c87a70fc20f1c3cd84310c2a37b42f68d6308be30f41048d4b00d6020a045cd15008a37ac6c485790336352c71c87e10f3647446f6808f08be082461e405980b22e6c6c48ddf001e10dc0c140599736362402c818280c30bdc89d40599bbe37ac02c8b9b1b12003c20884351baa15dc0458de50cca46bc0308038811736246f5808b1bda056c2c385a1016d038e6c4835706fe266a05bc42b086a2d1406b8cbf187a116c0a480af11421442045c4351baa15dc20891d11112208410580391a96063c6f240599736362400780590306019621b8dde80b32e6c6c481831bbe003c2088d891bd634542bc8b9b006e38e43f0879b23a237b402c8065187a080c0eb8d6280cb36247bf88611ac607fc6a540598162003a028c07106ed003e0328059011601440f6800f008e02cc0468c3d1f56358c0c98a3a811f07fc6b14051801e377c6c4804700a22d2c0598d63011a03d2028c52503c2358c1028ded0cea424c07a400f968a02dc00780510b1a377c0f6868d011e02ca007cddf1a2a02dc0f685250d1a121c121800f24761624188404f923a4312007cb9b0486003c6f281ed01c6162434e8def0e96375428591a3011a02cc0278c63238620945b040e383da2d14071863a801f07b45a2800f01c718440958cbe816f377c5cd8d890a4a035c61e8a5f1bda08148338d628117016403280b701c6067c68a8deb0a4a377c0238fab1ac615e40cc8de501160f1c1f28dd5148e05a46f687e110ba08fa045c48b008e3eac6b181930476352c059821501150666349900681c7016405b80e31bbe011c41b8d6303d230f410a818d1a9503d61018c3c81c737ac6c48d15016e016403281991bbe0f1c2bc8b43168e0f941f68dd51bca01140b4909d0cca1f743f084d91c661f143cd885d10ca170c2e385430b32166c30988571e96038c07a41999bbe3624023852509160b5c0cc8c3d05f62d2c1018d6285f7149424584831b120b5c34b865108a606648868c3d1b1208246a5819702462d1465f813305f6144216bc6791bda082c0cd8d4a816f016405b82d703ca01447d580b31ac6023461e818914750b5e02c80b71bbe36245cd82d703d33624028808d016607746b181ff1a9621840f44199a182122a05bcb9b1bd601640328d150af202dc6c4900b0fc221740cc83c701ae30f417f8de50cca439c07b8ded1a9621846ef42ff9bbe035c61e808d0a4a0d946f680d7187a082c74b8d4a83332e6c0328059016e14946ef81991b12122c24190bf05ad066603280591a2a36246f58ddf0a4a3eec6ea82ff213a125c245865d0cf237b41058e851a961ccc2f08199197e04cc7ea42ff9a2a37ac6ef80591f76375480587e10f361f743e2857900ca1494245865d0cf237b42f58615072600dc65f813301f2318a05bcdeb1a2a15e45cd8525168a377c80580b70fae1f8445c805310b621746f28fab1ac60bfc1e383d9047e37b43408cb3090e30f422982191b9632fc09581cf0a210bfe2f68ddf0a4a122c241865d0d0211146f685970c9908fe32f90e4816f37546ef8525173615e40b487e110ba02dc24583c7213a1f7c3d780371bbe38cc43887bf0a4a122c1e3822f0142036c02f807c816f197434986811bca37b41e690e480b308fc05b8dd505fe2f845cd8059120e2f843f48b9a87bf034c61e4059816e375411f805905ff0f946ef40599bd62f845cd8907016e37545f0823f07be01640b9815b17360e2c0328525168a377c27e8c3d196637b417f8d63042e352c038810303c50bfe0ea809705fd0f7e5cd89071a2a2e6c1e380650a4a377c1f18de501a630f46598ded0cbe413205bc23f0e7e23ac51e8be11b120f9c6f58ddf00ca149405b8d6301aa30f452f81e9840a37b205bc3ed07be1634025815b0bee24240ef863f08ea19d47bb8783029201fc0d184711cb636fc379813f03d202da1f3c3c70c5e15dc1f38807073203544458ddf011230f44b98d62947b23ac0cf873e91d71cfc5f0823f078e01942928d150afe28f46f588eb1b12377c1f68de511561f8442e80d521ce30f46f68a5f8cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c274432384ca29e218dc265173d0c1e13291d48187030c89442e5839a3f743884273846a09a20b2c0b506de0592134c66d0cd616d430281bb0f0e07f2132c32d018509160f78510837f1e3c90a4109821a123408d84db076e209c28187cf088e45f2061c57704ca030c0968268818709cc2f680c306a20b64159831a818709cc13285ed025a0cac54784a9065604b4183823702120a2412280c30a362a22084c12d14d20c1c199835f101e033c7e782448187046c19b871d028e42bc741835f05163e3408480c3101e200c89682e5037e0e243fb91ce85df0b54303427384ca09cc096832b15210996271832b04ca0bbc4d5431b8eee1b9416a85e102d6177c50f42ef86360cac177899882d71ddc37282d506463dc42f0816a85df0cac18384b282d70bbc3688f3b057e1d840b54265865626ac27185ed04ca145c254831b06560c1c50d8a7514e21364119833d102d09962f684e304e6099445a832b0a2e12a41838a2509b213ca132c32b060e12c413244f3866a205a259c8d311ae12ca258c51706ba046c19b871d1c7a033c401880b1cae0bd617284b102121ec417a43238bc20c8a259c77705aa485443a86b10965138e2f6827306560c6c4d58a771456135e11888b48967135c17ac51705e9113e3bb82c90de2172c781915a86470b1c3788777242a177c50f8f3b0d8a1b441598b070645112636286ec864705ac7ef42f5918e429a139c5ed04e604b419589ab063629cc8bf824484e70c8c19589ab0656266c8f8897e84d30cac18d8a72848b04b41958a26845306a4389412d8892091417a812d06560c6c191899b089e0dd4196863d096626a427686e504e608a475685b5134e183c11b82691c1e29c41c98a6e896726a42f28272889f1494098897e848b112417a831b0646091413991630cf247a444c834e848b41a418d832b06461494122862f133604c42598a76848b0cac122431d8726146418e4449825a0cac4cf436394aa2d9218ec3b7110907a651b898283030edc2718523021a1b8427c8f7c826f184c8f7412d864604b417a813722c611bc4eb8e4513a61e344c280bf13ba0c6c4e08f511f2a3f6209bc12d030204dc4eb82f51c8a274c22789de830304b44ee847d026e275c2798984825b0cb40c081e905ea458c23782370cba0c1c0968599063a45fc3728149138e238471a880f06c60d7c15c83310a3d0c7637282f509da458c23782371c8a0c1c4c3898b13060edc19a864b089104b609681818302166c50c418185ea39140f4813703021974183831b0b3218bc227864c830327bc4c3831b22fe270a0b5c18102d507a6196863e825b213c09682f522c611bc372878d09da48ac18e914d1ff6090419881e916623d1a31fc31b115e04dc317863f08fa13cc326d17f138d18fe3178a05142e11f4279c0bf05ea3f1a139c6e509da0bd454082730e250a6606a8c5084530bd4114829888930d7c40788151e123c14224866d09e616d4385413785ea435c2618e6d08de3e1429e84051c8a45bc09b810e80db01b473642f585ea17b22cdc31b0b350bd6183832b06361dcc17a85c70c5f0cac4bf42a18542285a259c4b3150d01a6034806d1cdd185605e8c028c27338c44b45ed86461f9a2eac6b713e5171e8bf89988b37166c4c945a99066208c476459ba2fe273a150c9910022285214fc2a1053d0bd64e882f51329166650b89d1132a1b34502457b8ce615ea2c3cb71192a0f3464c4577865626aa27eca851309120e62780d317e1117e5e980d3184d10c66898c19043a33da217ccab123d0f9e3b081d687bf375c5cb83cd1b990ee60a88142870318c42ea435986b22dca1b2c67906c9038e0718c9086ff1c8484b4377878e122a1b5cdc9013232ea1b2c5a110210d665de80d318090d5e034889086233eb43a642fba1620bea17fc34b07010bee6b48e4085af351c6ae82171bb50ad63628b06848717f47e141ff825617e40e4409b813a170404d41e98b4216a47c541e191ea3f4c0e941d785ee24520e4c8bf0071068e0d985ad1e71038e0718c048333221c15a418d94da130c86b40f7819203dc44641818e5a1cac45090a903020d3a0b5c4c3098a16cc1dc412788aa0bdc8b940f780de0322071c0d716e5022e1e3848480c30f1c1d74059a13e439a01cc12b0a21003e02c80610072003c0f386770312352c5a2808b1ac608bc10982410f3a32fa007cd151bbe00e40308059001e10445a28433086e37545f0808b1ac6023e07a908102d1022e2f881db02d61cb40934039811e016407b8ddf01163794007805900c200e45f083df1dd20182047cd15001e01640308deb0116379401c8be1007a10445d487df0f6a029c0438c3d1dd2377a01cc0391a2a06240478d4a807300e45cd81931a9601946b18215187a019c07190a48073104443f87df100e00e46ea84351bbd022e02c808b03423452045c00f00b201840458d4b011e2f842d0867b1bd6104401e8ba90fbe1ed407a80a71ac6021c7358c3d01c7116c6ef408f80ca358c04782151879023e0328d63197e02641098dca80cb17f405b406180b2003c030808f033e2e6c071806517c2034c61e842f2435038e02c8189011f3454030800f0822023c6f2857301c6358c0328be1031703d4840903a81c7345404780e300c234546f2800f0822419c0e48be1010a00f40c1c359014d) (ReplayFast.packedGroup 6 0x94480e9107046a09cc03d80dd0c86192c05a8fcb234a295a018c4e101da024c192852d10ce17241a58919122e1bd416880b100622974289823902de093c83182ff064618cc1288569203a28d202ac0550dea03b419282d106a21bc41a58321055e01dc12482571222293c3078a650cee1c741079117234209a2107c91105a20d2c15786f514b23c94079823921c605bc17f820f060e24ba12bc0ed047a015403b832506420b441a582af0de2487c4ae80f104ae445c8d086cb0db608e40b7906305fe02b4054818484af0b4419280ed047a01541a5807706a20c8412486f5243e299433b895d055e27cc35b823902de0bfc886823506863a546c7407781da01541928321047a024c28b84e12166219c411807704ad09a611c816f05fe443212bc3510c0e26244c1860f0e3a1ce435886b7222e263203bca6501d9015611e80ed00aa00c612b848f06961bc40588325020646fc018876d06f6245477b405581da015405886f505a2299403b8a3914b21c7427a424f864a03b4190834b0de202c416890630aea05bc319830701fe3e0c49285e70472169c82d407781da08f402a8a650dea0b8c19280b11396281c38e80770f9a248203bc6b70a361724411824e80ab138411e90b310ce208c28b80ed04d2095c33d871d0206095c192832105a20d2c15786f1016223d40a091bf0a1a047c018876d06f639042c981f303f2181431187390d6239c402a84ab098e40341c58433161e078c0c280772271095e247832506420d2c1688123223e1cb418a91b91fa61c5c77281c502022bbc2a6825684d30c94076823d012602c453282690e3a0b4c4c6432185a244ba169c4e12166219c41185c90a2e1adc127c24f1df909a633d823c849f126c39c80f3072218143124249849e2b5211ec32501da0d2c1a342258f423c42076c5db01d906fe1be82491d95059608f8388829b15bc2598fe881db05944dc80ed02ca284c4c7810d0a4616c42f684a91396281c38e811b017a123428d814d23c21f341fd85c90b621dec2548a07064a0b44819907115a208e40b781bf06460e2418b825b0252430a0b2c165137e03b40b289810a2e12a42d889b711b626b446e834312423f4406789b510ca0b4c29389b082cb05944ca80ed09521cfc0b2c16501d906fe00f801701061c3a0b2c5170ef612a41688325116e263426c8e3310ca219c434887110d63c242e4882b0f7e3c14819823902de438c1918165037e17843628925002e44120b2c987132208d4441898b1b3a09cc0b283d5091504e641d836301ae03645db40ed84d204e40768675137904e608182d1065a123c1928123223e1cb41a491b91fa62c4c12a82530fda07141b7884109c61b6c402919681db03b4134832505a22c7c0588103211a346408f816f071103b607684e1064a0b444c089bf012642cc43280cf124215144d640ed89c209a419282d106e2265428b8103065642cc433886910e221ac41188390f7e3c141128991047a1dfc8d883210d3a1c740b7859905020e24764801f002e03b40d881390105089608186e109c20c941688235047205bc1398165050e190c32586b113160da437c89870b6a08947259107121e12c2195c32505a20caa1b8c269064a0b440498103065736bc0b7832a84d309a41b88a1089eb05bc8318605238a0c1a1b8c26905c6284c58f8a071372263c27a86b7091a02c408681310a461b8428d8325017a3c443e687cf0b9220e44138efd09361be407985b5079246fc47a910716061e9c0b783cf06e2307a27aceed172a272c07980bd1dfa16bc8be426984d2264c13482e31de214a443280cf09e9151611c8fc889eb3c444de42698a8a024c4ca854505c642cc4358f0510e21efc434883910ce208c2e488330a2e024c19282d106a226044c686e11e961adc07986f90b6a08e40b781b3060e0c8c83181f5014202c476489892262093c30784f504d115162a28995137e1cfe8118a0c8a8b0b8c859886b1e0a21c43df88691072219c4118865019e145c39f832505a21d2c4c0898d13221b842a286b7130608e438e816f04d11d2e1928f11137626dc8da82491e951cfe168877f0f591c2e52d88b715410aae30782ab218904e624785e309ce06cc48781388d9b2c940e946518ba23d92134cee70df21ce433282688bdb194451c8651068a2a52092c72d024a0c0a18ac31506921cb42f646af8a2a144c4f941098212411234ec9cf0cf7024c4c14677956a19dc51c467994c204c456c467782622aba33aca19139e264c8fa8a108ca30cfc1a18a328c9b437c6d8463f88661aba31ed13d09a9060605f81808c5f298456c813115cd184e5fb873717f1181e12789f68bdb00a400e8015004a138a2efc8d51dd917365b98b7d0e6e2de2271cedb14390bfe2a7855709c50b1613282c505fd172e55991ad152d166e7d8852887ab190c2028c2b08d61c3c84483b500f60f540d9459984ca0a1c44781f4841f0994107457782c2056c19145038da20a1a060c2350182037227cc16102b60a0a279c65f1b3513a60b0855502b6159c36e828289c722847e585fd0be207d2259c6b101e60a1a258c04d245d111e26d8f0e871309948aa436f84ca46621afc12d1b8500ee132803a847f15b411f43338222400a142c26505090a1e132828685070994141428184ca0a02196c2650b990a2e28e828a8657)) (q (ReplayFast.packedGroup 6 0xe4c1748e04824f00a403b812d05de0e2c093830903a2183c7678dcf072625b20e8c077025a1594177855300061b741c5896b060e0bb2093c2ef127624f437f89388063154c03b8149208200a4096856505de000c36e8963024e25844af894d0b7e378c1848ee5126d00a6001802904de252a014c26f00520bbc4168948805301dc0e880290062253c0f5c62d021100c61378940805301dc01481d100ee1594177855300061b742b089410c6e00c43c089231c5507462a9800308221584087863700ee159417786dd02920e2c137894703a2183c76690411c3a06b46d041d185de25244a1893f0dfe251a087c07720d2052203bc00305de05241c7826f03a2043c03b894b1292250c4a086b7170624fc42a800304de01dc4a582ef1292250c35b810f128215942a986dd0ac218dc3ca8eaf128d049e17785d512c101de03b812703d601dc32182ef04de000c3ca810f03a209648f882951225013e0278f58852b08cc27090b310e221ac40c8f05243221ec7ac893701a224b20f5c0031209049e32a8148821f05241c68ea30ac2154c00181eb0c721814208801b071e02c4171810f024e09642b282ef0aa6000c36e855b0bce09bc3ca8e2717f2074417f84e10a52219c2e48823062a251c4bd896b12a60a5424f86fd12750c561c58e110ae216fc49f83990f4e08dc0448d371b4e07546c041278aa6156c17785e704de000c3ca81d105fe05242b08491060e099412c84e1062a0e0c6f28529226a21ac78286df0c86081438a8d7b024e37fc1aa882d12950bfe00185130a2e25ba12cc2ef1201074619081d103d7096408441d185de000c137894505fe25c411b897503a215942a986dd0f2a369c19085610ab618e40f681db03d60b8c7448df31c4d0bfe17f832185de000c137896912ea07444a285650aa61b740a4838b071e25741908231064a21544ad895108ba0e4c6c9432582920e2c70883931c4211d44a8432192ba0bbc4ba800303a225dc13785650aa61b742b089710c6e1e547574315800616fc1c1430780060bbc39e897885d3334429a8e0c829f09941dc40b384ca04fa001c72109220e3c2888115221602cc0018109060e0ba40a74307919e0c1c43280cf12421d44498430785de45a4719896c85670cc43b386f10931053e177848112e902ce292802905de23bc4808131119d00a673a814880071dd4159802900060acc77a877500620bbc0a4838f0ac20e342a983291a8a18ec4798e5908da11ac3b184f1248500a60a4812d0036158401485530062053c29e846f0c7602cc88a82c485ff05241c68ea285df0acc13788e911fa08dc08485610aa6233c79a890505de23bc31b860f05fe0d7c1848ee511c90bfe48288fd11d208dc46782ef11de183c2a985610c6e054472c80bd18190bbe058827311f222d42ef88e485d318d412c42e382920e2c1c780b120dd0b16096813e85570cbc08441f983f20422139c14907160e3c900426f806204220fdc4370a6d05c60fd810984e6299413789a912fe09cc08480930556266c0b88345132d0aae775899684e72664137897f0212423c4d4426f84de25fc08484a9207a268a137c2c904de266c1a582e284df09bc08484a9134638cc43888191e6a3cac4d5426f94ca2662134c265220509061328cbe82eb05d4281414789b2144c1554109934a0dd4084899b028e1df412082690d6e146c4d3897f046e09cc137899884e704244cd897f04e609064d281470ef226a20a3c109133626941ba897f028e29942e34147934a04244cd897f11a6235c1ba8997247a0b14276824113320c244288147057208dc43a89a684832694084899b12fe0b148b186e509da48f446988d7229a3ba48b5920f017a0ae4617887504810b16084899b132e3bac4d44109934a0dd4177871d05d2268c28d814f0f0214f427d8791058a25fc91e89a9132e148c098811b06821b844cf846f02122682177c9a5029e27fc4cc42e584ca050a15ac777242a0b2c17782b485c7266c13284a90ef61f22169cc5b0e6e315a168c51706120d72146c2d505c909d6358873714d509a64d1897f04d2266c0a784fb078e19040968103224a050c21a913284d309a4139ceeb14ca265a134c5c706e908f6117823d2231095e058881e84a3094467a821d182909461118217182d093e8c08e1e8493365c2798d98847b198c70c4199880e10fa016c017005a03ac0cc4239925607f2076c6e70dd5015661a8c31051a308a018c0551e6a00c203bce590e2901560188ef500aa053c01887930eea01dc1938d8d0c0a12744678b1f132623344c882350a7e0e0203bc07700aa00c416880030f260db41c28b1e80ef015404989bd00aa024c01882d1207e000c3c983311952149417186af0b963c34385405580621dd416883271d8100c6168803117ea03b2018c077006201544c9420f815a47b202ac07700aa00c4508407780ee03b202ac03100aa03b450c807786961dec871405581da0c94168834b00aa1dec870405581da00c45329039139d00c602a8031064a03b41908ae5069619e40588a6114ca2adc11c816f20c638c413a403181da08f402a80931232245c27083250de20d2c1908031047229940b782ff00ee297488b91a1221901de19280ed122e08e41a5891902de0bfc52885150642298c296886b1e0a21c43df88670b920b440a683231496) (ReplayFast.packedGroup 6 0x240c47888e1119a0c2483241138ef21b94276812d20d2458c4278edf057e00842ae802b078a0bfc340869322021dac79d8e991cfa044a17fc15f02b600ac01086e50162049c314832d1d320b2408942bf85fe1de4276879122c60c541a38a810da20d3c15f42ff825a1cb481386e50596194c327830b071a0bfc540431585920c522e3c265020611722d9c2651ac516c623e81bc8b3314241ab82e8816f142428380b70609164e28480b28af702a4017417b84ca05ea04fc09f005d050613281408aeb06843894561962214420c2c7230309133626684c9092a15822b4c143027e01241744135826a07ca2b3c3291e3a00ba226c09d215a02c2225c0cd118103161fe833d018a11340a58dd30976112a296c76f06fd14663bc8fde871b159c296420f8e560e32016c2af041d0096012802c89c724bc05842578556095a26dc15d09c50ade0af82b682eb0b540ba42b580ee2c520b5c2b502d50f461c984db115a214c1e88853107a213478483930a32395406991228acb02f487c455b84de277a23ec47d0efa3e1476f812d0ab5158603c802e8ab7008c0f5855b047622040fe455b804607ac221455397362ec439b8bae8a8b0e4c914856e8a7f325c60480d716ed14b618581cc8a5308c430a451f81fe03ec017401b81f603fc00d44e3811a01c401742b78b420ada207c453081d01b6033806c889b033c43287d1108e43142568f4e871b17e47ef431f9c822ac2173cc971782035460442038e3a22d408d83371c662194067880321f6080c17342498e4e0c7c2a4417d82fa3d840698bd6847b092411e866522310d8e2d9827286b71e8c1ce42a184ca2cfa0dec1bd132108ae1328cba837b09bc1508a0f025a0d8c50b89dd04620cf405e835b06122734091872d14ca26ec78887d10f761fbc7758a150ef21b948a686430ffa08ac05081bd044e0b54182826d1ffd0d6e05e89dd067a08c41b18a1706b6138c50a82bb22fe11321adc35b0f56203c08d80cf139a3f341c644e385720a845078fff0d8a1de427686e50e2609f48b180bd025a23ec32885e5064e0bb41b789eb0cae3ba4500848515ee1f6408a8aee889b0e344e642a184de0d8c50b852513ba05448f882a1095228247198865019e11344e68a652325113671988671046219440180cf02360cdc1848f0d10161c741688af51d710d8e390826506c61b5c1ea874e86c723ec28f85290be20bbc390844d141e1dcc1b18659140202f427189f707fa3e5c468810d022a046c4dd84031399113628f85290be2190c1378f35142a277439088fb089a280432c832106961bb429645298a3e190c132872111f61d343a787730d92283c190844d1401147e1378f35142a147c4ee8529139a1c5c296ceeb137514a679a8a150ee6423c507451f84ca23ec1b48d448a0709943678e42801f099400741099cf204221c5c38b021113ee36a81088007000c0844385870a042211cc239021113d683f810889e718fc08443838706042217dc2fb02110dfe1bf810883c30784084431986320422271d06102110db61b68108897f21b4084436986d20422259cb13021112ae6aa8108893f4894084449d8c360422248cfe30211123677681088903432408444779fa60422238cdaf0211117668c8108852b0a54084444f8c46042221dc621021107c60f8810883cf079c08441dd83ba04220f2c1e5021107b60f68108815b02b408441df83be04220eac1d50211076e0ed810883b3076408441c5838a04220e3c1c7021102a6054810882df05bc084442f8c3a042211dc23b021107f60fe810887f318cc08443d58c6204221dcc627021105e60bc810883e707cc08441c3838604221ccc6350211095e12b8108871f099409e436186720d821c6ca6513750afe3be82be849b0934141438b82de0b1c140407da1ea01f215bc5fd04e5083e3748329056d000e001820e870b000c36343838006138a1c0c003089d05ae001816a851b000c146437b800610ba1bac0031aad0dc600190c686df000c48f436d800628ba1b4c00307010d8e001847086bb000c37142bf80060afa1aac0031d410d46001923e8697000c4214349800647f21a3c00323fd0d0600185ce865f000c75f432b80062112194c003110d0c9e0018fdc864b000c28f43218006405218ac00310e90c2e0018a9e860f000c75542ff80060fe2177c0031dc10bb600188a0830b000c0c241e38006078a174c0031cb50b8e0018e62859b000c7324295800638da139c0030ad100be001802e837f20cc2e481be824b000c09242598b5a0c2a0fac49d021101de18f807683a31cb48134149897e042209ac68d02e1049e09a8133021f40b408440b183ea042203bc727204d00c66b481088053153485c401b8006057c82840038036241413788e904de000c166825902a2004446740238162042200dc43b0007006c00182ef0ee2240200dc14900ee00c400d80230972020c2a9855b021e0bbc2f38029025a159400186dd0716389c5d88e111bde0f344ab83091dca24d2018c077029200c409384770af5049e018810900ee154c00185610c6e02c4139403180ee0bbc0a4810f0062392478b40318052000c177810f00ee253c09685650aa61b740a490410062049c4a9895512ae183c1c18ee51bd20c2449a412780ee253c087800305de00c41c58ee5024e25f44b7897b0b7e))) (q (q (ReplayFast.packedGroup 6 0x12420e8c26503a104961328124837f09940df410f84ca043a33ac2651a8913ee13284fa8cc3099469c438584ca0e1211cc2650471195613291b889eb099427a44f384ca13ca2e6c2650b990b5e13282d6870709941c1443184ca10c217dc26505f50d66132835886eb09941ba465184ca21020f0c26503c112ae13284aa8c7f099485842bd84ca0af231dc2650e910b0613282c0893b099424e463984ca452a31ac265204d07f613281fc8a430994290463384ca21e2318c265237d06e613281b88c5b0994836462984ca249a313c2651db5138e13284e283e709940f941e384ca078a166c265059918961328ddc8c4709946ea462184ca30e230ec2651ba1186e1328dec8c33099465e461584ca344a303c2651a1905c6132817081630994058460384ca37122fdc26516890c0e13283028603099418045f984ca36122f6c26517b9179e1328d0e8bbf0994648430584ca0c1217ec26505f9176e1328d5c8bab099460245cf84ca37922e5c265173516561328dee8b23099461e4575a44235ca28cc409238d10de13281f3086e02c2258c7730a79122e0908858830b1aa412d86d704c606120a1c26506620bf424c40ef8ae603ba057c265028602bc22e41c9804607221c6c2651bad0dae1328d4686bf09946ef428f84ca2e5a115c72d1451038e13280e282ef099411d81fc810709940bb406384ca020c6f380631b0e08ac61d80d517be165465d8deb16820a3c095920a851f09940318d87045630ec06a802317bd08ae13280830456379a031c2650106379c0318c3b04573ba46ec418984ca05bc0b8406384ca08ac5ef81891a92018c0698b99033e09940418de717be344401e81ad035237846de836b0fae1e6414785751b9108ae132822b0106379c0328d61031235241098dc90132085461d418984ca020c6f3819317321654340818906be30ec0698bdf197609940418de703262e64340818906be30ec02f8d11032a378443f87df0f5e02a401180ad02660e346309239078e0f347f38dce86bf09942d68861102205c2041c16f04ca020c2458d4881070994041835f1c9a07f2245c26506be082c6c3435f84ca122c0b8808320b20d7c6a4448b84ca020c0ec8d61042e39346a4436b84ca3984688435f84420daa041c2651876172c6c3808301ae2e62041c2650b96361c041806b0915020e132859506be164402385cb1b0e344428c8de1010609942e7435f84ca376413285910b96361c68885d5033601ac6f08573004612c46e781690fc2217487383c706bd175613285cb1b0e122e1058d4886bf0d7c24545cf878e0f942b990e71b9e21f402291788b97099461d859103b208746b0459184ca30ec1328bdf0b9609940fe819304ca16422e5c0d3173116961e390048b2b09946ec4591844635222bac75d1bd51466132868f1bd50c96265832489db099465c427d850a0a1c356827c890b099482e442b8cae180a214cba108362e921e2c3cd1af50dee1bd8e251c4619846cf438d8856103a1bfcb0706423d021bdd18d1b46197c3328da4860f31a4635865f18cd07e62aa85630c6e07e2124d15903b6092209ec031060e04f20e6c1cd04e50d8e5ce8df1079a37da1aacb3716aa2cd432f8b3886a3099465b413f85d204fc28f434183a63904841427b84f62612192c4c909260d8a18acc0b181e197c606405180a206d217bc2ef0ed90afe1328be085571c143ca427d858e096a13bc3311f961262114c1f3106a07f2107c57d0afe382a0fdc03700f907e60ad815f016104fe055813e8203004c080813c83af0aac1bf419d8e460a5209ec143027a42ac17441778ee63512096c6110c320722089c6e909da1c4a076c2ef0ec902760998c768073037c3dd886b10e500263c8884f0ef2458c276800911460afc089812d01da1b4401c830b05aa1de4276865080731b942ab872b06de3ba41618e6b0bf6026c04e82d502e21c4c05480ad0072065426640ed909e1de48b184ed00121b9486b81770ed6453404c80ed059e0d3a0bbc8a3057e195c32c830a813b06742ba409b835a08a2004c00911460afc3bc84ed025a14dc04d809d02ee0c5405881fd0d8a1b4419084e32456170421582f682ef0024096809d016207f404887790dca453428c872b03a503b628c850b057e044c3bc86e509da09f4389835106de16948ee409d8ef213b445186e5013a09dc389409d914616443bc82bf0136213c004812d0d8a0c9c2ab872b041e0dbc28682b7007207e204dc8a3057e1de409681ef013605dc0b7831481371de42768f988013228c089877909da026c00481fb0b95026e3bc84ed0dca371c45182bf0226435c3fc86c306a900263bc84ed0226228c004812d01da07cc04d809d0bee0e3204dc5f70ff21c8404d8f00813b04b407681f300121de427685370dca0afc0898713064a0274242842907ce17441bd409d857e0c9427686e50ef21c4c7228341013a075c28c40ed914604b4076827f237d03b607684ed0dca1de438981130a32165416140ed84ee228a004c77909da228c15f81ef001203b413b877903de13b445182bf001203b42f88113078a172e36787f8878b04b40f9838d84f207821a3c4e3062b17f42f880b085ff008c22042bfa40a057c0ad81130ef213b4096884f057e435c3fc817102660b5419642bf8ef2008409681d10f22481401380c911ce) (ReplayFast.packedGroup 6 0xeec235414d82de053403e85e50e2114861dd8464889714747d9416588ee059217dc4dd089504b6095812c827f03fc09f406580ca0bea1bfc613057d0c7e068831e86230e64290412582be0dfa015c6270249009601580248293052418844f180a6206a245c5e11f6d10ae395842a815702ac245420f8ae6083a080c01902011226374879c878f0f1c24443f7878e13c21d5c3c707550ec61e383b0875b0f1c1d6420387ee080a1f7c3ef04050fc61f88202874f0e9c101446d88da080a23ac47504050f8e1f1820287cb0f94101439f873e080a1d1c3a304050f761ee820287b70f6c10143d987b2080a2eec5e30405020604082028ba7174c10143a5874a080a1d0c3a1040513be2ee820287d30fa410143ed87da080a1f0c3e104050fae1f5820289cf139c10143bf877e080a1dec3bd040501f627782028083010403e431180460e641888e4508ba40147f2467b86d219d2329c65d0e9d193e44f866c851f0a3c1ac45e58bca080a185c6530c9e0c2c1c0447f88fe080a27dc6b11f8911e6161867a875f11e4101429d97ce2564622427d987e2f8c0698b9c84bb09f40698c4318363084620825d201509f65e38bcd17ca21fc12ed09f01dd036606c8c9c82e71bbc26a40d996f603645e1401f82e6013412e83af1ea63da427d872702063e9c00f827c84bb09740268f770ff61b5c7de429b853a0a6a12ec25d1eee404a1f9c3f304061fe45c647ad8f5a2dd2382c7030e09206e21a87fa8f472fa45b18bed0e1b0fcc3d1447388e6080a2e5cb6b0a6a2da2147c5cb051d1b3e6368b6f01ae2ff234bcb7d210a327a057c023015d16de1a3869686df142c32984c30fce05442db869286bb1c3436886cf0c9e0dba0e6c30b06ba073240bc123060920567398e0690230fcc911820286c70d8c2de476ba29a0d3c3b542018402080a407cb6b18920f3462a48038a3e078a3fccd91079a365a3f6c7ed051d1fde254874e8a433fb429081408e0b1c140db47ed8c42034c2f643f587ea080a0b9ce9d1eee05ca3f4c72d024622ca23dc47b040512e625c82028fcf0c84235427f8e221b4413f86b48fcb3ef43a747c98e861e5a3d8c58b05dd1ebe287838e84cb0fcc13282028f5b301c0698bbe8f571a2c0b44743816211343a185108f470f34101416588ba05bc0b247a180022d2416e82a08e333ddc10146b583fa42640f9407f80fe080a1cecae109f10e5e38c86b5028d0a1e37a82d502de0a1c358839d17060e5c2e2479d8592456a1ddc3bb0405071e1a081c722e51b6636c8ed904d2451c21c8acc8f373ca410144eb89d6080a3cacedd04050b468fa82d084df28b4066414384de050a13dc26f04f509de1378276855709bc155479384de48d2159c26f056505ae137816a89fb09bc27e414f84de053a3c8c26f16591e3e1378a9c893309bc24c478d84de3aa23c3c26f1e0d1e0e1378c8e8e7709bc39d478184de2a623bfc26f147d1dee1378abe8ef309bc561477584de275a3b8c26f14811dbe13789d88e9f09bc3ca474d84de2b2a3a5c26f13a91d2613789e08e7f09bc4ed473d84de26ba391c26f13811c561378a448e1f09bc521470b84de292237fc26f13091bf61378ac68b6f39342db46f983d611f401186ed9fda1bae059815184de05420dcc1b91c4105b60b682028dcf17343448b768b7b0fcc101458d9b3a16346fe45298a6a14a22c6c09918a10d9e793820286c310147fb8202866f0a3c5ce82db17210cae1188360859716f40c542b58b1a18da101c987066e06f40fa82b5059627a41b389ef23e2080a15ac2b512661b9c1958aac8dcf09bc16589e9056a24cc1b391f102d62aaa101c367059627a418489ed0952080c4f342cb801211f429289e2856b0cdc15a8525037a002423e89e2856b0cdc0de8367056a27b41658366866f261c1b383370dce27a40048eeb13d91b9e19b86e70dd622dc811851709522b3a375c6e706ce0cdc19d8b1b20422b4a373c367066e0cec58d86ec866f26c41b386eb130e45fc37342f58c1e018a168c33702360c2438e82d11c7a033c40182f510151bae4f786fd0df21baa37ec0090a4a075c4f146f9817a261a375c9e90dd621c48b489ef0ddb3cd44f646eb86ce08dc3ea87bf01b60284137836702a2261c4f790fb1de6270a373ca6513850d2e21d834a8d3b13242828b0916921a7459946e382de13d2316c1eb09ef05bc0fe444b8a361adc31641d78ee6075a1b3c26f13a50b2e7a689e90596261c19d84f7118a2792165ca310e5a1b941658777157a190c80489e4856b261c4f491f1056a3bac54d834d11620d9c22546e184de034445887948af702b42bd46df84de3eba36dc26f0f2a003a2e5c5350b95011e023804b03f91b5609191c08d9f0c2c38642cd82460b32240c721090116c62d889fa8d8f056c0af82568d8707bc3b2861105dd0d2e32c834a8d5f14340a0434f84de0d3a34ec09908c91a4e28780b28d1f0ff448d467b9cd605c233cc26d0c3d186e03185cf0cbe186a1efcbf718ae034c5d7426584ca0f7a33bc2651e5d0c461328310826b099409a41f984ca07e209ec265027904fe132813e8203099408040b784ca02da114c26504510d1e13283468c3f099430f456984ca15a2296c2650a59154e1328552889b0994226414984ca052222ec26508b91526132854880630994018449184ca)) (q (ReplayFast.packedGroup 6 0x2f042c5903b0fba1f1401a8411031500d60b78c71007a01841d58057092e03e462e40338d22337a00dccd716ee1c346674007808e2f0401a805918e2001c0ed8c9705ce0dcc27a82d91d621f741d9801b19ae198c66d82d906a23af479f401b86a206bc3cf8cae800f00d402c8c71008e2f0466c8ba9006a0164638804703fa02445bb8bc101a6302466c8579000e3bcc00290b719b6197c66b819518fa3de4144833f062d001e3ee83b3008e2f040488b7701a6302401a805903fa33641a882e50cc210fc00382eb0c1e015c18782d9216e45cc66d8cdf0a9e197c83e806119ae19042f28782800f011c17287df0f6a1f741d987d70fe21e6401a805918e207f40488b771782034c604809719b215e401e80a7003631f40038cd7035632bc0068ca701d600cc66d8f7904420a244318cc280670d44720914105b2182466140078fbe201c00d8c7d0f6a011c01a8059178231c401e80a7000e198421f82e50fae1e640488b7719b20d4432f80331e8a336c66f8ccf0f521d7466e8cc30e6e0d14528401b808e0b945e0809116ee034c6048071003502460488047043d024601a8cd900b2011c0fe81ad19ae337c32f8cdb18e22f045d487dd07660d4485b82d9061e1cdc66e82e50d261d7433c4059808e07540ef8c9706e633640d38828806b011c02c82e703aa011c02c82e703b6337c66c81bd178231c401e83510cfe336c2f5803519ba097c20882eb0f520b9201ac5790e6e43bc01a4059837a016411d8c9680b30164023816f045e06f40fe867319bd01660de822f008e0dcc070809119b6019c02c40e183be069c11e4059808e08bc1b981fd0e4a0c2c02c4091845e0dcc02482e4808f024402381d9192e03846618c97018e01c463e8cdf04161d7466d40e1818e01c41038c7c808f0244604815f20ce33640ec8c970a7e0824108820d008e077463e8cdb198631c40cb806b033603941a381a311ee00bc65382d9051203843eb421f98120b9c0ea8bc1010e31c401e81db19b215e40698e2f16ee1f7c3da80a708220bac4948cd70476064c0de8c7d0cbe087c1d44317869e330a185c2e706e6019c6388bc10b16013418581bd03d624a4030904d19ad0c2e026866319ae1c941f4405998e2337c66786830ce605a42bf8cd700b2336a17dc4eb0a710b2664482df194d0b0638b8004852f42dc231423d847a1a640de4287858207d617e800483d31ba430b833283af143409b416d87de007c1014147875e1e52082c32108c50316378856681671014290404f8ea202cc3fe4005800a273c3918147139604140de81f5009e2742002c0c5138a1c8c0a38005135a04140de88e106160e0424e9100818b03144e88105029903164c1814713961c8c8f889cf0e46051c00289ad0dd2272c08281bd11c21ddc18583810692440436286d1059203141ae871306de271a0a3c105037a149423e816d130504164c181470a4a04140b6c9c5026200244e7414793061c8c08289c503ae27444e5887310ca033c3a889cb0e4647c44e784a9139204144e2887310ce20cc00289ad0c1e145427f8501083a051c7ed86b102d9075e39189831396075c4e48e3310e21efc43280cf02a21d448da80b3822a028405941d78e32075c4c18103020a271477f89cf243e1b620ebc983139604144e28d5f10ce27247ed8fe906b603cc35881371e3e18140df921f1e6a273a09bc151071d04164c181d713a2008c0f48009139e0a1c1c88105145a271c09b89c90b8e0c5c7f641378a361adc26e849b109a033c7849148820b0a1c39181e91306075c4e88009139e008c32e88e10c0a113c1fc904f08660bbc09b89c7020a272428d86b705f621343f180cf11861ce42808750820b123c2e3914509ca041417486cb0c2e0f0c3f34137850e10cc30283910e4607a44c181d713a2002411b89cf004602fc14b89c9228a0e7c3588136852f146c35b82fb109a1f8c14b900e850f07a44c181d713a200244e78023224a27241438605062e10f417d8677080a213407989c706f23c9218bc72303d2260c0048237139e0ebc23785bf1c12271a143c023145a02bc2208443138e03cc1fd83af017e3bf47898f6c83d31c8c4e5898303ae27448f889cf095227247198865019e05443a881150955075e011839903ae272c2968481139e024c20f863901e6128c24889c883af149400481d703d109d61e683f482cb07ac0de41598b1e0ec20a6c1f5037900164e58513000a273c027d1f11305001628988e311be272c28b84a913921364719886710d6172478286e5091606f411b82d502de0c8c00289c5072e013c307814d0cde1ac4136859706b6051c14385711ed5001614481590a2612a44e482d5139638cc43385c90a2e13640b78323062e122c0de82370dca21ac78288710f7e238447188df0822059407980050fb63d6c34f86ad0d721cdc13a85190cde19ac03e851f0b72190c1ca83cd01ba037c05a8087014e30ac3d989c70c8a21da245c4a90eee27244e5823b1ee21784245816f0d6201f42db835b03d63f6a289c9d103ea272c0de8f35139e0ce458d44918fb63d6c3588391092105664c18159139621bc4e7416b804601820acc4a90e4e27244e5851302d6056419d898282d70ae44e584d90a260aec71988670b9215dc0de816b139d1c9e4e489cb0672229a36bc23b0379184e1de83ee8bc7) (q (ReplayFast.packedGroup 6 0x5da0facc1f170a034c5e5408d8aa60dfc06982d280a3162c0fa84f102060144046858b09e2065c23a84330f821d1c3fb41f58866054409ac35b05c90236219808d1d3e469c0a7408d832e014423a84330b160f641f0808d026a3bbc31b41358be2463a07ec4bf16fe034c609408d811a07b40cb81db091e0f94007843307c60f641f0816f196603f40db86eb02420a94091811f018e07d430b86ab0536096a07ec07102ba054409e408d832e0e9c247805108ea10cc2c583e307ca0f840b7808d026a11540da84db023e03f43cb875f0e8a39c209ac48f0c1604ac7778796811b065c02884750866162c1f2816f027213d415886b480a3065c1f28433090e1a3434483e302de0f5c0468051026902360b7819707ca0f8c21984870d1a1a241eb808d019601c40da43d782a2182a06bcc0f16f6035c64e43d399262dd406b8c06875702c474f81f2870b37fc701865f1c0102562c5809486e305bc011843302e105ee247907d02f5065e080819706e20e141d583d302460ee60818136875705bc1de83ab077207f21e9c385032e05bc1e9816b0a9e0ee427143d3870a0dc40cb816f03fa04d42c5842f0d120184026917302710ea609186ea870b08ec0cb4371832e05bc11d84f2854b143c091878c832f04041bb8433032e0544246428395e62bb40698afe832f05bc0118171032e015c19b854f048b074c0a88030832f008c0a7410182de065c2c5843302d601841d580150032015c2728101044e18c429a9057026a022c0f78ed50f1a1da20f7c3850cb219ea0cbc1ef0b1e16940b5822703de16942c7816b05ca14d40a081210c6205ec0b78171122a09dc3c681d30aae0914009804d018e065a122c58f0762018423e81bd0da61fd47008dfb0cbe2c5a0b5c05302d507be0b79145077a05c40f780310c7e11c40e9854f076107be29a816f228a0ef40b881ef0246071439684b307620eb42a6842708fa11bc32d824483df14d47f2853102e20f4c23e846f04de06f418f801d002a0ec42a6858500521e2c71681ef1d0e0dc416386f11aa60a0c1528e9886e3186c1a78499188a0ea42b2431f82be390418f81d3069e153c1b843d3875a0eac00a90ea877b014c01183ac87531cdc70041598da6056206cc5d301b10e5e32f8618849f093c0de43958aca302c607885f18190e2e373873701ae303204fc2e9013d0e061a783e70666031437982ed1d0d0de63be81bc86e70f4c25683d6869b0d34002436f8d2a06f21b2d10900090d762ba85bc859b0b34002435b8206469a1a8c47f03790d26024859885930b240074345804618da19fc1c300090b2614e82db18662f6c0698b9283eb0b240fa433782060ec218bc3370fda09f416e845e86270b542f281b686171b043a742978c020a5a179c74f00fa1d4a175c5511a3d0b26164864c85cf35c43d38cfe857b15cc0c5429582c2057c3138005057a0a54164c2dd05b6356214ac16102be189c002864d0579097e19385d307ee41d212cc06f018d08f627584e5076108866278c4b0cbe313210fc3bd0ba60fd2108c67d08b60f1a106c1d903ca095a105c473000d082683481bc840f01243924205900a0d5a0eac0050fda2e4457582df0a2218045c441a78ee622ea0d1c48303460c243258a048347192c3ba419b8a120d3c17d84eb025205bc163838b065a0a9c15183bf036e0ba41ed805a832f09dc3c6829c82db08ec161825905e5039661f8d65042a3532070c3b101b30ef4101409185b213d2019c16f03e500ae0b7878503e6025c74b878503e6001c0da836501b200ac63c859f18da177c0fe8685037a06c415c85b50c0a00cc337889f10323c643eb87dd0f320ecc87491510d6613d2019c16f00661e140b7905903e500ce5b8802b800e07f40da86850065007e26384d107dd006e3d38c76800f001c644835100b200ac64b83a9003e001c644821718fa06540c9801a805700ac019c235037900ae0b78007191208ec64b80b119be19cc1028cda803f05bc003801f00560384019809081c302c421c81f2812306f4003816f0056104400f85b518e2322411781ad032a2ddc63e8037042a39843ef82170f6a03d406d87bf0c9d00ae0b78007005602c400f8c89032a31f41098217075100ae00f858502de001c015868703e6014c03085dc8057007c4948b770b0a001c0b78c7119120d4401581ed178202240ca8f1918fa1f5c3ee82171d260ecc66d803505ba3cfa015c01f12522ddc2c2800702de31c41a881f31e32014c74f87dd1f42018424b864107661fcc2e98cdf0e9e1ccc3a3830f19ba0b242be86bf02c21a7c14a401f800e05bc6388cd70ae600ac64b80b103e63a7c2c5843900a60184850816719be336c3ee86731daa1fcc00f90bd01c100ae0b78007012205c42c5802b04d241f417240e199be139c24b816f18e2335c2b9873308761d1c0b68cdd077a1afc34f8272806b070418785e90e6618da015c09102de001c0b88cd7047606f401a8b0904ae0e8c1b38cdf0e9e01f437280e100561d5c733848d000e0d4400282c902c20ba2015c00719120d44661802b05ba0012070c3bf06ae080a048c23b03da33640de8cd70cbe336c79f800719120d4402cc33105ba011e32a8004806b05bc638857306a216fc01a805303da33640118061075a163c24b8cdd0e6e0c4c7624035800e05bc6388c8902e2) (ReplayFast.packedGroup 6 0xb1c0db40978b22034c15f4065870a391c6a9849880b303347148c59013a183c2b24003802a031404180c500b2065c1f080150a7600c4239847f075e0f8c1ec816f012e02c4014806502e213c42478002816306f405880e38aca02f40924097812e06f2062c19707c2005429d803108fe11cc1d783d907ca05bc85680e320ae03140f983ab091e03bc287812f1ce21d1c04a81f9027a044413b8134822304447b94135819a0d3c1e941258efe24343b840ef891e1d0c54940c5832e00541d780ee80b3065c1f080150a7600c4239847f075e0f940b78059215a038c06280ef83da04d2071c1230c7e3a7c2479109152503162c581bd046e001482b81f30756123c3e4812f019a39c40718747061215946014059832e0f8400a853b006211fc0de8473075e0f8c0b78059012f113412581fd068e00a409187550ebe13c202cc19707c2005429d847f08e60ebc1f183e5012e132c24785070a120b142788f2306361554014824700b102de18482f480b311c401881bd019a016426680b103221594138860f030d025e0cb801508fe0f8429d81bd08e60ebc1f183d902de016400180b1012e02dc04185650612183c0028ce90c7e086c0ec8c8a816f020c2b283090c1e00146748cc70b82087464540b1819a0c52001c53b00621ffc46c840f0eba01943ac875502e2135428880030daa0a1a02cc0cd037a027418a85d50eba019460380591801027605e8a4c812f13b41cb8062802b027404b816f032e0f841f283e3002a054416381032286454c13187af069e126414381d9036a34ec1e9409d832e00541cf83e502de0f8c0dd823b090e394c0db8097074e0e9424783d907c20274286811f025e0ba426d87c100ea135435287e6813b0ee400a4097802a01460a88268802b00540288fbd02a2027404b84f100460054028819707c60f941f0816f0162173405b8ce519d631d443f87e110ba08fc677867d21261d743ac87e518221a5c66586f50e2208640ec819101de34fa05bc19707c20f941f18051002a025c2788151013a02c405b81bd08ea1a5406680e30e6e0e2c64d40b7832e0f840288015012e13c40a880b7013902c60a880b108ea19f40668394816f1974058c7e50dca091a04ec09709e215ac2a780a9002a01440cb83d907c205bc04e8ced18ee2c34679824102ce1cdc3ee83b3061e0b640e98c8d05ba3334153834e813b025c278856b002a065c1f1816f013a02c46974097812e0ea40b780510a9e09140b84097812e41f40a74097832e014400a817707c60f941f0846d090203340e7800f011a15940a88c12802b163c2788097018a005204bc58f09e2053c0b780510b1e13c40b881c5038617fc2fe8277032e0f943d4846d0dd6033409487ac802b05bc028858f09e205c40bb81250ab21a9c35280970386074c00a81210ff62bbc3b640978d521a94353858f02ee05bc02884f1032e0f641f283e10c3e025c05b84d4824b05bc028858f09e205c40af819707c60f94139825b02be0bbc09281d302421baa092c4851ff2098c09281b684b7163c0bb816f00a213c40b8819707b20f941f081c3012e05cc17880b7816e054477941c38b1e13c40b780970eb6065c1f183d907ca0f841a780c501af0a7c26a82ad036d031628486ea812f05bc028817102be163c0cb83e307b20f941f083a90c020c7c00a809705060e0205bc1710386057c3a782ab0e0a01d428f8318813b0274028819707c60f941f0816f016e03147de81bd04b600141a78abb0fca1b6c68580d705be33fa12dc1bd05b21cb440b80d70fca1d7437a825b02a231ca12dc56d0cbe34cc68486150e6e1a8c35d40d79a62197c3328d351a0a3ba412d40c5816e0274028819707c60f941f0816f018a121406b425b83b207d206bc00501ae126455d87e50db60b6c68540d7837a347c3038d1b1702341c3f2865f0cca0b7c37a86e51a3a340467c87111dd207640c8825c818b01447de40b78ae602c6058819707c60f641f283e102de0314066845501ae13c405481d90a9e031c038806f036e0a1405b82c7069d02de09180b71091035e0cb80cd08da01440b78171012e031c00987fb0a9e0ea40e940c5813a01440cb83e307b20f941f080c5090e0e8c21a8371039e096c16482d901ad073e7da87e481af057c1a7833305d21baa062c09d016201440cb83d907ca0f840b780d7039e014c27880a903b21554142834f06660312142c151050d073e002846d07c60f641f283e102e218042358e41002a1fec0e782c90fca1d6412341cf8f0e0d3c3ae81cf05062d4414f84d281af02740588051032e0f941f0816f05b2048c06b817102be071412d87e50dca0a3212dc00f011a1a2c0b340d7832e0f640ec8305039e0bf2058c09d00a2065c1f183d907ca05bc27980b103fa121c27880a90a9e074c14281231ec606f409980d708aa116c063835506f601bc17940d7837a182c242875d04950276028819707c60f940b7847502ee03342a7856b0b1e0a1412d80d705361a5404e81f4853707f409986ce81af0a1414d80d70d021a540b387e102a2217411f8cf08537035c34a83df026633b206bc65d03fa04cc30586970cfa3b143f0885d0b86165c06b425b84b607f4271813305b2038c34b86cf1d8a1f741d9830f0e6e338212dc65d0d021a5469785cf210e388c5d68e851c4905de028816f09e2))))) (q (q (q (ReplayFast.packedGroup 6 0xc04780af001e11bc0b78031019a01440fe8ffd1df205c417f85050d9a0b640fa83df11ee1f741d9830f011a09b413c83af176e203c01e81950019023e007846f02de00c40668003082207d409c805103b6025c0028081176e31240478c28812f00c4007846f019a0a0c3f44031801e11bc00185350a5e12ac31c80310a120fe422780970192201407b4097801e14d431f8005000618e4302847d037a11bc1d7878506b208bc04b8a0506121dd204bc64b22f6220a040c56506121e3a006c00f08de03340b7841103ea0f7c71c87d70fbe1e643f887b51cbe30dc5db8c25186600340534051812e0a3a016c1e1086d003e0b78151010205c422783f9029e003c01684ab00a20fac02482ef0b310146016846d00a203345b78bfd01a62ee2040c15100b7000c04040518006054431c863f0062415c0b1843700a2054431f8005000618e422783f90d2612ac04f814f001e00b4236847b08221e9c02d879305de0c2c03e84790692087a028c151006218fc0b1802d08da03341a78051077e01fc199409f80060e640b340818c7218fc018905680b737d431182dd1ae10146007802d0006147c401808100b5003e016847b037a11b40018411004205842ae815d004e056c0af810f02e2014400781a909f20cb416180cb0d6203cc0e88005013e1e9c07e864b12ca1f6c4b340fd9ade36cc16f861c813f10c41288d0905be33f2007c15b02be1b1c0878161005a000c208809f001e0b9c0e880050c760b7c3d38db4813f056c0ae83130f2500b60a8802c80e32bcc57f80d5167500b6038807b000605b41e384050882113c1fc83990c0a06f4255863f05ca00c4024872500420f0c033806b08d6190c04f874f05de1d7432c82d5005a16641a084990e0e05bc79c822f0cd622743de80dd190e085463d409f80e20b94024872500ce476c038816d078e10140018441037a10440f381db035a01d66738c77191a0b2c5e24071800605b41e38405088218140a8809f00e203f43c2407182da027c0a8863f095600c43498003078e1014220845b0056076c15980c700e201d204fc1510956142401886930c7e000c0b683c7080a11041cc874f013e084422c830b0dc6079c1a780c702fe0b3c0f48707036d027e0b68003078e101422083990e9e054431f82e50d26027c3d6830b08ae126419982cf073a04fa04fc00302da0f1c202844102a21e140ed83990e9e18fc255811f0eba30ac7eb8471013e1344244834e82db000c0f5816782a218e20a1cd71078a2e2a09ec4ed0bbe198c30c41359b2a2e3c1e68d9e80eb0a9403a412f824608a2096c1c5000904ae2d082c2822700a446c85a1056e0b0c0c441118a0a10f2077c25f04e503662d087550ec20a5417640d780ae0cda02ac00300aa02d42dd8e5e80ab06f402a8023000603bc08880d71f0a06340a483b1019a013402b862116d2089c06c411180420574013815f018e309c6278217184503be2c5858504de088206bc00301c601cc06b853308e208f2039c5bb1da6132403983c1018e09cc394851881c7008c227819881af008c0668003037a0154310816f01ae013402b8b6903c2089c12b80d98346001206bc0cd037a188457d83b106220bbc0438b69034602ae8468004810f0d5c3924055804606f4208800306ce0d84066805502fa021c6168c4f0b96198c1f48c4a810f000c066817d02de08d45c68bd71a060fa4043803d0306365a04ecb3315f60354578405580060d84066839f02de02ac02a8257013a002427482c703a20d3a04ec16f004601540b8844f085a000c1b080cd0156051c1d084eb0746027406c836d0926484c091819a813b13ac0d48193035a01fc1ee832501dd01561d180230006057c0ed843f0812015403f880280ab008c0018361019a02ac0ed843f0c020bc4204815f09d60e8c4018003019a0efc10181950356015472f8b6880ab0334001816f090602742cf8223183a01542128c4c81570e8427583a30046000c055815f03b610fc5338fed0c02101c357830101d60e0c03f825501b209ca055c3a109d60e8c011800302de05c4055842d089e035c0d4819300fe0f7407180050f4203bc0b082af02860392077c09f05de078c012863c81c7089c313851e81af036418b80050c4e0b8c2a440c582a2001a058c48308be085c04ecc2301a62f3a04ac69b049d01de089838880eb380c6a782171ad501962c5848f1d3e05ea02ccf330e4203b403b878c808301d415485828007065c00a847f037a11cc1f183e5000614d406680950082123c5ae828316ae13c432f802916bd0106032819707c60f641f283e102de01041a7878701ad010600a816f032e0f941f183af08fe11cc001853500ca025404181bd0b8207443968171102e07fc0998059060e094c2bd805d0082197c6978fb9175901067118baf1a6215cc020409580ca065c00a84730006033429a847f075e0f641f283e102de02740588139012a0ac41a787870e420a7c0b68764812b162c04a82a50f2d01960cb801508e6000c066853508fe0ebc1f183e507c205bc032858b013a02c414e8139018a12643788ed72329031612481230e6102c674f8133025604b47388745152502762478e9f0505019603284cb0a0e1d9a032c083052a03340de80650052031400280b1188a02742b280b701c50316091865081630acc24c82ed0b5a) (ReplayFast.packedGroup 6 0x13451683f9047a01b429b80c7004e04843aa83210926399a01ec659004628b401e81db00ee012c0234077801a1d7429e8537013227f2025c023145a00f40ed804b00df0d0c0ff404b801a008c0b7801304fa012c23084eb0405012e0118013001a10446fb8be31aca0b2c68b403d804605bc51683f9021e0db41768493025e3bea01dc00d0189004e01d8013004606ac27b403b807a004c106816500761c240d581af0ca61604006802301c6015408782ef1ede10f433b81110cc2147c0ac861702fa08d45c6403d8026059401d81a503561d54011810f03e6099c74381bb016100ee0b28581002600ec2d080230356043c13382ed034a07cc0cc80b0807705942c08013041a00ec2b182410356043a01dc1650b020834006803b0a16143c39584ab048210f402a81508077160422780ec806301d400c81cf0d85004e01d81ad0046003401887ed019a004c2e985e5014d00c6011803d007600c4006807701b23cdc0ed80130b761d7418b4013801a008c79b8581080a10f402580e301ae142409080c70026008403783c305de01cc2d0818881af00340118f370b02101421e80d708b90366018804b0046044c106800d010203340d18b6880ef179403b40a7807a0834025865309d6008c006840506c202cc79b843d0eb21d541cf83a309d2099c06c4077807a0834025865309d60034011803100ee10141b080b3077608ec21e87590eba1d541cf83a30f423bec27480a680ef00f4106804b0ca613ac011803b001a044c02a8f6f00ee19dc1f89125096603ec1df84e9005d03660cd80a78c2e0ba2028c0490ced00f6018800d02de34b4208802301c62fcc01e8eb10fbe1ed407a80a71af2021402d403b809600ec06c815d001a14dc261814722c6008c27b8581046e168476980510525057606c803b001a008c087829300ce05442b440d9807600340118bf31b3a003414c403b804600cc011810f049616040258031001a077c0ae843d0076015413380d903e900ee0b1824b009600c410686530e06008c00681f702fa003401d4163801a008c0ae843d0722092c302804b0b6a083403d83e91d660dcc41588970cce190c02a84a90ca50576065803082b314cc3838652809700c40ac800d009605bc0118171019610fa0acc023037900c601880ef801a087a058c5a1001a008c0718019022610140e7816280ef00342868a7b03da10f2018c023048606c40ed816f01de05dc00c800d00ee059c018801d013206540ac843d080a02c20acc581089e10b40ac855902b90566227832680ef05dc07e844f001a1f0c03b8057064e13e40a8870302b2051a0d8c24302de03bc087844f0b0217440e640ef82ee0064121800d049a10f43e1840501de076c0ca8031003a0264058c00d035a044c058800a81df003412687c302ce044407e81770486113c2c08253046e15642d185a70362012404384c7015603bc29982351b39094e11a8251801a104468187a71b21093607e8243089e1604106842d01ae0e7c27480190ba60572121c00d088605bc0b88f3704860154002420d8732020c0068399049a0834376424f89d60fba126c3990497008c27b400d80460032124c5e5077e0fd2121c65d048504ae32e812a837b18b40de42478cba11e2089c65d0225015632e8054800b0ea400242458cba424a120c65d0689075616c81d4847f19741bb408b8cba022a11dc2d9052d08e632e8486806b197401a42378cba1fd20e6c1cd000908a640b8004844f197413f41c785b2071a110c65d0fc9087e37c81bc8433197415a42118dc20012107c1bd118a00120c2c2d9030907fe16c827a83f30b6413b41f585b208a20f5c24d000900a632e802883d319743ff41e38a9200120e9c65d058507462818004839f074400241c58cba3d1a0e1cabd037906ee16c823883371974577419985b220d20cbc65d152506462e08004831b06f47a68004831718fc00241898cba0c320c3c2d90f19060e16c878682ff19743cb417ba45600120bcc65d243905de246800482db453400241678c6a00120b1cf57000905761978004829f204c0024149837a47cc002413f8e76001209cc65d0f11048e32e907681fb089c00240f78cba4652068c65d209d032e16c86008193001432e87308187197474a40af9d1e001204fcef30009026e5328004812f100c002408f81a20012046ce47000901de397800480eb1cb400240718eee06f2034c65d0cb5016e16c81d280971a1c0de403186060012016c3010009007618280048033048c002401785e20012007c2d9069d0036001800f075e003400c801d002e113c20382fe803b003c1d7846f001a014423e81bd00060fe40bc80290c7207f429a81ad1cbe315c62a865f18b1006601080190e49005e00783af001a11f40de808d003a067c0d680170a62016c2088074802f0034007801d035206b40cf808d006200b400b8049113611dc03b80c2805b003c1d7800d003a06b40cf808d0062000c2088725005a076c177809b010e01a424980010dba2c44579820f031500b6006800f075e000c17f850500950076046800f075e11bc006805100e200b4025800d001e0ebc392801d0a6218fc0b7823880970bbc043402d8092012c016408d801a003c29a852f05de12ac1a482e480a3019c79e8724801b0034018c00f000605241cc85350c710036007846f1cbe)) (q (ReplayFast.packedGroup 6 0x35c439886b1e0a01c432188670b9220cc28e90d90846151405a83fb0bc5023628e90cb10d63c1443388230e66018401e81010c861bfc07a808f011a0cc45808172835f035c2d4405780ae06ba0e2c4a5223a06d427341c38252058a0d3c3bb08e6093a019c1b5000600ca061c5890186123c0b140a7836a029a09ec58901a904ae1cd86b70b8902c62c580d4814f06cc00183bb040102761dd81b2812b19d433d860500a7190c0384031825600c4029833903320202029cf3500a500c6018812b013a025479a80b0812b3bac04a403180a204ac00480311dd6029a018c009027a020c3b983d5021a012c7fa8030827b0aec04040318c0a012c018864300e22004449412b80a604ac03b80b300a2012c3788083015e069c302864312421f2c038412b80ee014c04d80511e6a423c0404025827a0092032c12b0049002e0058064824b00940058124816f02dc01241bd8016091401241bba09200920dbd207004906d6005823f0049022e012800b011506ce012800b047100d60058035004906c63478024835f002c1d641a58016455a0d1c0250016089a0cdc2210049066658d8024832f009400582188323074c012418d801618ba0c4c1c50049061e11280248307166c01240c1818200920c0c00b163d05fe00584fc82fb002c3c8802482f30094005819682ef0a2c01241738ce200920b3c00b032105968b0802482c70094005817e82bb002c0bc802482b3002c905414da36a009209cc025001604e2091c0250016048a0a4c4130049051e4858024827f12bc01240f7804a002c07b412f801632a2068c0d10049032600580c90049030e00580c300490486486802482272d640124111a2ea0092081c00b225504067ac802481eb38ec01240f3804a002c86d40ef80161c02075cb870049039600587a881c7192401240e18c8e009206cc60d0049035e307802481ab002c75b80248167002c4fa40b180162b5a053c00b15b502760058ad8812b002c5274081801627e203bc00b136501a6034802480e719a401240718cd60092036c5bf00490186329802480ab002c3a54053801627ea028c00b131101363368024809708cc012403d846a009201dc66f004900ce27384a6805b13245768b4d04ea2d5a015c14100921c9403582d50055005603e807f077e092400a8202805705bc0d94025801600b40a6802502a200cc01586ff0e9621cc0038865019e3c4439e818d027d00ae0058033005a05340128151005626244398231000e21c440c803b041e08444c9832b130100ee0128151019a397c601836f182500ae019802502a200ec19e80bd000e232c1b780bb0ffa01ec050802a807708c436b8ca08067002c0168075004a05444c78b1f00e2070c05e87d2805b0534012802d131e1cfc8bf8a12805b00b437f90390e9100b6016887310ca033c0198921132900ce7bd8872805b002c3a589fb09ae2622012c02506f2082406680a6804b08242928025005a262c0988009140500b60058025041227c2012c00b005a262401683510012264c0a6899507a226340818024805b0d441db802d0a4a02fc019882f0262212c3ea90fb1f9a00240a489bc8067002c0168351001205341bc80230b6226cc8bf808e805b002c292800909f900a607980a101f9009e1368228804b139408084a68047002c1db81810676043425b89f8803f002c02983ad00c2163c8fc401d82621c2a006c00d0e29004e3b880930ef10036005877b02621bf2005c0ef001a008c00e803b00aa110c00981db02de10f43308677004e0334005804907f2044407182350052094429982050e49004e011801f002600ca00fc023001a007401d8055087a198433b8027019a002c024844307f23dbc08887c301c608a40b380eb005e00c429982048027007401380cd001a008c01d80550016064c0d4843d0cc219dc024844307f23dbc08887c301c6004c0fc802d007a060c0c38533040a021c00f8024807b0034072402d801a003c0724025804a456c01740298046004c0068411012a18ac5f98e1702de076c69682bd1af1009e00680e3003a008c2dd8ed31e6e0f0c1fc80c7004e01ca00ec03b007a00a4036804d00a201dc005823d009600742d29142803b00f40068051005201b4026800b047a14dc3aa875d004605bc12385ad0aae012c0098e71010208bc00e81b702e23fb421f8263019600b2040c02303c207ca03bc051009a004c00685bd073e012a028c04d00da00f4011800b02de015c123804d02de004c2ab85ad00a2007411781b4803b01340368023001a00740be8b8c80a3008c0f08170803b008c036800d009a1fb401e820d03b603f418b80810eba3142005c0230026003422187c3087a20443d1850d01aa034c0ea83f30016076c00e404d8046003403b804d00a101de01e80230026003403b848f1f0a19042728759013a0e7c221861303a501de006801300ee00f4011844303a616ac12781e90052113c177843d0a1a044403684ab013a029e72f8c50813b14cc0434077807a00a40f48023001a05bc11e83b1048e14dc1ee85570eaa01dc04e8173040a0ca489e8374813b125403f802e80ef01b4011800d081210fc28c850910b2076c04e406d807a0332025c03d0052008c0b782470026003411e80e0807b00f4025800d0046101421e804d00da1c94059404b801a008c202843d007a) (ReplayFast.packedGroup 6 0x3428e80d7005a14d46918beb003e35c2016c0050022012c28e80d717d235b4690801f81463ac43eb8e9303820ffc2f7802d0839002e399816f000600c40208019003e018c034858b0016058a034c0170371018e002801100620e4402580d7014207b40ec8421004e015e41f88330f7e015644a80db043a040200fc0050022003402080030096035c35880e501fa028400f849f08961ee406f80db00be3ee2020c00500220c2438e833502ed00c600680030c820bec1de805705c9005e0028011001a14d4299805501ae2d3c0208063016e07f40b8815f067e00c46e083531bf2059c04c80170bb20a04069842901fe147c07d83570ec611a2018c01101ae06ac0d480311c2501560028011016e05bc0b8815f067e03f405580ff0a3e015c0d2807f077e0142020c011001a035c5f7853517ed00b64198895020100a6008800d01ae34c429a8d26804f004400680d71afa14d46ba4025800a004400680b701ae053c63285350979005600880d7106617241be80291d95004e006873301aa006430884cb0246158c2fb82cd03da079c07e818b002609b429a81a903d61daa009c003001a17d42f9861108a20b1429a802c801b004406b800d00c61ccc009815d0bee1604079803d002a17e40ca82d68027004401e801501ae0034031835f0bf2076c00982650326176c16b836b0eba084c30140138022001400680d700c600f404683910b1606bc5458012802b001400880d7001a018c399801501aa17d40798077036611ac05a808d036a01f40258025014e01ec16a87c70d6203744648164804b00440da85e50119005600880d7001a018c2c08589011a06d403e8fb4801b004404682d5002200140468151000e06d40258309001a005458286e500aa01d4002804b06121ccc01280a920ce09641148c811806010410a8c78804b01f417285e5034500560f6818a801b0044002808d0612003403a8151004a004404686e501ae001c6638b0b00ee06d40d9875d069a01542f2801501d2075c17291b708d5009600880050612035c198835303c6009416a8cb0804b0014399813905aa18a2006c15100220014184808d0dca05b4321817b0662035c399804b0202227c40c8025001a33b2012c00500963cc2006ccab01e5001600680090e7e00444398865019e001449086fe803b21cc00840138dca3c0407b4005800a0034004873e800b14940a88013003a0094002815d001a009c03a85250316419c114800704c206d403e87c6800b007403a812d04520984009801d00ea00642fa8025001a1b94013852508a21c440028133000e06d42f240058a4a0012013c075027a04b401340259e6a003200ec00d1e6a004c03a8019004a17d43af801d02810096009800d02ea035200ec0110a2a009429388671066004c30280a106fa0072012c013004a0574006807d0dca04f47c74025802201a403a8013025a08a400685f1058201f4091887310ca033c0458025045e0b5479c826b0f8d022e3c08f110e15009629280130be201a403a80190bea1d7c0a88011002614941728007014207b40d9801d01ea0092034c5e50019004e36f818b00321b7c1c7801100ea028436f80130a2a21cc433887110661efc0a6801101421c2c0be81bb16160fec86e40318b6a00c202cc01120963662018c8150b790076008887310e21efc0a6870e80270744006c0110dfe156c006817f09c2024c86288710f7e007404f80a10299003600e80130062020c006403180d2156c01886fe802701a42ad86ff0062004400e801301421814034800d1f8a1dcc3588e4f00b2433c3b74059802201a400980a10c0a00740068fc50d62393c1ea816b026644dc3b740138022156c37f8013243e0b92009c0690ab61bfc00980318126149401840138c0a156c034806d003a004c006877300b2175c26f90cf0c861964007808b00e608bc087819c8117004444a81bf0edd016600e86ff00d20f5400687731f8a10ec302855b00da004c045822f00b2190c0398a831125022e093867b0d920c82034c01d0ab61bfc847806881030424143842b04da04dc172811f015a0612034c013001a01963b984b8803b00442ad86ff14fe00440468748802700740928011003a035c00985250262051c3bc401d802201940098525003a1d32032c01301061dcc39083d50876016403486ef00ca1dd400883fd0dfe02fc7cb810d0e7901960088013011e1dcc04183d50876016403485ad0b561bbc03286430c0a1c847e280810a6e000c04583f500f61dd43c780c11e2a044204ec01107fa046c0a284bb2355020600984c109ca13ac0e48081028204543ba8011063a1f64387408f80263b1c258808b09d5020613682790969004e0068011002621cc4328f090361004e0d98013000d01de0da809c80ab06d43cd81b280a3080c00183f4806306d4003401180aa0044018401b8c8604fa008c01102a2002404080510036015404d8eeb00ed006e028917f00a9004600d80b30012004200dc01b0dea015402882d12042026c03b401180aa0144008808080371ccc2928061000e06d40018cd502de006a046c181011e02347968872811f02343998061039a023c06b87330032487c0e7800719da000c3b780c30389073e28e90cb10ce035c3a041cd839a023e046873300c2073c04789bc839f147445b41cda3e20236046899281eb))) (q (q (ReplayFast.packedGroup 6 0x42c3d287eb038217a42f781971b3603bc1b2401380220014025805903be35446c8841b0f763c1409d807b07e616d40c78073042e350a007c005002202f419e80070096046c4908e8b0fa202843dd8f05027601ec00783f30122364402c85b5031e077c20d80731a86085c6a8400f80220014025809906c637c42da841b0075003600280110016012c19e869d017a001c2918621188e2be461f8013183a05a43eb87dd0f321f14006811b1242003c74587cd0252106420a80151062032c1708c26802700140258c2d0342067c408400b800a05bc19e80070016046c4908e8b0fa2028478280130122026400b8019003e05c411d84cf038d007e301860503b6162c6b282df1b5a058400f855f0876041426780f6803f0014025805305ed0066390872b045602c40b840178a16103420580cb01de031c0b8876d00421ec2009c005017a002c49087d10f7604ec08d8e8b014205bc025833d0d3a001c61f8c1d1e321f5c3ee87990f8a004c0078129002a032c0b880d11f8a1baa00ac2f908cd003e0028011067a02f461f800f051224843e887bb02761fbc3e7882b02363a2c05280a10d5e2fec290846708ca190c1da80f9045a48c42234013800a004405e816f183a24843e887bb02763c643ee87c50f9a172408d8e8b014a028435880e50d5e2fec290856f01f100360028001009630b460e8621001a0c3c0d688090e3e312a005c01100020014003833d017a012c34e800b02a2149400484a1026245b450c400d8002188460e8b69061e00dc0e5400b800a012c2c6807500321d740818c3e80030014008873301ae012c00080410032002c0018d9916660322005c011000a010400c800d0002012c06b8733001636645998d9d1b2218440ae813d07e6447403d8013034e0e4c0db801f067a061c6c589b70eba0b02009c011000a0004005804b0e66035c6cc804100322ccc308815d07e6048c0668191185a366c6b3809b2321002e0088121001603344c5800500020034294899c80170044002804100320034000804b01ae1ccc239800b0a6214d470d81791b2a2cec1c9861102ba367c09a806d003e267456f802b1415002e008800500820064000804b01ae1ccc0c58c9b160a419c308815d0b0e32840238041029e062c0008adf040e01ac5ff40018022004c06b800103da0794005800d0242005c01680290266005489b909d14a611cc7034017800a004400081ed016e0064006801303b2028406b820b000e322c25f8b0b019a303410e815919d100560028011000207640f680a10016012c06b802702660094358844b0f720152009c011000207b4050800b01ae004c0998015151a009200ac001002604cc006800b226e2634008800d001600040098133226e149400a4013801a002c8928011001600040f680d719a60e4c00685250026005609880091415004e008800b000207b406b8cd307262632000c011000a0034009804101ae0004005804b0a4a002400b803b112a00c400a8035026244945054035808202ac4c6403180220034090800b09d600b44c581a708e60eec0d683f0802f004400680130002048400585b5002e00b40d3898a805b0044002800d01ae02f419e85d9013203342398df8802f0044002800d01ae004c000806d003e02f419e85d9013205bc00b8e00803f00340048992802701040c5400183ce076c0058041003e004c018803502d200042c4802c806b01040f381db19f634b40238d290436087468b8099183900b60ed81e70016007c009804100621f5c74980010ad61604022805719f634ac5e48d25038200fc016400180221f741d987d71d260064399816300022bc40518034808b001400581db03ce007c2bf87e110ba004c020800d01fa00c42c08057008a0d746bc8d771ae601240d481930a66356c69e83530dee16746b285c50eb6000404340458fae3a4c02281c080af004404280a301721e8c1e78bb4808b001400880450afe012c28e80d70a86151c38d85ef02022254411873900c6385c70a80478eba011a018c011008203f439985e70bda0a842ed81690afe011405181c30fae16042c48e93071a18940e0802d8a86151c03140138016076c0f3801f001a010407e802d008a15fc29a873302d21f5c0098e930b660afc2fd8089038607042c085890a86151c2e780630b2900b60068535008200640f3873302462c440168d350312114c03a8560805b079c0ed8cff0c8608741758099183d004e008800d0a6a002c0ed81e7003e01043eb8e93002610041ff841503822f52009c0050022003429a800b03b6079c00f804101fa012c28e801317aa015c0dd401380221f741d987d71d26003429a80410032079c0ed87330246147406b803f0146004c4498895113a208c3de802d038200d42a085430a8e1c6c2f785810e72018c7128b570061018e00887e110ba1f7c40387dd0fe604ac1c9806d0d7900b6008800d0a6a010400c8733024614740008cff165e2cac0e181530afe16042c48d7b1b021cd4406802d1afe00c60c4845300ea1442016c0050fc221743ef88070fae0e1c07080e30a9604ac35083cd07920f2c42b80bb01ce0472009c0050022028c01f87e110ba1f7c40387d71d26076c005804b01ae040401d864301c2038c2da85710382004c2c48d810256050c103806b00ce35041118c28803f001400880410096) (ReplayFast.packedGroup 5 0x23fc1ea843b06d20bbc00580050002190c47f8721013a280c0f78a0b124216bc01040058002002c04183d50a4a005c00488ff1f8a1ac43b980af137a3c4400287cd140617240f780211415002e00080830ee6149400b800911fe0da4321843b07aa0bbc39080031406003c05f8f97013a41ec05789bc800711cc0034001800600040da80c48007000c000c5250016005c00480008007000c011c1b3018900160118004805b013c002401183620042015c32b000900a60cc8004804f2c04002402582e60012010c56f0021007e20b8010803318cc00840178262004200ad0910021004e20d8010801f0ff4008400d8a2a0042000c0011431000e00a800708e605442c98007001a11cc00180a7002a0eec0a882e500fa448489e82cf114a003c0ad815f0ac604f40b8400f800a0044000800d00061b940038473014e00541dd815105ca01f4890913d059e229408386930cc2003c00b804b0692025c22486d10fce02d406e87b70f76033c435880b0025000e00280110002001c1dd8473001a005400780170006012c030818d10e621c443587bf1e0a037405a81510022198466a846b0836014a00bc07b01a6029c0288061098a05443498c13037a1d92007c007002a0034239800f00f6029c03081511789003e0038473001d0056006800708e6028400a801700c2029c03d800e802f001402581511941005600380a1001a11cc0f28005000200440258151001e01ec0538061031a12fc63b90d901b2017c0fd400f80220004002804b0072284a006c00707c611cc007800c802721cc530400f8002001400885b500961794030818d0a2a14ac4358f050076106c0a88cd4801b001c239800d0bca003c03080330dd604a45e2400f800a000400885b500961794030818d05222f6428a90d9030606541118bd0801b001400880010142001c2da804b08e60eec00685e509de1e4c0c685150a56436401c886b1e0a013407586430a16102c05e891701d90036006800707da11cc2f2806107ad0036002801100020284003804b08e602d40de80db21b21edc53080cf1f9a43ec1608aa4800f00040038995001a0194062400d800e03140068f891ece00444c6899309f60522006c001000e2652005c0011329001e0028001000e012c19e869d001600340078013002a026468b8df10f56180a00ac0050002012c2fc8d910f56340a009c005067a001c00980990342067c1b14013800a003c003804b1b220e1c0098bd71d1602a409981f11c9a077408c8117018e317c6cc8d431aa2017402181550df5004e0088005009636441c3800f017a0cf405180a500b2077c6a8815700261f443a8814b022e)) (q (ReplayFast.packedGroup 3 0x2c3b9898f0012264c00690cb10d63c1443887bf10ce172441984e10e4223340a88077036a009408482b901e204bc0b78471131a0c8c194802f054601fc03c8113016a036c00f80130031005e000800500161dcc4c7800913260034865886b1e0a1c847e58643002a262c32b803d00e218140a8819b0212016c04040158002002c3b984450045002e005800f800200144c588cd0cf6190c00788931e12397c00a400f80020014466803d0129002e0008005119a1c8433a867b06962e8a004cf35000100160048005003a21c43df8865019e054401640098002001479a8180800b000429280170ee63f1400480830d62) (q (ReplayFast.packedGroup 2 0x3486588651e120042000c00100061dcc00740038002001c00280091326233400587731f8a020c00180af0cf61ac4302806d004e006a005c005000e00244c9898f001a432c43888190056026c4c0400780020024005800513261dcc4c7806f000e00a44c04007800a00544c580070002001400b803d00de) (ReplayFast.packedGroup 0 0x280091326000c4c58001131e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31432 : (runProg 6 (evenMask 217) (s31432,get4 s31432 0) p31432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h23 h40 h64 h76 h78 h79 h84 h87 h90 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3587,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1150 23),(R (R Z5038 u12 12) u76 76),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u45 Z1899 45),(R Z7055 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2726 113),(R Z7814 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3797,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1354 90),(R Z5478 u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2096,(R Z7320 u16 16),Z2096,Z2096⟩,Z2876⟩,⟨⟨(R u78 Z503 78),(R (R Z4112 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1515,Z6182,Z1515,Z1515⟩,⟨(R u45 Z2311 45),Z7426,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4925 u12 12) u76 76) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1674,Z6785,Z1674,Z1674⟩,⟨(R u113 Z2549 113),(R Z7632 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1166 23),(R (R Z5214 u22 22) u79 79),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z1966 u40 40),Z7087,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2769,(R (R Z7842 u40 40) u64 64),Z2769,Z2769⟩⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨Z1393,Z5695,Z1393,Z1393⟩,⟨Z2195,(R (R Z7342 u16 16) u64 64),Z2195,Z2195⟩,(R u49 Z2895 49)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4338 u22 22),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1556 90),(R Z6426 u40 40),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7468 u40 40),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z4959 u12 12) u22 22) u76 76),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1769,(R Z6863 u40 40),Z1769,Z1769⟩,⟨(R u113 Z2602 113),Z7683,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5270 u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z1994 u110 110),Z7147,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2786⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3875,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u26 26),Z5764,(R (R (R Z1437 u12 12) u20 20) u26 26),(R (R (R Z1437 u12 12) u20 20) u26 26)⟩,⟨(R u107 Z2226 107),(R Z7370 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2972 u26 26)⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4560,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1584,Z6586,Z1584,Z1584⟩,⟨(R u49 Z2491 49),(R Z7500 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z1067 u22 22),(R (R Z5002 u12 12) u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1827 107),(R (R Z6926 u16 16) u40 40),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u20 20),(R Z7755 u40 40),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1336 90),(R Z5305 u79 79),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2041,Z7261,Z2041,Z2041⟩,Z2844⟩,⟨⟨Z406,(R (R Z4078 u12 12) u76 76),Z406,Z406⟩,⟨Z1475,Z5860,Z1475,Z1475⟩,⟨(R u43 Z2248 43),(R Z7388 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4640,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6715 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z7601,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u127 Z3252 127)⟩,⟨⟨Z1131,(R (R Z5019 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1874,(R Z7008 u64 64),Z1874,Z1874⟩,⟨(R u84 Z2672 84),Z7787,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z1154 23),(R (R Z5043 u12 12) u76 76),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z1925 109),(R (R Z7062 u16 16) u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2737,(R (R Z7822 u40 40) u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1360,(R Z5494 u22 22),Z1360,Z1360⟩,⟨(R Z2100 u72 72),(R (R Z7326 u16 16) u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2880⟩,⟨⟨(R u43 Z525 43),(R Z4208 u79 79),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1523,(R (R Z6270 u16 16) u40 40),Z1523,Z1523⟩,⟨(R u109 Z2324 109),Z7441,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3096⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z4929 u12 12) u76 76) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6812 u40 40),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7659 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1171 23),(R (R Z5218 u22 22) u79 79),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1972,(R Z7106 u64 64),Z1972,Z1972⟩,⟨Z2774,(R Z7850 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z281 78),Z3848,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1400,Z5715,Z1400,Z1400⟩,⟨(R Z2204 u110 110),(R (R Z7352 u16 16) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z698 78),Z4470,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1561 78),Z6442,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7476 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z4963 u12 12) u22 22) u76 76),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1775,(R Z6872 u40 40),Z1775,Z1775⟩,⟨(R u113 Z2612 113),Z7701,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1278 u26 26),(R Z5275 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2017 u40 40),(R Z7157 u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u23 Z2794 23)⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3879,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 Z1443 90),Z5783,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2232 107),(R Z7374 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R Z748 u16 16),Z4580,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u127 Z1602 127),(R Z6606 u40 40),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2502 49),Z7535,(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3205 u110 110)⟩,⟨⟨Z1088,(R (R Z5006 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1840,(R Z6940 u40 40),Z1840,Z1840⟩,⟨(R Z2654 u20 20),Z7772,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1341 90),(R Z5449 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2047 u111 111),(R Z7289 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z2863 u40 40)⟩,⟨⟨(R u65 Z434 65),(R (R Z4084 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,Z5978,Z1492,Z1492⟩,⟨(R u107 Z2271 107),(R Z7392 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4676,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1656,(R Z6742 u40 40),Z1656,Z1656⟩,⟨(R u113 Z2521 113),Z7608,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨Z1135,(R (R Z5024 u12 12) u76 76),Z1135,Z1135⟩,⟨Z1879,(R Z7016 u40 40),Z1879,Z1879⟩,⟨Z2681,Z7792,Z2681,Z2681⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1158 23),(R (R Z5048 u12 12) u76 76),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1943,(R Z7066 u16 16),Z1943,Z1943⟩,⟨Z2755,(R Z7832 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,(R Z5500 u22 22),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7334 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2884⟩,⟨⟨(R u107 Z558 107),(R Z4236 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z6346 u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7457,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,Z3102⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4933 u12 12) u76 76) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1731,(R Z6833 u40 40),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z7667 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3309⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5249 u79 79),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z1979,(R Z7122 u40 40),Z1979,Z1979⟩,Z2778⟩,⟨⟨(R u78 Z293 78),Z3859,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1408,Z5728,Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R Z7358 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2946⟩,⟨⟨(R u78 Z705 78),Z4516,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1572,Z6462,Z1572,Z1572⟩,⟨Z2479,(R Z7485 u64 64),Z2479,Z2479⟩,(R u109 Z3151 109)⟩,⟨⟨(R u84 Z1036 84),(R (R Z4993 u12 12) u76 76),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1781,(R Z6883 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R Z7711 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1284 90),(R Z5290 u79 79),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2022,(R (R Z7162 u40 40) u64 64),Z2022,Z2022⟩,Z2816⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R Z4061 u12 12) u22 22) u76 76),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5812,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2239 107),(R Z7378 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),Z4604,(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨Z1625,(R Z6666 u40 40),Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z7572 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3210 u110 110)⟩,⟨⟨Z1093,(R (R Z5010 u12 12) u76 76),Z1093,Z1093⟩,⟨(R Z1859 u40 40),(R Z6958 u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u84 Z2663 84),Z7779,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1345 90),(R Z5458 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2078,(R (R Z7301 u16 16) u40 40),Z2078,Z2078⟩,Z2867⟩,⟨⟨Z455,(R (R Z4094 u12 12) u76 76),Z455,Z455⟩,⟨Z1503,(R Z6078 u40 40),Z1503,Z1503⟩,⟨(R Z2294 u76 76),(R (R Z7396 u16 16) u64 64),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u84 Z922 84),Z4696,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1661,(R Z6767 u16 16),Z1661,Z1661⟩,⟨(R u49 Z2525 49),(R Z7617 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z1140,(R (R Z5029 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1885,(R Z7024 u40 40),Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R Z7797 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1162 23),(R (R Z5054 u12 12) u76 76),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1961,Z7073,Z1961,Z1961⟩,⟨(R Z2760 u22 22),(R Z7837 u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,Z5670,Z1388,Z1388⟩,⟨Z2175,(R Z7338 u16 16),Z2175,Z2175⟩,Z2889⟩,⟨⟨(R u45 Z633 45),(R Z4248 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1550 90),Z6410,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2334 45),Z7463,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4955 u12 12) u22 22) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1754,Z6852,Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R Z7674 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1238 84),(R Z5263 u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1988,(R Z7139 u40 40),Z1988,Z1988⟩,Z2782⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3866,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1413,Z5748,Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R Z7365 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2963⟩,⟨⟨(R u78 Z714 78),Z4532,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u23 Z1577 23),Z6482,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2483 u110 110) u111 111),Z7492,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1040 84),(R (R Z4997 u12 12) u76 76),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1807,(R Z6917 u16 16),Z1807,Z1807⟩,⟨Z2634,(R Z7729 u64 64),Z2634,Z2634⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1293,(R Z5298 u79 79),Z1293,Z1293⟩,⟨Z2029,(R Z7171 u64 64),Z2029,Z2029⟩,(R u127 Z2830 127)⟩,⟨⟨(R u8 Z365 8),(R (R Z4073 u12 12) u76 76),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1466,Z5830,Z1466,Z1466⟩,⟨(R u43 Z2243 43),(R (R Z7384 u16 16) u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4624,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1636,Z6690,Z1636,Z1636⟩,⟨(R u113 Z2512 113),(R Z7587 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u127 Z3242 127)⟩,⟨⟨Z1124,(R (R Z5015 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1864,(R Z6981 u64 64),Z1864,Z1864⟩,⟨Z2668,(R Z7783 u40 40),Z2668,Z2668⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨(R u90 Z1349 90),(R Z5469 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2086,(R Z7308 u16 16),Z2086,Z2086⟩,Z2872⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R Z4104 u12 12) u76 76),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1507,(R Z6145 u40 40),Z1507,Z1507⟩,⟨(R u45 Z2306 45),Z7415,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u90 Z927 90),Z4712,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1670,(R Z6775 u16 16),Z1670,Z1670⟩,⟨(R u49 Z2529 49),(R (R Z7622 u40 40) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z1145,(R (R Z5033 u12 12) u76 76),Z1145,Z1145⟩,⟨Z1889,(R Z7036 u64 64),Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R Z7804 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u23 Z1151 23),(R (R Z5039 u12 12) u76 76),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1913,(R Z7056 u16 16),Z1913,Z1913⟩,⟨Z2731,(R Z7816 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3799,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1355 90),(R Z5481 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R Z2097 u72 72),(R Z7321 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2877⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4114 u12 12) u76 76),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1516,(R Z6242 u16 16),Z1516,Z1516⟩,⟨(R u45 Z2312 45),(R Z7428 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3089⟩,⟨⟨(R u84 Z972 84),(R (R (R Z4926 u12 12) u76 76) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1675,(R Z6787 u40 40),Z1675,Z1675⟩,⟨(R u113 Z2550 113),Z7652,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1167 23),(R (R Z5215 u22 22) u79 79),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z1967 u40 40),(R Z7089 u40 40),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2770,(R Z7845 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z251 8),Z3843,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1397,Z5699,Z1397,Z1397⟩,⟨Z2201,(R Z7344 u16 16),Z2201,Z2201⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4340 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6430,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7473 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1770,(R Z6869 u40 40),Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z7684 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R Z5271 u79 79),Z1254,Z1254⟩,⟨(R Z1995 u110 110),Z7148,(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2787⟩,⟨⟨(R u23 Z314 23),Z3876,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u26 26),Z5771,(R (R (R Z1439 u12 12) u20 20) u26 26),(R (R (R Z1439 u12 12) u20 20) u26 26)⟩,⟨(R u107 Z2228 107),(R (R Z7371 u16 16) u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2973⟩,⟨⟨(R (R u78 Z723 78) u110 110),Z4568,(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨(R u23 Z1586 23),(R Z6597 u64 64),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2495 49),(R Z7506 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3186⟩,⟨⟨Z1076,(R (R Z5003 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u107 Z1828 107),(R Z6929 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2651 u20 20),(R Z7765 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1337 90),(R Z5308 u79 79),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2043 u111 111),(R Z7264 u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2847⟩,⟨⟨(R u1 Z408 1),(R (R Z4079 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1477,Z5863,Z1477,Z1477⟩,⟨(R u43 Z2250 43),(R Z7389 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z883,Z4644,Z883,Z883⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6725 u40 40),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R Z7604 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u127 Z3255 127)⟩,⟨⟨Z1132,(R (R Z5021 u12 12) u76 76),Z1132,Z1132⟩,⟨Z1875,(R Z7010 u40 40),Z1875,Z1875⟩,⟨(R u84 Z2673 84),Z7789,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u23 Z1155 23),(R (R Z5044 u12 12) u76 76),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 Z1930 109),(R Z7063 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2745,Z7825,Z2745,Z2745⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1361,(R Z5495 u22 22),Z1361,Z1361⟩,⟨(R Z2101 u72 72),(R Z7328 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2881⟩,⟨⟨(R u43 Z530 43),(R Z4220 u79 79),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z6278 u16 16),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),(R Z7443 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3099⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4930 u12 12) u76 76) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6817 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7661 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1172 23),(R (R Z5219 u22 22) u79 79),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1973,Z7110,Z1973,Z1973⟩,⟨Z2775,(R Z7851 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u78 Z282 78),Z3849,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1401,Z5722,Z1401,Z1401⟩,⟨(R Z2206 u110 110),(R Z7353 u16 16),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u78 Z699 78),Z4472,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z6445 u64 64),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7477 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u84 Z1033 84),(R (R (R Z4964 u12 12) u22 22) u76 76),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1778,(R (R Z6873 u40 40) u64 64),Z1778,Z1778⟩,⟨(R u113 Z2613 113),(R Z7704 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1279 u26 26),(R Z5283 u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2018 u40 40),(R Z7158 u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u23 Z2797 23)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3881,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u84 Z1444 84),Z5786,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2233 107),(R Z7375 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z749 u16 16),Z4584,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1605 127),(R Z6625 u64 64),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2505 49),(R Z7538 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3207 u110 110)⟩,⟨⟨(R Z1089 u87 87),(R (R Z5007 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1851,(R Z6945 u64 64),Z1851,Z1851⟩,⟨Z2659,(R Z7775 u64 64),Z2659,Z2659⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1342 90),(R Z5451 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2048 u111 111),(R Z7291 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4086 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1493,(R Z6006 u40 40),Z1493,Z1493⟩,⟨(R u107 Z2273 107),(R Z7393 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4680,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1657,(R Z6747 u64 64),Z1657,Z1657⟩,⟨Z2522,(R Z7611 u64 64),Z2522,Z2522⟩,(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨Z1136,(R (R Z5025 u12 12) u76 76),Z1136,Z1136⟩,⟨Z1881,(R Z7021 u64 64),Z1881,Z1881⟩,⟨(R u49 Z2682 49),(R Z7793 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1159 23),(R (R Z5049 u12 12) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1949,(R (R Z7067 u16 16) u64 64),Z1949,Z1949⟩,⟨(R Z2756 u22 22),(R Z7833 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1384,Z5653,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7335 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2885⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4240 u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u90 Z1546 90),Z6350,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2330 45),Z7458,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3103⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4934 u12 12) u76 76) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1742,(R Z6838 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z7671,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1210 23),(R Z5253 u79 79),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z1981,(R Z7127 u64 64),Z1981,Z1981⟩,Z2779⟩,⟨⟨(R Z296 u72 72),Z3860,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1409,Z5729,Z1409,Z1409⟩,⟨(R u43 Z2216 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2949⟩,⟨⟨(R u78 Z708 78),Z4518,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1573,(R Z6470 u40 40),Z1573,Z1573⟩,⟨Z2480,Z7486,Z2480,Z2480⟩,Z3158⟩,⟨⟨(R u84 Z1037 84),(R (R Z4994 u12 12) u76 76),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1782,(R Z6885 u16 16),Z1782,Z1782⟩,⟨Z2626,Z7715,Z2626,Z2626⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1286 90),(R Z5292 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2025,Z7165,Z2025,Z2025⟩,(R u127 Z2818 127)⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4062 u12 12) u22 22) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1452 90),Z5814,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2240 107),(R Z7379 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,Z6674,Z1626,Z1626⟩,⟨(R u113 Z2509 113),Z7574,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u127 Z3238 127)⟩,⟨⟨(R Z1094 u87 87),(R (R Z5012 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1860 u40 40),(R Z6965 u40 40),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u84 Z2664 84),Z7780,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1346 90),(R Z5459 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2080,(R Z7303 u16 16),Z2080,Z2080⟩,Z2868⟩,⟨⟨Z459,(R (R Z4096 u12 12) u76 76),Z459,Z459⟩,⟨Z1504,(R Z6098 u64 64),Z1504,Z1504⟩,⟨(R u45 Z2299 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4698,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1665,(R Z6770 u16 16),Z1665,Z1665⟩,⟨(R u49 Z2526 49),(R Z7618 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z1142,(R (R Z5030 u12 12) u76 76),Z1142,Z1142⟩,⟨Z1886,(R (R Z7026 u40 40) u64 64),Z1886,Z1886⟩,⟨(R u113 Z2712 113),Z7798,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1163 23),(R (R Z5211 u22 22) u79 79),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1962,Z7074,Z1962,Z1962⟩,⟨Z2762,(R Z7838 u40 40),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,Z5678,Z1389,Z1389⟩,⟨Z2176,(R Z7339 u16 16),Z2176,Z2176⟩,Z2891⟩,⟨⟨(R u45 Z634 45),(R Z4326 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z6414,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2335 45),Z7464,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u84 Z1025 84),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1755,(R Z6855 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R Z7675 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1240 84),(R Z5265 u79 79),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z1990 u110 110),Z7141,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2783⟩,⟨⟨(R u8 Z305 8),Z3868,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1420,Z5757,Z1420,Z1420⟩,⟨(R u43 Z2223 43),(R Z7366 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4540,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1578,(R Z6490 u64 64),Z1578,Z1578⟩,⟨(R (R Z2484 u110 110) u111 111),Z7493,(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1041 84),(R (R Z4998 u12 12) u76 76),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1815 107),(R Z6920 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2639,(R Z7735 u40 40),Z2639,Z2639⟩,Z3395⟩⟩,⟨⟨⟨Z87,Z3721,Z87,Z87⟩,⟨Z1306,(R Z5300 u79 79),Z1306,Z1306⟩,⟨Z2032,(R Z7172 u64 64),Z2032,Z2032⟩,(R Z2836 u87 87)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z4074 u12 12) u76 76),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1467,Z5835,Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R (R Z7385 u16 16) u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4628,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1646 u16 16),Z6694,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2513 113),(R Z7591 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u127 Z3244 127)⟩,⟨⟨Z1125,(R (R Z5016 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1866,(R Z6991 u64 64),Z1866,Z1866⟩,⟨(R u84 Z2669 84),(R Z7784 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨(R u90 Z1350 90),(R Z5473 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2087,(R Z7312 u16 16),Z2087,Z2087⟩,Z2873⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4106 u12 12) u76 76),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1510,(R Z6146 u40 40),Z1510,Z1510⟩,⟨(R u45 Z2308 45),(R Z7417 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z936,Z4716,Z936,Z936⟩,⟨Z1671,(R Z6776 u16 16),Z1671,Z1671⟩,⟨(R u49 Z2530 49),(R Z7626 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z1146,(R (R Z5034 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1890,(R Z7047 u40 40),Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R Z7805 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 Z1152 23),(R (R Z5040 u12 12) u76 76),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z1918 109),(R Z7059 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R Z7818 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R u90 Z1358 90),(R Z5483 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2098 u72 72),(R Z7323 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2878⟩,⟨⟨(R u90 Z505 90),(R (R Z4116 u12 12) u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1517,(R Z6246 u16 16),Z1517,Z1517⟩,⟨(R u109 Z2322 109),(R Z7433 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3091⟩,⟨⟨Z982,(R (R (R Z4927 u12 12) u76 76) u79 79),Z982,Z982⟩,⟨Z1677,(R Z6792 u64 64),Z1677,Z1677⟩,⟨(R u113 Z2551 113),(R Z7654 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1168 23),(R (R Z5216 u22 22) u79 79),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z1969 u40 40),(R Z7094 u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2771,(R Z7847 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z260 8),Z3845,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1398,Z5700,Z1398,Z1398⟩,⟨(R Z2202 u110 110),(R Z7345 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z663 109),(R Z4352 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1559 78),Z6434,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2435,(R Z7474 u40 40),Z2435,Z2435⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4961 u12 12) u22 22) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1771,(R Z6870 u40 40),Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z7686 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1275 u26 26),(R Z5272 u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1996,(R Z7151 u64 64),Z1996,Z1996⟩,Z2790⟩,⟨⟨(R u23 Z320 23),Z3877,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1440 90),Z5779,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2229 107),(R Z7372 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1589 23),(R Z6598 u64 64),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2496 49),Z7531,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3189⟩,⟨⟨Z1077,(R (R Z5004 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1833,(R (R Z6931 u16 16) u64 64),Z1833,Z1833⟩,⟨(R Z2652 u20 20),(R Z7770 u40 40),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1338 90),(R Z5444 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2044 u111 111),(R Z7279 u40 40),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2853⟩,⟨⟨(R u1 Z414 1),(R (R Z4080 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1489,Z5864,Z1489,Z1489⟩,⟨(R u107 Z2269 107),(R Z7390 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4650,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1653,(R Z6730 u64 64),Z1653,Z1653⟩,⟨(R u113 Z2518 113),(R Z7606 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨Z1133,(R (R Z5022 u12 12) u76 76),Z1133,Z1133⟩,⟨Z1876,Z7011,Z1876,Z1876⟩,⟨(R u84 Z2674 84),(R Z7790 u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z1156 23),(R (R Z5045 u12 12) u76 76),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 Z1931 109),(R Z7064 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2746,(R Z7826 u64 64),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R Z5496 u22 22),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7331 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2882⟩,⟨⟨(R u43 Z531 43),(R Z4224 u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z6290 u16 16) u64 64),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2326 109),Z7453,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3100⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4931 u12 12) u76 76) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6823 u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z7663,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1173 23),(R Z5247 u79 79),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1975,(R Z7112 u40 40),Z1975,Z1975⟩,⟨Z2776,(R Z7852 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z290 78),Z3854,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1403,Z5723,Z1403,Z1403⟩,⟨(R u43 Z2212 43),(R Z7354 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u78 Z700 78),Z4484,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z6446 u64 64),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7478 u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u84 Z1034 84),(R (R Z4991 u12 12) u76 76),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1779,(R Z6877 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2614 113),(R Z7706 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1281 90),(R Z5285 u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2020 u40 40),(R Z7159 u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R Z2808 u63 63)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z4054 u12 12) u76 76) u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1446,Z5802,Z1446,Z1446⟩,⟨(R u107 Z2234 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2984⟩,⟨⟨Z750,Z4592,Z750,Z750⟩,⟨(R u127 Z1611 127),(R Z6650 u64 64),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2506 113),(R Z7540 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z1090 u87 87),(R (R Z5008 u12 12) u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1853,Z6951,Z1853,Z1853⟩,⟨(R u84 Z2661 84),(R Z7776 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1343 90),(R Z5454 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2076,(R Z7295 u16 16),Z2076,Z2076⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4088 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,(R Z6026 u64 64),Z1494,Z1494⟩,⟨(R u107 Z2274 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4684,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1659,(R Z6758 u40 40),Z1659,Z1659⟩,⟨(R u49 Z2523 49),(R Z7612 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z1137,(R (R Z5026 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1882,(R Z7022 u40 40),Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z7795 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1160 23),(R (R Z5051 u12 12) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1950,Z7068,Z1950,Z1950⟩,⟨(R Z2757 u22 22),(R Z7834 u40 40),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z231 65),Z3827,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1385,Z5658,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2886⟩,⟨⟨Z618,(R Z4244 u79 79),Z618,Z618⟩,⟨Z1547,Z6402,Z1547,Z1547⟩,⟨(R u45 Z2331 45),(R Z7460 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3104⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4935 u12 12) u76 76) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1746,(R Z6842 u40 40),Z1746,Z1746⟩,⟨Z2575,(R Z7672 u64 64),Z2575,Z2575⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5258 u79 79),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z1982,(R Z7131 u40 40),Z1982,Z1982⟩,Z2780⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1410,Z5744,Z1410,Z1410⟩,⟨(R u43 Z2217 43),(R Z7362 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2952⟩,⟨⟨(R u78 Z709 78),Z4520,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u23 Z1574 23),Z6474,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨Z2481,(R Z7487 u64 64),Z2481,Z2481⟩,Z3165⟩,⟨⟨(R u84 Z1038 84),(R (R Z4995 u12 12) u76 76),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1784,(R Z6895 u40 40),Z1784,Z1784⟩,⟨Z2628,(R Z7717 u64 64),Z2628,Z2628⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1287 90),(R Z5295 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2026,(R Z7166 u64 64),Z2026,Z2026⟩,(R u127 Z2821 127)⟩,⟨⟨(R u8 Z356 8),(R (R (R Z4063 u12 12) u22 22) u76 76),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5828,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7382 u16 16) u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z2989⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,Z6678,Z1627,Z1627⟩,⟨(R u113 Z2510 113),(R Z7577 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u127 Z3239 127)⟩,⟨⟨Z1122,(R (R Z5013 u12 12) u76 76),Z1122,Z1122⟩,⟨(R Z1862 u40 40),(R Z6970 u64 64),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2665,(R Z7781 u64 64),Z2665,Z2665⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1347 90),(R Z5460 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2081,(R Z7305 u16 16),Z2081,Z2081⟩,Z2869⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R Z4100 u12 12) u76 76),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1505,Z6118,Z1505,Z1505⟩,⟨(R u45 Z2300 45),Z7398,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3052⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4700,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1666,(R Z6771 u16 16),Z1666,Z1666⟩,⟨(R u49 Z2527 49),(R Z7619 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z1143,(R (R Z5031 u12 12) u76 76),Z1143,Z1143⟩,⟨Z1887,Z7032,Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7802 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1164 23),(R (R Z5212 u22 22) u79 79),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z1964 u40 40),(R Z7076 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2764,(R (R Z7839 u40 40) u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1390,Z5682,Z1390,Z1390⟩,⟨Z2177,(R Z7340 u16 16),Z2177,Z2177⟩,Z2892⟩,⟨⟨(R Z639 u14 14),(R Z4328 u22 22),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u78 Z1553 78),Z6418,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2337 45),Z7465,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1756,(R Z6857 u40 40),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z7677 u40 40) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1242,(R Z5268 u79 79),Z1242,Z1242⟩,⟨(R Z1991 u110 110),(R Z7144 u64 64),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2784⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3873,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u26 26),Z5758,(R (R (R Z1434 u12 12) u20 20) u26 26),(R (R (R Z1434 u12 12) u20 20) u26 26)⟩,⟨(R u43 Z2224 43),(R Z7367 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4544,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R u23 Z1580 23),Z6554,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2485 u110 110) u111 111),(R Z7495 u40 40),(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1042,(R (R Z4999 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u107 Z1818 107),(R Z6923 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2640,Z7737,Z2640,Z2640⟩,Z3397⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u90 Z1334 90),(R Z5301 u79 79),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2035,(R (R Z7182 u16 16) u40 40),Z2035,Z2035⟩,Z2840⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4076 u12 12) u76 76),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1468,Z5844,Z1468,Z1468⟩,⟨(R u43 Z2245 43),(R (R Z7386 u16 16) u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2993⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4632,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6698 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z7599 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u127 Z3246 127)⟩,⟨⟨Z1127,(R (R Z5017 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1867,(R Z7003 u40 40),Z1867,Z1867⟩,⟨(R u84 Z2670 84),(R Z7785 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3794,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u90 Z1351 90),(R Z5474 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2089,(R (R Z7314 u16 16) u40 40),Z2089,Z2089⟩,Z2874⟩,⟨⟨(R u78 Z492 78),(R (R Z4108 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1513,(R Z6165 u64 64),Z1513,Z1513⟩,⟨(R u45 Z2309 45),Z7420,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z960 u20 20),Z4724,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1672,(R Z6777 u16 16),Z1672,Z1672⟩,⟨(R u49 Z2531 49),(R Z7629 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z1147,(R (R Z5036 u12 12) u76 76),Z1147,Z1147⟩,⟨(R u45 Z1892 45),(R Z7053 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R (R Z7807 u40 40) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3599,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u23 Z1153 23),(R (R Z5042 u12 12) u76 76),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z1924 109),(R Z7060 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2736,(R Z7819 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1359 90),(R Z5491 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2099 u72 72),(R Z7324 u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2879⟩,⟨⟨Z512,(R (R Z4196 u22 22) u79 79),Z512,Z512⟩,⟨Z1519,(R Z6262 u16 16),Z1519,Z1519⟩,⟨(R u109 Z2323 109),Z7436,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3095⟩,⟨⟨(R Z988 u87 87),(R (R (R Z4928 u12 12) u76 76) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6800 u40 40),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z7656,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1169 23),(R (R Z5217 u22 22) u79 79),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1970,(R Z7101 u40 40),Z1970,Z1970⟩,⟨Z2773,(R Z7848 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3847,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1399,Z5714,Z1399,Z1399⟩,⟨(R Z2203 u110 110),(R (R Z7347 u16 16) u40 40),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z664 109),(R Z4356 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1560,Z6438,Z1560,Z1560⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7475 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z4962 u12 12) u22 22) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1772,(R Z6871 u40 40),Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z7687 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1276 u26 26),(R Z5273 u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2012,(R Z7152 u40 40),Z2012,Z2012⟩,(R u23 Z2791 23)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3878,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5780,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2230 107),(R Z7373 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2978⟩,⟨⟨(R Z747 u16 16),Z4576,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1599,(R Z6599 u64 64),Z1599,Z1599⟩,⟨(R u49 Z2499 49),(R Z7533 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3195⟩,⟨⟨Z1078,(R (R Z5005 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1837,Z6938,Z1837,Z1837⟩,⟨(R Z2653 u20 20),Z7771,(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1340 90),(R Z5446 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2046 u111 111),(R Z7286 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u1 Z417 1),(R (R Z4082 u12 12) u76 76),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1490,Z5866,Z1490,Z1490⟩,⟨(R u107 Z2270 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4654,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1654,(R Z6732 u16 16),Z1654,Z1654⟩,⟨(R u113 Z2519 113),Z7607,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨Z1134,(R (R Z5023 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1877,(R Z7015 u64 64),Z1877,Z1877⟩,⟨Z2675,Z7791,Z2675,Z2675⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u23 Z1157 23),(R (R Z5047 u12 12) u76 76),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1939,(R Z7065 u16 16),Z1939,Z1939⟩,⟨Z2748,(R Z7829 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z225 65),Z3818,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1365,(R Z5499 u22 22),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7333 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2883⟩,⟨⟨(R u107 Z554 107),(R Z4232 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6298,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2327 109),(R Z7455 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3101⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4932 u12 12) u76 76) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6828 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z7665,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,(R Z5248 u79 79),Z1201,Z1201⟩,⟨Z1976,(R Z7117 u64 64),Z1976,Z1976⟩,Z2777⟩,⟨⟨(R u78 Z291 78),Z3858,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1407,Z5727,Z1407,Z1407⟩,⟨(R u43 Z2213 43),(R (R Z7356 u16 16) u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2942⟩,⟨⟨(R u78 Z702 78),Z4492,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1565 78),(R Z6447 u64 64),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨Z2478,(R Z7482 u64 64),Z2478,Z2478⟩,(R u109 Z3150 109)⟩,⟨⟨(R u84 Z1035 84),(R (R Z4992 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1780,(R Z6880 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2616 113),Z7708,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1283 90),(R Z5287 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2021 u40 40),(R Z7160 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u127 Z2815 127)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z4056 u12 12) u76 76) u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u84 Z1448 84),Z5805,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2238 107),(R (R Z7377 u16 16) u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u78 Z819 78),Z4600,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z6658 u40 40),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2507 113),(R Z7545 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5009 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1858 u40 40),(R Z6953 u40 40),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2662,Z7778,Z2662,Z2662⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1344 90),(R Z5455 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2077,(R Z7299 u16 16),Z2077,Z2077⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z4092 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,Z6050,Z1497,Z1497⟩,⟨(R u107 Z2276 107),(R Z7395 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4688,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1660,(R Z6764 u16 16),Z1660,Z1660⟩,⟨(R u49 Z2524 49),Z7615,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z1138,(R (R Z5027 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1884,(R Z7023 u40 40),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z7796 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1161 23),(R (R Z5052 u12 12) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1953,Z7069,Z1953,Z1953⟩,⟨(R Z2759 u22 22),(R (R Z7836 u40 40) u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1387,Z5660,Z1387,Z1387⟩,⟨Z2155,(R (R Z7337 u16 16) u40 40),Z2155,Z2155⟩,Z2888⟩,⟨⟨(R u45 Z631 45),(R Z4246 u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u78 Z1548 78),Z6406,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2332 45),(R Z7462 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3105⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1748,(R Z6850 u40 40),Z1748,Z1748⟩,⟨(R u49 Z2576 49),(R Z7673 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1221 8),(R Z5262 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1985,(R Z7136 u64 64),Z1985,Z1985⟩,Z2781⟩,⟨⟨(R u8 Z302 8),Z3863,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1411,Z5745,Z1411,Z1411⟩,⟨(R u43 Z2218 43),(R (R Z7364 u16 16) u40 40),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2958⟩,⟨⟨(R u78 Z711 78),Z4524,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1575,Z6478,Z1575,Z1575⟩,⟨(R (R Z2482 u110 110) u111 111),(R Z7488 u64 64),(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,Z3176⟩,⟨⟨(R u84 Z1039 84),(R (R Z4996 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u43 Z1789 43),(R Z6900 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2633,(R (R Z7722 u40 40) u64 64),Z2633,Z2633⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1292,(R Z5296 u79 79),Z1292,Z1292⟩,⟨Z2028,(R Z7169 u64 64),Z2028,Z2028⟩,(R u127 Z2827 127)⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4064 u12 12) u22 22) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u84 Z1457 84),Z5829,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2242,(R (R Z7383 u16 16) u40 40),Z2242,Z2242⟩,(R u90 Z2990 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4616,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R Z6686 u64 64),Z1630,Z1630⟩,⟨(R u113 Z2511 113),Z7584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u127 Z3241 127)⟩,⟨⟨Z1123,(R (R Z5014 u12 12) u76 76),Z1123,Z1123⟩,⟨(R Z1863 u40 40),(R Z6976 u40 40),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u84 Z2667 84),(R Z7782 u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1348 90),(R Z5461 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2083,(R (R Z7306 u16 16) u64 64),Z2083,Z2083⟩,Z2870⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4102 u12 12) u76 76),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1506,Z6134,Z1506,Z1506⟩,⟨(R u45 Z2301 45),Z7414,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3067⟩,⟨⟨(R u90 Z926 90),Z4704,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1668,(R (R Z6773 u16 16) u40 40),Z1668,Z1668⟩,⟨(R u49 Z2528 49),(R Z7621 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z1144,(R (R Z5032 u12 12) u76 76),Z1144,Z1144⟩,⟨Z1888,(R Z7033 u64 64),Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R Z7803 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1165 23),(R (R Z5213 u22 22) u79 79),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z1965 u40 40),(R Z7081 u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2768,(R (R Z7841 u40 40) u64 64),Z2768,Z2768⟩⟩,⟨⟨Z244,Z3832,Z244,Z244⟩,⟨Z1392,Z5690,Z1392,Z1392⟩,⟨Z2178,(R Z7341 u16 16),Z2178,Z2178⟩,Z2893⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4337 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1555 78),Z6422,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7467 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1768,(R Z6862 u64 64),Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z7681 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1245 84),(R Z5269 u79 79),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1993 u110 110),(R Z7146 u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2785⟩,⟨⟨(R u8 Z309 8),Z3874,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5763,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2225 43),(R (R Z7369 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z4556,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨(R u23 Z1583 23),(R Z6578 u40 40),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2490 49),Z7499,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u23 Z1057 23),(R (R Z5000 u12 12) u76 76),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1819 107),(R Z6924 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,(R Z7740 u64 64),Z2645,Z2645⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1335 90),(R Z5303 u79 79),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2038,(R Z7232 u40 40),Z2038,Z2038⟩,Z2841⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z4077 u12 12) u76 76),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1471,Z5858,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4636,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6706 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z7600,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z1128,(R (R Z5018 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1870,Z7005,Z1870,Z1870⟩,⟨Z2671,(R (R Z7786 u40 40) u64 64),Z2671,Z2671⟩,Z3495⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3795,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1353 90),(R Z5477 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2092,(R Z7317 u16 16),Z2092,Z2092⟩,Z2875⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4110 u12 12) u76 76),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1514,(R Z6166 u64 64),Z1514,Z1514⟩,⟨(R u45 Z2310 45),(R Z7422 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u84 Z970 84),(R (R (R (R Z4922 u12 12) u22 22) u76 76) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1673,(R (R Z6778 u16 16) u64 64),Z1673,Z1673⟩,⟨(R u49 Z2532 49),(R Z7631 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u23 Z1149 23),(R (R Z5037 u12 12) u76 76),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 Z1898 45),(R Z7054 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2725 113),(R Z7811 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31432 ok31432)
