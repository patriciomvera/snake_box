import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25615 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 17072546181216) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 62750351) (lf 8742247048732768) (lf 62750351) (lf 62750351)) (node (lf 124627) (lf 22048950286) (lf 124627) (lf 124627)) (lf 65400503)) (node (node (lf 44898955) (lf 14043220831272) (lf 44898955) (lf 44898955)) (node (lf 8668436843023510) (lf 58542116) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128723) (lf 16243339876414) (lf 128723) (lf 128723)) (lf 214297)) (node (node (lf 8140307) (lf 7191380249055286) (lf 8140307) (lf 8140307)) (node (lf 66944699) (lf 11703821554696) (lf 66944699) (lf 66944699)) (node (lf 64342693) (lf 15965226039334) (lf 64342693) (lf 64342693)) (lf 207209)) (node (node (lf 7661178405) (lf 8739493974675520) (lf 7661178405) (lf 7661178405)) (node (lf 31325523593) (lf 11291505739788) (lf 31325523593) (lf 31325523593)) (node (lf 12885191691914318) (lf 15967641958456) (lf 12885191691914318) (lf 12885191691914318)) (lf 15419383005238))) (node (node (node (lf 5509637) (lf 6556821374921758) (lf 5509637) (lf 5509637)) (node (lf 63013041) (lf 15346491738124) (lf 63013041) (lf 63013041)) (node (lf 48663) (lf 8315626333429780) (lf 48663) (lf 48663)) (lf 17144231350456)) (node (node (lf 54337163) (lf 14044563013672) (lf 54337163) (lf 54337163)) (node (lf 95803) (lf 15971284734000) (lf 95803) (lf 95803)) (node (lf 113357) (lf 22323153956) (lf 113357) (lf 113357)) (lf 216365)) (node (node (lf 58016405) (lf 7895892329801782) (lf 58016405) (lf 58016405)) (node (lf 25954185905) (lf 6203875186985992) (lf 25954185905) (lf 25954185905)) (node (lf 16270021193) (lf 8175441552633898) (lf 16270021193) (lf 16270021193)) (lf 221561)) (node (node (lf 14107828777) (lf 8741143242129472) (lf 14107828777) (lf 14107828777)) (node (lf 8247326714725514) (lf 8314800625960972) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 123505) (lf 60870716) (lf 123505) (lf 123505)) (lf 16517668303907))) (node (node (node (lf 51726981) (lf 7050089782607902) (lf 51726981) (lf 51726981)) (node (lf 47008405) (lf 15349176627214) (lf 47008405) (lf 47008405)) (node (lf 102039) (lf 12116950016038) (lf 102039) (lf 102039)) (lf 17488499299514)) (node (node (lf 18698143799304) (lf 17069842143272) (lf 18698143799304) (lf 18698143799304)) (node (lf 17205419660442) (lf 32804497468) (lf 17205419660442) (lf 17205419660442)) (node (lf 54885) (lf 8316178236731428) (lf 54885) (lf 54885)) (lf 222127)) (node (node (lf 25677872783) (lf 8950049647657018) (lf 25677872783) (lf 25677872783)) (node (lf 5840188786643076100) (lf 8315624722817032) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17073763371208) (lf 32793749546) (lf 17073763371208) (lf 17073763371208)) (lf 12528863702046)) (node (node (lf 16012813) (lf 8458844703336520) (lf 16012813) (lf 16012813)) (node (lf 16247378249868) (lf 12113434140684) (lf 16247378249868) (lf 16247378249868)) (lf 16593399697584) (lf 16518487007296))) (node (node (node (lf 70153) (lf 8739764289181726) (lf 70153) (lf 70153)) (node (lf 8470687271) (lf 55394364) (lf 8470687271) (lf 8470687271)) (node (lf 65389273) (lf 16241460828208) (lf 65389273) (lf 65389273)) (lf 17557083503806)) (node (node (lf 28183) (lf 6768205708162102) (lf 28183) (lf 28183)) (node (lf 17062196767) (lf 61974124) (lf 17062196767) (lf 17062196767)) (node (lf 117349) (lf 6204154091426854) (lf 117349) (lf 117349)) (lf 221527)) (node (node (lf 85667) (lf 8951011720338490) (lf 85667) (lf 85667)) (node (lf 54366919) (lf 35682312) (lf 54366919) (lf 54366919)) (node (lf 55915) (lf 8317004481071152) (lf 55915) (lf 55915)) (lf 25812566056)) (node (node (lf 46487183) (lf 8951426453121100) (lf 46487183) (lf 46487183)) (node (lf 49743) (lf 16374054811660) (lf 49743) (lf 49743)) (lf 13096848487663700) (lf 15420594372684)))) (node (node (node (node (lf 83589) (lf 17488084270200) (lf 83589) (lf 83589)) (node (lf 16380781481102) (lf 15346490689544) (lf 16380781481102) (lf 16380781481102)) (node (lf 6128983214411523140) (lf 8316175283941390) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66973367)) (node (node (lf 44906123) (lf 16517131430952) (lf 44906123) (lf 44906123)) (node (lf 14970409) (lf 16246160021542) (lf 14970409) (lf 14970409)) (node (lf 128667) (lf 60899432) (lf 128667) (lf 128667)) (lf 213279)) (node (node (lf 79507) (lf 8458017653690422) (lf 79507) (lf 79507)) (node (lf 34275683999) (lf 13078211099656) (lf 34275683999) (lf 34275683999)) (node (lf 27577927) (lf 31718955046) (lf 27577927) (lf 27577927)) (lf 203119)) (node (node (lf 6587436553) (lf 7895343916161088) (lf 6587436553) (lf 6587436553)) (node (lf 14870436743304) (lf 21511567372) (lf 14870436743304) (lf 14870436743304)) (node (lf 34288819943) (lf 26354944056) (lf 34288819943) (lf 34288819943)) (lf 17479217511478))) (node (node (node (lf 9710085) (lf 7893827524258846) (lf 9710085) (lf 9710085)) (node (lf 10774259677545490) (lf 15348102357004) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 111315) (lf 31177363476) (lf 111315) (lf 111315)) (lf 17143959761080)) (node (node (lf 54345359) (lf 16518473613352) (lf 54345359) (lf 54345359)) (node (lf 8471209515) (lf 55402544) (lf 8471209515) (lf 8471209515)) (node (lf 48671) (lf 6696735035905060) (lf 48671) (lf 48671)) (lf 208179)) (node (node (lf 15139800164492) (lf 8459666921144374) (lf 15139800164492) (lf 15139800164492)) (node (lf 13288408703136) (lf 8314937528044552) (lf 13288408703136) (lf 13288408703136)) (node (lf 6489413298765219880) (lf 15965762910250) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 212349)) (node (node (lf 28079659) (lf 7262026287585352) (lf 28079659) (lf 28079659)) (node (lf 28613189) (lf 5992769489751052) (lf 28613189) (lf 28613189)) (node (lf 15195755057) (lf 62446652) (lf 15195755057) (lf 15195755057)) (lf 17068651507770))) (node (node (node (lf 10228231) (lf 8457464676646942) (lf 10228231) (lf 10228231)) (node (lf 64320165) (lf 16247764342798) (lf 64320165) (lf 64320165)) (node (lf 25473621) (lf 12117486886954) (lf 25473621) (lf 25473621)) (lf 26129806186556)) (node (node (lf 7400970914441363) (lf 17070110579752) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17070651) (lf 114236) (lf 17070651) (lf 17070651)) (node (lf 124645) (lf 16239836559396) (lf 124645) (lf 124645)) (lf 204101)) (node (node (lf 7824008820894862) (lf 8458018190561338) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 30789702341) (lf 12662653087752) (lf 30789702341) (lf 30789702341)) (node (lf 29153899) (lf 8175442357940272) (lf 29153899) (lf 29153899)) (lf 13765120640542)) (node (node (lf 12864013) (lf 8952250549977160) (lf 12864013) (lf 12864013)) (node (lf 16385086166214) (lf 8597100238495756) (lf 16385086166214) (lf 16385086166214)) (lf 124531) (lf 14183106911304))) (node (node (node (lf 37385) (lf 8739901728136222) (lf 37385) (lf 37385)) (node (lf 5588619561984091158) (lf 114336) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 47643) (lf 46743602) (lf 47643) (lf 47643)) (lf 199939)) (node (node (lf 41758343) (lf 7471893155181622) (lf 41758343) (lf 41758343)) (node (lf 25954186911) (lf 5005819820644360) (lf 25954186911) (lf 25954186911)) (node (lf 28625477) (lf 22860551206) (lf 28625477) (lf 28625477)) (lf 207763)) (node (node (lf 10766853) (lf 8951424037201978) (lf 10766853) (lf 10766853)) (node (lf 54365831) (lf 8600947992350728) (lf 54365831) (lf 54365831)) (node (lf 55909) (lf 8600953361059888) (lf 55909) (lf 55909)) (lf 30115938344)) (node (node (lf 62743207) (lf 8953350598484044) (lf 62743207) (lf 62743207)) (node (lf 39497) (lf 8319473550413836) (lf 39497) (lf 39497)) (lf 65399509) (lf 14596229081166)))) (node (node (node (node (lf 83591) (lf 13765120643102) (lf 83591) (lf 83591)) (node (lf 29647401) (lf 29966235656) (lf 29647401) (lf 29647401)) (node (lf 7755433910044820) (lf 25538624526) (lf 7755433910044820) (lf 7755433910044820)) (lf 13237654830239832)) (node (node (lf 39437) (lf 13768878748712) (lf 39437) (lf 39437)) (node (lf 16257413673) (lf 16246161070122) (lf 16257413673) (lf 16257413673)) (node (lf 24422989) (lf 62472302) (lf 24422989) (lf 24422989)) (lf 198949)) (node (node (lf 41760395) (lf 7895342573983798) (lf 41760395) (lf 41760395)) (node (lf 8740698681) (lf 5992631513925640) (lf 8740698681) (lf 8740698681)) (node (lf 64869095) (lf 6697148158074922) (lf 64869095) (lf 64869095)) (lf 212339)) (node (node (lf 14103629321) (lf 7895481355115584) (lf 14103629321) (lf 14103629321)) (node (lf 15971962423432) (lf 42014732) (lf 15971962423432) (lf 15971962423432)) (node (lf 66970351) (lf 13494536666172) (lf 66970351) (lf 66970351)) (lf 13770116599866))) (node (node (node (lf 39129733) (lf 6768202486936606) (lf 39129733) (lf 39129733)) (node (lf 49112723) (lf 29967284236) (lf 49112723) (lf 49112723)) (node (lf 111255) (lf 11704364717092) (lf 111255) (lf 111255)) (lf 63083)) (node (node (lf 7693) (lf 14183076237352) (lf 7693) (lf 7693)) (node (lf 33738815155) (lf 28368205880) (lf 33738815155) (lf 33738815155)) (node (lf 114335) (lf 12116655366180) (lf 114335) (lf 114335)) (lf 210235)) (node (node (lf 29569919116) (lf 8953347645694006) (lf 29569919116) (lf 29569919116)) (node (lf 25952346272) (lf 11700580406280) (lf 25952346272) (lf 25952346272)) (node (lf 33481412297) (lf 8316591358901290) (lf 33481412297) (lf 33481412297)) (lf 221565)) (node (node (lf 16105366963338) (lf 8739769926326344) (lf 16105366963338) (lf 16105366963338)) (node (lf 31863445133) (lf 22316862476) (lf 31863445133) (lf 31863445133)) (node (lf 29678129) (lf 31726819396) (lf 29678129) (lf 29678129)) (lf 13770118172736))) (node (node (node (lf 43848327) (lf 7261745772531742) (lf 43848327) (lf 43848327)) (node (lf 32797451428) (lf 16246155302932) (lf 32797451428) (lf 32797451428)) (node (lf 31769177) (lf 16790411339818) (lf 31769177) (lf 31769177)) (lf 130687)) (node (node (lf 76435) (lf 17070915889192) (lf 76435) (lf 76435)) (node (lf 8740697655) (lf 16246167885892) (lf 8740697655) (lf 8740697655)) (node (lf 124647) (lf 25544391716) (lf 124647) (lf 124647)) (lf 211285)) (node (node (lf 30249665183) (lf 7473130642643002) (lf 30249665183) (lf 30249665183)) (node (lf 30791801541) (lf 8316174478635016) (lf 30791801541) (lf 30791801541)) (node (lf 65919723) (lf 13492657616944) (lf 65919723) (lf 65919723)) (lf 14182426123294)) (node (node (lf 28598797) (lf 7473270497516620) (lf 28598797) (lf 28598797)) (node (lf 8389164117101710) (lf 6908800121466892) (lf 8389164117101710) (lf 8389164117101710)) (lf 64349875) (lf 15420049113160))) (node (node (node (lf 26879528068) (lf 8459663699918878) (lf 26879528068) (lf 26879528068)) (node (lf 24878343847) (lf 14523474927652) (lf 24878343847) (lf 24878343847)) (node (lf 114397) (lf 16242534570040) (lf 114397) (lf 114397)) (lf 222127)) (node (node (lf 14954005) (lf 8949636793922614) (lf 14954005) (lf 14954005)) (node (lf 34276212407) (lf 9638996088840) (lf 34276212407) (lf 34276212407)) (node (lf 62247653) (lf 8315628749348902) (lf 62247653) (lf 62247653)) (lf 218465)) (node (node (lf 85543) (lf 8742241948459066) (lf 85543) (lf 85543)) (node (lf 19172933) (lf 32784836616) (lf 19172933) (lf 19172933)) (node (lf 16524545476812) (lf 31721576496) (lf 16524545476812) (lf 16524545476812)) (lf 12806293058614)) (node (node (lf 50157223) (lf 8952251355283534) (lf 50157223) (lf 50157223)) (node (lf 29672009) (lf 32785885196) (lf 29672009) (lf 29672009)) (lf 31780467) (lf 17070121873486)))) (node (node (node (node (lf 99979) (lf 15414394376222) (lf 99979) (lf 99979)) (node (lf 17064489) (lf 58527752) (lf 17064489) (lf 17064489)) (node (lf 45591) (lf 16239310198804) (lf 45591) (lf 45591)) (lf 33485083321)) (node (node (lf 73231) (lf 16517668303912) (lf 73231) (lf 73231)) (node (lf 65368759) (lf 58545194) (lf 65368759) (lf 65368759)) (node (lf 59095757) (lf 6485353923890212) (lf 59095757) (lf 59095757)) (lf 202023)) (node (node (lf 42284693) (lf 7895480012938294) (lf 42284693) (lf 42284693)) (node (lf 21998972991544) (lf 8174062599686152) (lf 21998972991544) (lf 21998972991544)) (node (lf 60657319) (lf 23666909226) (lf 60657319) (lf 60657319)) (lf 213369)) (node (node (lf 7661177353) (lf 7895893671979072) (lf 7661177353) (lf 7661177353)) (node (lf 61709003) (lf 6485213263710220) (lf 61709003) (lf 61709003)) (node (lf 66969319) (lf 49839164) (lf 66969319) (lf 66969319)) (lf 14593515615267))) (node (node (node (lf 43326085) (lf 7894102402167838) (lf 43326085) (lf 43326085)) (node (lf 8527424342803602) (lf 29972569102) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 114375) (lf 13078754262052) (lf 114375) (lf 114375)) (lf 66975467)) (node (node (lf 12851721) (lf 17481623703592) (lf 12851721) (lf 12851721)) (node (lf 33737762475) (lf 31193878588) (lf 33737762475) (lf 33737762475)) (node (lf 15491736383648) (lf 8597103459721252) (lf 15491736383648) (lf 15491736383648)) (lf 215361)) (node (node (lf 10069198377858062) (lf 7472306008916026) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 102083) (lf 6486037360566280) (lf 102083) (lf 102083)) (node (lf 33483510473) (lf 31183130666) (lf 33483510473) (lf 33483510473)) (lf 215423)) (node (node (lf 28598827) (lf 8458432386473032) (lf 28598827) (lf 28598827)) (node (lf 15145852569740) (lf 8174475453420556) (lf 15145852569740) (lf 15145852569740)) (node (lf 32409244337) (lf 32810002536) (lf 32409244337) (lf 32409244337)) (lf 15418957791267))) (node (node (node (lf 52240007) (lf 8739489411272734) (lf 52240007) (lf 52240007)) (node (lf 32797444244) (lf 29975199786) (lf 32797444244) (lf 32797444244)) (node (lf 59093717) (lf 23664293936) (lf 59093717) (lf 59093717)) (lf 13449173378055230)) (node (node (lf 109205) (lf 17484844941352) (lf 109205) (lf 109205)) (node (lf 17062723127) (lf 16798746208360) (lf 17062723127) (lf 17062723127)) (node (lf 120483) (lf 8390120394250276) (lf 120483) (lf 120483)) (lf 221525)) (node (node (lf 20003) (lf 7473268081597498) (lf 20003) (lf 20003)) (node (lf 8036632797480068) (lf 15961199507464) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65918635) (lf 16791205083184) (lf 65918635) (lf 65918635)) (lf 16518888349726)) (node (node (lf 28604941) (lf 8951014136257612) (lf 28604941) (lf 28604941)) (node (lf 25468489) (lf 13075507345420) (lf 25468489) (lf 25468489)) (lf 31779443) (lf 17481641819208))) (node (node (node (lf 11278859) (lf 8953344424468510) (lf 11278859) (lf 11278859)) (node (lf 8668436978558118) (lf 15972892200996) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 113307) (lf 31717382204) (lf 113307) (lf 113307)) (lf 199957)) (node (node (lf 19253279337492) (lf 7894517940256822) (lf 19253279337492) (lf 19253279337492)) (node (lf 50165431) (lf 6694807132445704) (lf 50165431) (lf 50165431)) (node (lf 64346853) (lf 8175441015762982) (lf 64346853) (lf 64346853)) (lf 200035)) (node (node (lf 60649127) (lf 7261750335934528) (lf 60649127) (lf 60649127)) (node (lf 19171849) (lf 9776971914252) (lf 19171849) (lf 19171849)) (node (lf 32274499788) (lf 46692402) (lf 32274499788) (lf 32274499788)) (lf 14044993460278)) (node (node (lf 62750379) (lf 8459670947676244) (lf 62750379) (lf 62750379)) (node (lf 43603) (lf 16239308625934) (lf 43603) (lf 43603)) (lf 33353271) (lf 17070935568468))))) (node (node (node (node (node (lf 69253) (lf 17484854656096) (lf 69253) (lf 69253)) (node (lf 16380783056038) (lf 8953353282838624) (lf 16380783056038) (lf 16380783056038)) (node (lf 108179) (lf 22854259726) (lf 108179) (lf 108179)) (lf 66973427)) (node (node (lf 53287563) (lf 14180660309032) (lf 53287563) (lf 53287563)) (node (lf 94777) (lf 28363487270) (lf 94777) (lf 94777)) (node (lf 108187) (lf 49889342) (lf 108187) (lf 108187)) (lf 218393)) (node (node (lf 8140299) (lf 7261748993757238) (lf 8140299) (lf 8140299)) (node (lf 34275686047) (lf 12116138418184) (lf 34275686047) (lf 34275686047)) (node (lf 60132005) (lf 16789862905894) (lf 60132005) (lf 60132005)) (lf 209257)) (node (node (lf 5513169417) (lf 8950600208781376) (lf 5513169417) (lf 5513169417)) (node (lf 31325522569) (lf 11703822603276) (lf 31325522569) (lf 31325522569)) (node (lf 34288819947) (lf 16242520913976) (lf 34288819947) (lf 34288819947)) (lf 16517144830006))) (node (node (node (lf 9703941) (lf 6767927609027614) (lf 9703941) (lf 9703941)) (node (lf 91699) (lf 14522126453772) (lf 91699) (lf 91699)) (node (lf 60999) (lf 13076581087252) (lf 60999) (lf 60999)) (lf 17144231342264)) (node (node (lf 41754247) (lf 14182002491432) (lf 41754247) (lf 41754247)) (node (lf 8471737907) (lf 15972895346736) (lf 8471737907) (lf 8471737907)) (node (lf 49759) (lf 6204153822991396) (lf 49759) (lf 49759)) (lf 199987)) (node (node (lf 58016397) (lf 8458842287417398) (lf 58016397) (lf 58016397)) (node (lf 25954185889) (lf 6485350165793800) (lf 25954185889) (lf 25954185889)) (node (lf 16270021161) (lf 8316179042037802) (lf 16270021161) (lf 16270021161)) (lf 199555)) (node (node (lf 14105727497) (lf 8952249476235328) (lf 14105727497) (lf 14105727497)) (node (lf 105037) (lf 8385169370662924) (lf 105037) (lf 105037)) (node (lf 15195757161) (lf 16386939738172) (lf 15195757161) (lf 15195757161)) (lf 16517681700922))) (node (node (node (lf 6907426824589445) (lf 7190827272011806) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 64317093) (lf 28357195790) (lf 64317093) (lf 64317093)) (node (lf 126615) (lf 12666705834022) (lf 126615) (lf 126615)) (lf 30726717)) (node (node (lf 13380115) (lf 17482160576552) (lf 13380115) (lf 13380115)) (node (lf 17205014647962) (lf 42556) (lf 17205014647962) (lf 17205014647962)) (node (lf 6381115388755739682) (lf 24739082276) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198981)) (node (node (lf 7821947101064334) (lf 7261749530628154) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 5840189336398889988) (lf 8385993467518984) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 17074703682760) (lf 12255704933424) (lf 17074703682760) (lf 17074703682760)) (lf 13424767036446)) (node (node (lf 28604971) (lf 8951425916250184) (lf 28604971) (lf 28604971)) (node (lf 106063) (lf 8174887770284044) (lf 106063) (lf 106063)) (lf 32408983728) (lf 17068653080640))) (node (node (node (lf 4615) (lf 8950870523287582) (lf 4615) (lf 4615)) (node (lf 8470160935) (lf 58540092) (lf 8470160935) (lf 8470160935)) (node (lf 65385161) (lf 16791216646192) (lf 65385161) (lf 65385161)) (lf 17556546632894)) (node (node (lf 14433815) (lf 7049680686969910) (lf 14433815) (lf 14433815)) (node (lf 17062194719) (lf 61980268) (lf 17062194719) (lf 17062194719)) (node (lf 28627557) (lf 11704606938150) (lf 28627557) (lf 28627557)) (lf 210267)) (node (node (lf 87715) (lf 7895892866672698) (lf 87715) (lf 87715)) (node (lf 60658375) (lf 25537051656) (lf 60658375) (lf 60658375)) (node (lf 29678157) (lf 26352846896) (lf 29678157) (lf 29678157)) (lf 27431573544)) (node (node (lf 62743211) (lf 8459669873934412) (lf 62743211) (lf 62743211)) (node (lf 57935) (lf 16786373244940) (lf 57935) (lf 57935)) (lf 65399539) (lf 16520106008652)))) (node (node (node (node (lf 99973) (lf 12528165343262) (lf 99973) (lf 99973)) (node (lf 90673) (lf 15346759126024) (lf 90673) (lf 90673)) (node (lf 6128138514200037396) (lf 24733315086) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64868023)) (node (node (lf 53302923) (lf 17066889341992) (lf 53302923) (lf 53302923)) (node (lf 16255315497) (lf 58543142) (lf 16255315497) (lf 16255315497)) (node (lf 8811378329097370) (lf 16386952846444) (lf 8811378329097370) (lf 8811378329097370)) (lf 215327)) (node (node (lf 79499) (lf 8739492632498230) (lf 79499) (lf 79499)) (node (lf 66944671) (lf 15964429144072) (lf 66944671) (lf 66944671)) (node (lf 27577895) (lf 32792700966) (lf 27577895) (lf 27577895)) (lf 205711)) (node (node (lf 14105727527) (lf 8458293873776704) (lf 14105727527) (lf 14105727527)) (node (lf 15969948371080) (lf 13078212148236) (lf 15969948371080) (lf 15969948371080)) (node (lf 32409243343) (lf 31186800696) (lf 32409243343) (lf 32409243343)) (lf 17480967322678))) (node (node (node (lf 18098693) (lf 8456777481874462) (lf 18098693) (lf 18098693)) (node (lf 49114803) (lf 14523737072652) (lf 49114803) (lf 49114803)) (node (lf 114393) (lf 31714236436) (lf 114393) (lf 114393)) (lf 128635)) (node (node (lf 14177456166022) (lf 17068231524392) (lf 14177456166022) (lf 14177456166022)) (node (lf 5660817894048289818) (lf 58548272) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 115423) (lf 8174478674646052) (lf 115423) (lf 115423)) (lf 210231)) (node (node (lf 29569922196) (lf 8741141899952182) (lf 29569922196) (lf 29569922196)) (node (lf 25953923248) (lf 22315813896) (lf 25953923248) (lf 25953923248)) (node (lf 6489131342348980264) (lf 16240641865770) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 213919)) (node (node (lf 10492234942923786) (lf 7473132521691208) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 20220429) (lf 6485350702664716) (lf 20220429) (lf 20220429)) (node (lf 29679153) (lf 64022588) (lf 29679153) (lf 29679153)) (lf 17479754382394))) (node (node (node (lf 10231303) (lf 8738939655454750) (lf 10231303) (lf 10231303)) (node (lf 64320149) (lf 16385203297294) (lf 64320149) (lf 64320149)) (node (lf 23374409) (lf 22858987562) (lf 23374409) (lf 23374409)) (lf 26129806178364)) (node (node (lf 76309) (lf 17482429013032) (lf 76309) (lf 76309)) (node (lf 31291) (lf 16246166313022) (lf 31291) (lf 31291)) (node (lf 117443) (lf 16789594470436) (lf 117443) (lf 117443)) (lf 206149)) (node (node (lf 7824008685366414) (lf 8739493169369146) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 27567426181) (lf 6697693350490120) (lf 27567426181) (lf 27567426181)) (node (lf 28628523) (lf 8316179847344176) (lf 28628523) (lf 28628523)) (lf 13765814292510)) (node (node (lf 28598821) (lf 8742243827507272) (lf 28598821) (lf 28598821)) (node (lf 15283559959694) (lf 23659044876) (lf 15283559959694) (lf 15283559959694)) (lf 30729779) (lf 14595415386184))) (node (node (node (lf 19157513) (lf 8951007962242078) (lf 19157513) (lf 19157513)) (node (lf 5588619149531696150) (lf 15346766466084) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 42523) (lf 24738035768) (lf 42523) (lf 42523)) (lf 203659)) (node (node (lf 48053911) (lf 7894105623393334) (lf 48053911) (lf 48053911)) (node (lf 34276212411) (lf 11013942417416) (lf 34276212411) (lf 34276212411)) (node (lf 28625445) (lf 6486041387098150) (lf 28625445) (lf 28625445)) (lf 211297)) (node (node (lf 10280713976038404) (lf 8459667458015290) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 60657287) (lf 31174217736) (lf 60657287) (lf 60657287)) (node (lf 55885) (lf 31184703536) (lf 55885) (lf 55885)) (lf 33337176104)) (node (node (lf 50160271) (lf 8953900354302028) (lf 50160271) (lf 50160271)) (node (lf 29672013) (lf 31175266316) (lf 29672013) (lf 29672013)) (lf 64342741) (lf 15420862808142)))) (node (node (node (node (lf 99975) (lf 14039999598622) (lf 99975) (lf 99975)) (node (lf 33329) (lf 15972884860936) (lf 33329) (lf 33329)) (node (lf 8600134121530516) (lf 31712663566) (lf 8600134121530516) (lf 8600134121530516)) (lf 13237654830231608)) (node (node (lf 53811851) (lf 14043757704232) (lf 53811851) (lf 53811851)) (node (lf 31752761) (lf 16247771682858) (lf 31752761) (lf 31752761)) (node (lf 47701) (lf 64045172) (lf 47701) (lf 47701)) (lf 199973)) (node (node (lf 49102491) (lf 8458292531599414) (lf 49102491) (lf 49102491)) (node (lf 8740698673) (lf 6203737748031496) (lf 8740698673) (lf 8740698673)) (node (lf 61198023) (lf 8174891796815914) (lf 61198023) (lf 61198023)) (lf 205173)) (node (node (lf 7663276581) (lf 8458431312731200) (lf 7663276581) (lf 7663276581)) (node (lf 104011) (lf 5851894561392652) (lf 104011) (lf 104011)) (node (lf 63299279) (lf 15968447265852) (lf 63299279) (lf 63299279)) (lf 14043780519994))) (node (node (node (lf 43324037) (lf 7049677465744414) (lf 43324037) (lf 43324037)) (node (lf 63796915) (lf 16246153205772) (lf 63796915) (lf 63796915)) (node (lf 108231) (lf 12116681580580) (lf 108231) (lf 108231)) (lf 63035)) (node (node (lf 12852745) (lf 14595394670632) (lf 12852745) (lf 12852745)) (node (lf 25684694683) (lf 16246164740152) (lf 25684694683) (lf 25684694683)) (node (lf 115297) (lf 6697147352768548) (lf 115297) (lf 115297)) (lf 209815)) (node (node (lf 81439) (lf 7050093540704314) (lf 81439) (lf 81439)) (node (lf 35395) (lf 8174474916549640) (lf 35395) (lf 35395)) (node (lf 33483510501) (lf 25545964586) (lf 33483510501) (lf 33483510501)) (lf 210303)) (node (node (lf 12867109) (lf 8950876160432200) (lf 12867109) (lf 12867109)) (node (lf 31863442061) (lf 6204150601765900) (lf 31863442061) (lf 31863442061)) (node (lf 29676081) (lf 8390129521055848) (lf 29676081) (lf 29676081)) (lf 14044996081728))) (node (node (node (lf 52236935) (lf 7472852006637598) (lf 52236935) (lf 52236935)) (node (lf 32797451412) (lf 28363014180) (lf 32797451412) (lf 32797451412)) (node (lf 49753) (lf 44646442) (lf 49753) (lf 49753)) (lf 13449173917031518)) (node (node (lf 55913107) (lf 17483234322472) (lf 55913107) (lf 55913107)) (node (lf 8740697631) (lf 55412804) (lf 8740697631) (lf 8740697631)) (node (lf 118467) (lf 26349701156) (lf 118467) (lf 118467)) (lf 212309)) (node (node (lf 59081377) (lf 7895343110854714) (lf 59081377) (lf 59081377)) (node (lf 28642216581) (lf 24731742216) (lf 28642216581) (lf 28642216581)) (node (lf 62248651) (lf 15966568216624) (lf 62248651) (lf 62248651)) (lf 14594742986782)) (node (node (lf 16009741) (lf 7895482965728332) (lf 16009741) (lf 16009741)) (node (lf 20748873) (lf 8175437526102028) (lf 20748873) (lf 20748873)) (lf 65922739) (lf 15420031537219))) (node (node (node (lf 52499078) (lf 8741138678726686) (lf 52499078) (lf 52499078)) (node (lf 25684176551) (lf 15348108648484) (lf 25684176551) (lf 25684176551)) (node (lf 113363) (lf 48316472) (lf 113363) (lf 113363)) (lf 216337)) (node (node (lf 14952969) (lf 7050093003833398) (lf 14952969) (lf 14952969)) (node (lf 50691743) (lf 8313150821636104) (lf 50691743) (lf 50691743)) (node (lf 64344805) (lf 8597103728156710) (lf 64344805) (lf 64344805)) (lf 220075)) (node (node (lf 10351220159693830) (lf 8953348182564922) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14112034373) (lf 11014211902476) (lf 14112034373) (lf 14112034373)) (node (lf 32274502884) (lf 31990012976) (lf 32274502884) (lf 32274502884)) (lf 13425310200886)) (node (node (lf 44912271) (lf 8742244632813646) (lf 44912271) (lf 44912271)) (node (lf 49737) (lf 12116139991054) (lf 49737) (lf 49737)) (lf 33354359) (lf 17070130262094)))) (node (node (node (node (lf 99987) (lf 16513910198302) (lf 99987) (lf 99987)) (node (lf 29647401) (lf 15343538936844) (lf 29647401) (lf 29647401)) (node (lf 42567) (lf 22050523156) (lf 42567) (lf 42567)) (lf 33484559065)) (node (node (lf 20725263) (lf 17067426214952) (lf 20725263) (lf 20725263)) (node (lf 33470902967) (lf 28366108720) (lf 33470902967) (lf 33470902967)) (node (lf 115421) (lf 11429460593700) (lf 115421) (lf 115421)) (lf 208167)) (node (node (lf 42284685) (lf 8458429970553910) (lf 42284685) (lf 42284685)) (node (lf 21998972991536) (lf 8314800089090056) (lf 21998972991536) (lf 21998972991536)) (node (lf 8671741968485542) (lf 8315766725174314) (lf 8671741968485542) (lf 8671741968485542)) (lf 214393)) (node (node (lf 14107824677) (lf 8458843629594688) (lf 14107824677) (lf 14107824677)) (node (lf 53843595) (lf 11288800413708) (lf 53843595) (lf 53843595)) (node (lf 62770895) (lf 15969252575292) (lf 62770895) (lf 62770895)) (lf 14594750326842))) (node (node (node (lf 51714693) (lf 8457052359783454) (lf 51714693) (lf 51714693)) (node (lf 48588453) (lf 15346492262414) (lf 48588453) (lf 48588453)) (node (lf 126687) (lf 15964972306468) (lf 126687) (lf 126687)) (lf 66975419)) (node (node (lf 6665) (lf 14595931543592) (lf 6665) (lf 6665)) (node (lf 13081846043802) (lf 31197024316) (lf 13081846043802) (lf 13081846043802)) (node (lf 15491736383648) (lf 23665336356) (lf 15491736383648) (lf 15491736383648)) (lf 217409)) (node (node (lf 10069198377856014) (lf 7894518477127738) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 104131) (lf 12112897269768) (lf 104131) (lf 104131)) (node (lf 8742248285587656) (lf 8601227433662506) (lf 8742248285587656) (lf 8742248285587656)) (lf 219519)) (node (node (lf 16012837) (lf 8739907365280840) (lf 16012837) (lf 16012837)) (node (lf 16245364197516) (lf 8315212942824460) (lf 16245364197516) (lf 16245364197516)) (node (lf 32408720049) (lf 32005741676) (lf 32408720049) (lf 32408720049)) (lf 15418975371328))) (node (node (node (lf 43855495) (lf 7262020650440734) (lf 43855495) (lf 43855495)) (node (lf 93751) (lf 28366159920) (lf 93751) (lf 93751)) (node (lf 56994505) (lf 13080364874800) (lf 56994505) (lf 56994505)) (lf 6885977045520137278)) (node (node (lf 55913093) (lf 17074673999912) (lf 55913093) (lf 55913093)) (node (lf 17062723103) (lf 60931688) (lf 17062723103) (lf 17062723103)) (node (lf 124611) (lf 31718430756) (lf 124611) (lf 124611)) (lf 210263)) (node (node (lf 22051) (lf 7895480549809210) (lf 22051) (lf 22051)) (node (lf 101959) (lf 16236078462984) (lf 101959) (lf 101959)) (node (lf 61707947) (lf 46168112) (lf 61707947) (lf 61707947)) (lf 17068644167710)) (node (node (lf 10562741395805196) (lf 7895895282591820) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 29662793) (lf 13487825778700) (lf 29662793) (lf 29662793)) (lf 30729813) (lf 14183643782220))) (node (node (node (lf 11279883) (lf 12806265531432) (lf 11279883) (lf 11279883)) (node (lf 8668436978558102) (lf 16246159497252) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 128735) (lf 32791128124) (lf 128735) (lf 128735)) (lf 206101)) (node (node (lf 19253279337480) (lf 8457467897872438) (lf 19253279337480) (lf 19253279337480)) (node (lf 25684700831) (lf 19094576136) (lf 25684700831) (lf 25684700831)) (node (lf 62245573) (lf 8316178505166886) (lf 62245573) (lf 62245573)) (lf 207203)) (node (node (lf 60640903) (lf 7472856570040384) (lf 60640903) (lf 60640903)) (node (lf 14112033289) (lf 8313288797461516) (lf 14112033289) (lf 14112033289)) (node (lf 122479) (lf 8316592432643122) (lf 122479) (lf 122479)) (lf 14182432414774)) (node (node (lf 62740111) (lf 8741145926484052) (lf 62740111) (lf 62740111)) (node (lf 42515) (lf 42015758) (lf 42515) (lf 42515)) (lf 65400563) (lf 16522768597027))))) (node (node (node (node (node (lf 71301) (lf 17484863044704) (lf 71301) (lf 71301)) (node (lf 16378902432910) (lf 8953903038656608) (lf 16378902432910) (lf 16378902432910)) (node (lf 109141) (lf 23659569166) (lf 109141) (lf 109141)) (lf 64874167)) (node (node (lf 44899979) (lf 14592978742312) (lf 44899979) (lf 44899979)) (node (lf 17068599) (lf 29974100006) (lf 17068599) (lf 17068599)) (node (lf 128715) (lf 51462212) (lf 128715) (lf 128715)) (lf 220441)) (node (node (lf 15482395) (lf 7472855227863094) (lf 15482395) (lf 15482395)) (node (lf 50163359) (lf 12665894236168) (lf 50163359) (lf 50163359)) (node (lf 8601235784829092) (lf 43546662) (lf 8601235784829092) (lf 8601235784829092)) (lf 197999)) (node (node (lf 14103629349) (lf 7262025213843520) (lf 14103629349) (lf 14103629349)) (node (lf 31329718921) (lf 12116139466764) (lf 31329718921) (lf 31329718921)) (node (lf 32409245391) (lf 16379960391736) (lf 32409245391) (lf 32409245391)) (lf 16518894641206))) (node (node (node (lf 18092549) (lf 7190140077239326) (lf 18092549) (lf 18092549)) (node (lf 10770410849977362) (lf 15347297047564) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 60951) (lf 38828052) (lf 60951) (lf 60951)) (lf 8777846451450040)) (node (node (lf 27824823943) (lf 14594320924712) (lf 27824823943) (lf 27824823943)) (node (lf 8471737899) (lf 16246162642992) (lf 8471737899) (lf 8471737899)) (node (lf 48719) (lf 6485628801799204) (lf 48719) (lf 48719)) (lf 202035)) (node (node (lf 58010253) (lf 8740317266225206) (lf 58010253) (lf 58010253)) (node (lf 25954181793) (lf 11425702497288) (lf 25954181793) (lf 25954181793)) (node (lf 15194165801) (lf 24740655146) (lf 15194165801) (lf 15194165801)) (lf 201607)) (node (node (lf 14107824649) (lf 8742242753765440) (lf 14107824649) (lf 14107824649)) (node (lf 20223557) (lf 8596275604768780) (lf 20223557) (lf 20223557)) (node (lf 29679213) (lf 16799258171452) (lf 29679213) (lf 29679213)) (lf 16518895689786))) (node (node (node (lf 69127) (lf 7261196016713758) (lf 69127) (lf 69127)) (node (lf 64317077) (lf 29967808526) (lf 64317077) (lf 64317077)) (node (lf 8670640303869078) (lf 15965240741926) (lf 8670640303869078) (lf 8670640303869078)) (lf 30718525)) (node (node (lf 39660179) (lf 15420836846632) (lf 39660179) (lf 39660179)) (node (lf 8809174868251802) (lf 108092) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 118501) (lf 13078728570916) (lf 118501) (lf 118501)) (lf 200005)) (node (node (lf 7824008820896918) (lf 7472855764734010) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 5840189336935760900) (lf 23657996296) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 17074703681736) (lf 8315767530480688) (lf 17074703681736) (lf 17074703681736)) (lf 13425303909406)) (node (node (lf 28595725) (lf 8459669337063496) (lf 28595725) (lf 28595725)) (node (lf 29138447) (lf 8315625259687948) (lf 29138447) (lf 29138447)) (lf 32408981680) (lf 14045667956808))) (node (node (node (lf 4613) (lf 7895476791712798) (lf 4613) (lf 4613)) (node (lf 8470154775) (lf 31730778220) (lf 8470154775) (lf 8470154775)) (node (lf 17072551995592) (lf 46219312) (lf 17072551995592) (lf 17072551995592)) (lf 8989227831901374)) (node (node (lf 41758355) (lf 7190418176373814) (lf 41758355) (lf 41758355)) (node (lf 25954186935) (lf 62504558) (lf 25954186935) (lf 25954186935)) (node (lf 27576901) (lf 8174478943081510) (lf 27576901) (lf 27576901)) (lf 212315)) (node (node (lf 91811) (lf 8458842824288314) (lf 91811) (lf 91811)) (node (lf 52792967) (lf 8598474091169800) (lf 52792967) (lf 52792967)) (node (lf 57965) (lf 8319478382252080) (lf 57965) (lf 57965)) (lf 27700010024)) (node (node (lf 50160295) (lf 8952251086848076) (lf 50160295) (lf 50160295)) (node (lf 25467465) (lf 36730892) (lf 25467465) (lf 25467465)) (lf 64349909) (lf 17069861826636)))) (node (node (node (node (lf 71303) (lf 12803044298782) (lf 71303) (lf 71303)) (node (lf 17064489) (lf 14523467587592) (lf 17064489) (lf 17064489)) (node (lf 6128983214411523092) (lf 16236883769358) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 127609)) (node (node (lf 7118946179815563) (lf 17479207775272) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31748663) (lf 15348110221354) (lf 31748663) (lf 31748663)) (node (lf 25475669) (lf 16799269709932) (lf 25475669) (lf 25475669)) (lf 218399)) (node (node (lf 95899) (lf 8950598866604086) (lf 95899) (lf 95899)) (node (lf 8950050334534814) (lf 42012680) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 29150759) (lf 6486041923969066) (lf 29150759) (lf 29150759)) (lf 209263)) (node (node (lf 7661178377) (lf 8739768852584512) (lf 7661178377) (lf 7661178377)) (node (lf 8177644761352328) (lf 15964430192652) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 63299303) (lf 31723673656) (lf 63299303) (lf 63299303)) (lf 13219146793018))) (node (node (node (lf 18106885) (lf 8738252460682270) (lf 18106885) (lf 18106885)) (node (lf 48064147) (lf 14524542382092) (lf 48064147) (lf 48064147)) (node (lf 111303) (lf 31982672916) (lf 111303) (lf 111303)) (lf 65147)) (node (node (lf 3938825) (lf 17480549957672) (lf 3938825) (lf 3938825)) (node (lf 25684698795) (lf 28366633010) (lf 25684698795) (lf 25684698795)) (node (lf 114383) (lf 8315216164049956) (lf 114383) (lf 114383)) (lf 214327)) (node (node (lf 29569922188) (lf 8952248134058038) (lf 29569922188) (lf 29569922188)) (node (lf 25953923232) (lf 6204150064894984) (lf 25953923232) (lf 25953923232)) (node (lf 33483510503) (lf 16790399776810) (lf 33483510503) (lf 33483510503)) (lf 215421)) (node (node (lf 49108619) (lf 7895344989902920) (lf 49108619) (lf 49108619)) (node (lf 14649952781) (lf 11426239368204) (lf 14649952781) (lf 14649952781)) (node (lf 29678185) (lf 31725246526) (lf 29678185) (lf 29678185)) (lf 17480968371258))) (node (node (node (lf 37556871) (lf 8950045889560606) (lf 37556871) (lf 37556871)) (node (lf 64309909) (lf 58530830) (lf 64309909) (lf 64309909)) (node (lf 31765077) (lf 15965777612842) (lf 31765077) (lf 31765077)) (lf 26129804081212)) (node (node (lf 22292997) (lf 15421642156072) (lf 22292997) (lf 22292997)) (node (lf 33341) (lf 55409726) (lf 33341) (lf 33341)) (node (lf 117411) (lf 43022372) (lf 117411) (lf 117411)) (lf 209223)) (node (node (lf 50676383) (lf 8950599403475002) (lf 50676383) (lf 50676383)) (node (lf 30791799493) (lf 6908799584595976) (lf 30791799493) (lf 30791799493)) (node (lf 29152811) (lf 8597654826151984) (lf 29152811) (lf 29152811)) (lf 13770109259806)) (node (node (lf 16015885) (lf 8953350061613128) (lf 16015885) (lf 16015885)) (node (lf 16385086166158) (lf 12250873095180) (lf 16385086166158) (lf 16385086166158)) (lf 6669628066400871474) (lf 14595423774792))) (node (node (node (lf 35982468) (lf 7895889108576286) (lf 35982468) (lf 35982468)) (node (lf 5588619561984085014) (lf 14522669618212) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 63003) (lf 13081438616632) (lf 63003) (lf 63003)) (lf 207763)) (node (node (lf 48049799) (lf 8457055581008950) (lf 48049799) (lf 48049799)) (node (lf 50691767) (lf 6202088480577544) (lf 50691767) (lf 50691767)) (node (lf 30722629) (lf 12116923801638) (lf 30722629) (lf 30722629)) (lf 213345)) (node (node (lf 60115589) (lf 8741142436823098) (lf 60115589) (lf 60115589)) (node (lf 8106588688450694) (lf 31711090696) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32408721101) (lf 8390122004863024) (lf 32408721101) (lf 32408721101)) (lf 34142485544)) (node (node (lf 62750385) (lf 7895895551027278) (lf 62750385) (lf 62750385)) (node (lf 49741) (lf 8390117173024780) (lf 49741) (lf 49741)) (lf 17075377129684) (lf 16520366055502)))) (node (node (node (node (lf 75403) (lf 14177439076382) (lf 75403) (lf 75403)) (node (lf 29655601) (lf 16246152157192) (lf 29655601) (lf 29655601)) (node (lf 8600133718083732) (lf 32786409486) (lf 8600133718083732) (lf 8600133718083732)) (lf 13237654827085880)) (node (node (lf 53811845) (lf 14593515615272) (lf 53811845) (lf 53811845)) (node (lf 31748649) (lf 16385210637354) (lf 31748649) (lf 31748649)) (node (lf 47693) (lf 5992772710976548) (lf 47693) (lf 47693)) (lf 197927)) (node (node (lf 49100435) (lf 8739767510407222) (lf 49100435) (lf 49100435)) (node (lf 8740696625) (lf 6485212726839304) (lf 8740696625) (lf 8740696625)) (node (lf 61197991) (lf 8315629286219818) (lf 61197991) (lf 61197991)) (lf 203659)) (node (node (lf 6587435529) (lf 8739906291539008) (lf 6587435529) (lf 6587435529)) (node (lf 20748875) (lf 5992632050796556) (lf 20748875) (lf 20748875)) (node (lf 66969323) (lf 16243326221372) (lf 66969323) (lf 66969323)) (lf 14044994508858))) (node (node (node (lf 51712645) (lf 7190414955148318) (lf 51712645) (lf 51712645)) (node (lf 25146779283) (lf 16795909023756) (lf 25146779283) (lf 25146779283)) (node (lf 126675) (lf 12666437398564) (lf 126675) (lf 126675)) (lf 33355323)) (node (node (lf 7689) (lf 15420031537192) (lf 7689) (lf 7689)) (node (lf 33738815147) (lf 58552376) (lf 33738815147) (lf 33738815147)) (node (lf 24202299619416) (lf 8174890991509540) (lf 24202299619416) (lf 24202299619416)) (lf 211265)) (node (node (lf 10069194215795726) (lf 7190831030108218) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 36419) (lf 8315212405953544) (lf 36419) (lf 36419)) (node (lf 32407669449) (lf 26351274026) (lf 32407669449) (lf 32407669449)) (lf 211867)) (node (node (lf 16015915) (lf 7473269960645704) (lf 16015915) (lf 16015915)) (node (lf 31867640461) (lf 6485625580573708) (lf 31867640461) (lf 31867640461)) (node (lf 32409246441) (lf 31736256616) (lf 32409246441) (lf 32409246441)) (lf 14182435036224))) (node (node (node (lf 39657095) (lf 7895064474849310) (lf 39657095) (lf 39657095)) (node (lf 16792295131284) (lf 29973626916) (lf 16792295131284) (lf 16792295131284)) (node (lf 45641) (lf 12255731147824) (lf 45641) (lf 45641)) (lf 13449173917023294)) (node (node (lf 76421) (lf 16522768597032) (lf 76421) (lf 76421)) (node (lf 17062723131) (lf 16248990390376) (lf 17062723131) (lf 17062723131)) (node (lf 124651) (lf 8319476771639332) (lf 124651) (lf 124651)) (lf 214357)) (node (node (lf 30115185310) (lf 8739768047278138) (lf 30115185310) (lf 30115185310)) (node (lf 8036082504795268) (lf 13074970474504) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62248619) (lf 16241447172144) (lf 62248619) (lf 62248619)) (lf 15415081746462)) (node (node (lf 28604965) (lf 8458432923343948) (lf 28604965) (lf 28604965)) (node (lf 25468493) (lf 8316175015505932) (lf 25468493) (lf 25468493)) (lf 8813030826419378) (lf 15420057501768))) (node (node (node (lf 52499076) (lf 8952244912832542) (lf 52499076) (lf 52499076)) (node (lf 25684176535) (lf 28362962980) (lf 25684176535) (lf 25684176535)) (node (lf 113355) (lf 25543343164) (lf 113355) (lf 113355)) (lf 218385)) (node (node (lf 19248975456264) (lf 7190830493237302) (lf 19248975456264) (lf 19248975456264)) (node (lf 66945727) (lf 18826139656) (lf 66945727) (lf 66945727)) (node (lf 61196997) (lf 23665860646) (lf 61196997) (lf 61196997)) (lf 221537)) (node (node (lf 10351222038742022) (lf 8953897938382906) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 9816541705) (lf 5780013988191244) (lf 9816541705) (lf 9816541705)) (node (lf 32274502860) (lf 32795322416) (lf 32274502860) (lf 32274502860)) (lf 13768365740086)) (node (node (lf 62740135) (lf 8953350866919502) (lf 62740135) (lf 62740135)) (node (lf 57929) (lf 12665895809038) (lf 57929) (lf 57929)) (lf 31780455) (lf 17482447125582)))) (node (node (node (node (lf 6836920372497540) (lf 17063668109342) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 29655601) (lf 29972568076) (lf 29655601) (lf 29655601)) (node (lf 61011) (lf 12114507882516) (lf 61011) (lf 61011)) (lf 33481405113)) (node (node (lf 41754251) (lf 17479744648232) (lf 41754251) (lf 41754251)) (node (lf 65372857) (lf 29976721456) (lf 65372857) (lf 65372857)) (node (lf 58043085) (lf 8174203796737060) (lf 58043085) (lf 58043085)) (lf 199979)) (node (node (lf 40708749) (lf 8739904949361718) (lf 40708749) (lf 40708749)) (node (lf 21998972989488) (lf 22047377416) (lf 21998972989488) (lf 21998972989488)) (node (lf 119401) (lf 23935345706) (lf 119401) (lf 119401)) (lf 215971)) (node (node (lf 14103628297) (lf 8951424842508352) (lf 14103628297) (lf 14103628297)) (node (lf 61710027) (lf 6696319497816076) (lf 61710027) (lf 61710027)) (node (lf 66969295) (lf 51415100) (lf 66969295) (lf 66969295)) (lf 15418170064954))) (node (node (node (lf 43330181) (lf 8738527338591262) (lf 43330181) (lf 43330181)) (node (lf 48588437) (lf 15346760698894) (lf 48588437) (lf 48588437)) (node (lf 114327) (lf 16239850215460) (lf 114327) (lf 114327)) (lf 65922747)) (node (node (lf 25101) (lf 15420568410152) (lf 25101) (lf 25101)) (node (lf 17205419664554) (lf 31730751548) (lf 17205419664554) (lf 17205419664554)) (node (lf 30257297568) (lf 12666411184164) (lf 30257297568) (lf 30257297568)) (lf 219457)) (node (node (lf 5155429569463331854) (lf 8457468434743354) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 100933) (lf 6908249828777992) (lf 100933) (lf 100933)) (node (lf 17074703682788) (lf 31720003626) (lf 17074703682788) (lf 17074703682788)) (lf 221567)) (node (node (lf 11291149) (lf 8951013599386696) (lf 11291149) (lf 11291149)) (node (lf 16247378252940) (lf 22853735436) (lf 16247378252940) (lf 16247378252940)) (node (lf 32408983784) (lf 32811051116) (lf 32408983784) (lf 32408983784)) (lf 15418957792832))) (node (node (node (lf 52252295) (lf 7473126884546590) (lf 52252295) (lf 52252295)) (node (lf 8470687283) (lf 29976772656) (lf 8470687283) (lf 8470687283)) (node (lf 65385173) (lf 13492681738288) (lf 65385173) (lf 65385173)) (lf 17557085609182)) (node (node (lf 77335) (lf 17486992433192) (lf 77335) (lf 77335)) (node (lf 8471211551) (lf 16386966215788) (lf 8471211551) (lf 8471211551)) (node (lf 124579) (lf 31986867236) (lf 124579) (lf 124579)) (lf 213335)) (node (node (lf 26147) (lf 8458430507424826) (lf 26147) (lf 26147)) (node (lf 20746823) (lf 16373517940744) (lf 20746823) (lf 20746823)) (node (lf 8812479994762410) (lf 8316592164207664) (lf 8812479994762410) (lf 8812479994762410)) (lf 17480961031198)) (node (node (lf 46487207) (lf 8458845240207436) (lf 46487207) (lf 46487207)) (node (lf 40521) (lf 15961736378380) (lf 40521) (lf 40521)) (lf 31779429) (lf 14595952257100))) (node (node (node (lf 37558923) (lf 13218583964712) (lf 37558923) (lf 37558923)) (node (lf 8668024526163094) (lf 16247770109988) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 114331) (lf 81980) (lf 114331) (lf 114331)) (lf 211225)) (node (node (lf 19253279336456) (lf 8738942876680246) (lf 19253279336456) (lf 19253279336456)) (node (lf 34275686071) (lf 10188751906824) (lf 34275686071) (lf 34275686071)) (node (lf 62245541) (lf 24739606566) (lf 62245541) (lf 62245541)) (lf 209251)) (node (node (lf 15829951136902) (lf 7895069038252096) (lf 15829951136902) (lf 15829951136902)) (node (lf 27562505) (lf 19095624716) (lf 27562505) (lf 27562505)) (node (lf 17075330639) (lf 25548061746) (lf 17075330639) (lf 17075330639)) (lf 14594749278262)) (node (node (lf 62750375) (lf 8952252160589908) (lf 62750375) (lf 62750375)) (node (lf 109267) (lf 11289068849166) (lf 109267) (lf 109267)) (lf 66974455) (lf 16522781974624))))) (node (node (node (node (node (lf 75397) (lf 17074685276272) (lf 75397) (lf 75397)) (node (lf 16380783053966) (lf 8953905186140272) (lf 16380783053966) (lf 16380783053966)) (node (lf 15725791765) (lf 12663458394126) (lf 15725791765) (lf 15725791765)) (lf 66973415)) (node (node (lf 53288587) (lf 15417615608872) (lf 53288587) (lf 53288587)) (node (lf 16257413687) (lf 15972892725286) (lf 16257413687) (lf 16257413687)) (node (lf 104091) (lf 16248977021032) (lf 104091) (lf 104091)) (lf 210207)) (node (node (lf 81563) (lf 7895067696074806) (lf 81563) (lf 81563)) (node (lf 66944695) (lf 21510518792) (lf 66944695) (lf 66944695)) (node (lf 29151847) (lf 8601226896791590) (lf 29151847) (lf 29151847)) (lf 201071)) (node (node (lf 7663276583) (lf 7473131447949376) (lf 7663276583) (lf 7663276583)) (node (lf 15971962424516) (lf 12665895284748) (lf 15971962424516) (lf 15971962424516)) (node (lf 63299307) (lf 48265272) (lf 63299307) (lf 63299307)) (lf 17068650459190))) (node (node (node (lf 9705989) (lf 7260508821941278) (lf 9705989) (lf 9705989)) (node (lf 10774259678340642) (lf 14523468636172) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 6165082517612825622) (lf 26345506836) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 17144228196536)) (node (node (lf 54337159) (lf 15418957791272) (lf 54337159) (lf 54337159)) (node (lf 8202774059) (lf 16247773255728) (lf 8202774059) (lf 8202774059)) (node (lf 65119) (lf 11704338502692) (lf 65119) (lf 65119)) (lf 207155)) (node (node (lf 21515282572) (lf 8951423500331062) (lf 21515282572) (lf 21515282572)) (node (lf 25952608929) (lf 8174200038640648) (lf 25952608929) (lf 25952608929)) (node (lf 16267907625) (lf 13079533877290) (lf 16267907625) (lf 16267907625)) (lf 211325)) (node (node (lf 87595) (lf 8953348987871296) (lf 87595) (lf 87595)) (node (lf 14649955909) (lf 22048425996) (lf 14649955909) (lf 14649955909)) (node (lf 29679209) (lf 61921340) (lf 29679209) (lf 29679209)) (lf 17067437518906))) (node (node (node (lf 3936775) (lf 7894514719031326) (lf 3936775) (lf 3936775)) (node (lf 48581269) (lf 16246153730062) (lf 48581269) (lf 48581269)) (node (lf 111193) (lf 43597862) (lf 111193) (lf 111193)) (lf 26129806186588)) (node (node (lf 47000211) (lf 16520352668712) (lf 47000211) (lf 47000211)) (node (lf 17070651) (lf 48700) (lf 17070651) (lf 17070651)) (node (lf 120549) (lf 15964957603876) (lf 120549) (lf 120549)) (lf 202053)) (node (node (lf 7824008820896910) (lf 7895068232945722) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 28642218693) (lf 23926432776) (lf 28642218693) (lf 28642218693)) (node (lf 120427) (lf 12668021796912) (lf 120427) (lf 120427)) (lf 13426109218846)) (node (node (lf 16015909) (lf 8741144315871304) (lf 16015909) (lf 16015909)) (node (lf 14918915655) (lf 8385994004389900) (lf 14918915655) (lf 14918915655)) (lf 32408457392) (lf 14183076237347))) (node (node (node (lf 21001) (lf 8458426749328414) (lf 21001) (lf 21001)) (node (lf 15988452903) (lf 31733923948) (lf 15988452903) (lf 15988452903)) (node (lf 63069) (lf 16241729263666) (lf 63069) (lf 63069)) (lf 197891)) (node (node (lf 48049811) (lf 7260786921075766) (lf 48049811) (lf 48049811)) (node (lf 50691771) (lf 64077428) (lf 50691771) (lf 50691771)) (node (lf 27576869) (lf 8315216432485414) (lf 27576869) (lf 27576869)) (lf 218459)) (node (node (lf 84517) (lf 8740317803096122) (lf 84517) (lf 84517)) (node (lf 60661447) (lf 26342361096) (lf 60661447) (lf 60661447)) (node (lf 29678157) (lf 8389847126954032) (lf 29678157) (lf 29678157)) (lf 28505319464)) (node (node (lf 46485135) (lf 8742244364378188) (lf 46485135) (lf 46485135)) (node (lf 29661769) (lf 8316587332369420) (lf 29661769) (lf 29661769)) (lf 65399525) (lf 17482178690124)))) (node (node (node (node (lf 75399) (lf 13215362732062) (lf 75399) (lf 75399)) (node (lf 25129) (lf 28355622920) (lf 25129) (lf 25129)) (node (lf 8600134121530564) (lf 37255182) (lf 8600134121530564) (lf 8600134121530564)) (lf 16271069753)) (node (node (lf 72205) (lf 13219120837672) (lf 72205) (lf 72205)) (node (lf 17068585) (lf 29975148586) (lf 17068585) (lf 17068585)) (node (lf 49757) (lf 61948012) (lf 49757) (lf 49757)) (lf 220447)) (node (node (lf 41760403) (lf 7473130105772086) (lf 41760403) (lf 41760403)) (node (lf 98881) (lf 5851894024521736) (lf 98881) (lf 98881)) (node (lf 62771943) (lf 12117460672554) (lf 62771943) (lf 62771943)) (lf 218023)) (node (node (lf 14107824679) (lf 8950875086690368) (lf 14107824679) (lf 14107824679)) (node (lf 15971962424456) (lf 16239308101644) (lf 15971962424456) (lf 15971962424456)) (node (lf 34288819919) (lf 31992110136) (lf 34288819919) (lf 34288819919)) (lf 13426116558906))) (node (node (node (lf 37032581) (lf 8949358694788126) (lf 37032581) (lf 37032581)) (node (lf 63794867) (lf 28356671500) (lf 63794867) (lf 63794867)) (node (lf 126681) (lf 11429486808100) (lf 126681) (lf 126681)) (lf 63091)) (node (node (lf 12852749) (lf 14045636759592) (lf 12852749) (lf 12852749)) (node (lf 25684698779) (lf 16246163167282) (lf 25684698779) (lf 25684698779)) (node (lf 130783) (lf 22860026916) (lf 130783) (lf 130783)) (lf 219447)) (node (node (lf 29568346252) (lf 8742241411588150) (lf 29568346252) (lf 29568346252)) (node (lf 25953919136) (lf 6485625043702792) (lf 25953919136) (lf 25953919136)) (node (lf 32407670473) (lf 44595242) (lf 32407670473) (lf 32407670473)) (lf 219517)) (node (node (lf 61699755) (lf 8458294947518536) (lf 61699755) (lf 61699755)) (node (lf 27567950477) (lf 8314938064915468) (lf 27567950477) (lf 27567950477)) (node (lf 15195230769) (lf 32798992446) (lf 15195230769) (lf 15195230769)) (lf 13769707917376))) (node (node (node (lf 39654023) (lf 7191377027829790) (lf 39654023) (lf 39654023)) (node (lf 24742807700) (lf 28358768660) (lf 24742807700) (lf 24742807700)) (node (lf 45653) (lf 16240655521834) (lf 45653) (lf 45653)) (lf 26128998774844)) (node (node (lf 18977855382532) (lf 16521157978152) (lf 18977855382532) (lf 18977855382532)) (node (lf 97855) (lf 58555454) (lf 97855) (lf 97855)) (node (lf 120551) (lf 8316590553594916) (lf 120551) (lf 120551)) (lf 211273)) (node (node (lf 59064991) (lf 7262024408537146) (lf 59064991) (lf 59064991)) (node (lf 28641168005) (lf 8175436989231112) (lf 28641168005) (lf 28641168005)) (node (lf 62773995) (lf 13080339183664) (lf 62773995) (lf 62773995)) (lf 14044987168798)) (node (node (lf 28604977) (lf 8953899817431112) (lf 28604977) (lf 28604977)) (node (lf 16385086164110) (lf 12663189958668) (lf 16385086164110) (lf 16385086164110)) (lf 65923827) (lf 15420031537187))) (node (node (node (lf 26879528068) (lf 8458839066191902) (lf 26879528068) (lf 26879528068)) (node (lf 5588619561848556566) (lf 15347303339044) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 6237280849675981850) (lf 15967656661048) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 209815)) (node (node (lf 12528190825606) (lf 8738530559816758) (lf 12528190825606) (lf 12528190825606)) (node (lf 25954184863) (lf 6483563459385352) (lf 25954184863) (lf 25954184863)) (node (lf 26511909) (lf 8174891259944998) (lf 26511909) (lf 26511909)) (lf 215393)) (node (node (lf 30644978820) (lf 8952248670928954) (lf 30644978820) (lf 30644978820)) (node (lf 102985) (lf 31979527176) (lf 102985) (lf 102985)) (node (lf 32408718029) (lf 8601228238968880) (lf 32408718029) (lf 32408718029)) (lf 12806265531427)) (node (node (lf 62743183) (lf 8459670142369870) (lf 62743183) (lf 62743183)) (node (lf 57933) (lf 31712139276) (lf 57933) (lf 57933)) (lf 126583) (lf 16520374444110)))) (node (node (node (node (lf 83595) (lf 14589757509662) (lf 83595) (lf 83595)) (node (lf 57905) (lf 55382024) (lf 57905) (lf 57905)) (node (lf 61017) (lf 12116141563924) (lf 61017) (lf 61017)) (lf 13237654558650424)) (node (node (lf 27417449604) (lf 15418152481832) (lf 27417449604) (lf 27417449604)) (node (lf 50688695) (lf 55399466) (lf 50688695) (lf 50688695)) (node (lf 59095765) (lf 6203878945082404) (lf 59095765) (lf 59095765)) (lf 200999)) (node (node (lf 49100427) (lf 8950873744513078) (lf 49100427) (lf 49100427)) (node (lf 8740172337) (lf 11288263542792) (lf 8740172337) (lf 8740172337)) (node (lf 62770855) (lf 8597104265027626) (lf 62770855) (lf 62770855)) (lf 211321)) (node (node (lf 14105727525) (lf 8951012525644864) (lf 14105727525) (lf 14105727525)) (node (lf 54368971) (lf 6203738284902412) (lf 54368971) (lf 54368971)) (node (lf 62772943) (lf 16793084132412) (lf 62772943) (lf 62772943)) (lf 14182433463354))) (node (node (node (lf 39131781) (lf 7260783699850270) (lf 39131781) (lf 39131781)) (node (lf 32664022707) (lf 55384076) (lf 32664022707) (lf 32664022707)) (node (lf 108183) (lf 22053681188) (lf 108183) (lf 108183)) (lf 66975475)) (node (node (lf 25103) (lf 17069305270312) (lf 25103) (lf 25103)) (node (lf 25145726619) (lf 28371355708) (lf 25145726619) (lf 25145726619)) (node (lf 30257297624) (lf 8315628480913444) (lf 30257297624) (lf 30257297624)) (lf 213313)) (node (node (lf 10069198377858070) (lf 7261199774810170) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 101059) (lf 22852686856) (lf 101059) (lf 101059)) (node (lf 33481411273) (lf 8319477576945706) (lf 33481411273) (lf 33481411273)) (lf 213375)) (node (node (lf 12867085) (lf 7895482428857416) (lf 12867085) (lf 12867085)) (node (lf 16247378252996) (lf 11701117277196) (lf 16247378252996) (lf 16247378252996)) (node (lf 32409246385) (lf 32004693096) (lf 32409246385) (lf 32409246385)) (lf 14594751899712))) (node (node (node (lf 43851399) (lf 8458014432464926) (lf 43851399) (lf 43851399)) (node (lf 32795871380) (lf 29974151206) (lf 32795871380) (lf 32795871380)) (node (lf 62041) (lf 12668048011312) (lf 62041) (lf 62041)) (lf 13449173914926142)) (node (node (lf 55913093) (lf 17072526508072) (lf 55913093) (lf 55913093)) (node (lf 8740695583) (lf 16248993536104) (lf 8740695583) (lf 8740695583)) (node (lf 120515) (lf 31181557796) (lf 120515) (lf 120515)) (lf 218453)) (node (node (lf 18979) (lf 8950874281383994) (lf 18979) (lf 18979)) (node (lf 8036632260609156) (lf 13487288907784) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62772907) (lf 16378886649904) (lf 62772907) (lf 62772907)) (lf 15419376713758)) (node (node (lf 28592653) (lf 8739907902151756) (lf 28592653) (lf 28592653)) (node (lf 40525) (lf 24732790796) (lf 40525) (lf 40525)) (lf 125557) (lf 17069324955720))) (node (node (node (lf 3938827) (lf 8742238190362654) (lf 3938827) (lf 3938827)) (node (lf 6697699689188502) (lf 29973575716) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 128733) (lf 31180509244) (lf 128733) (lf 128733)) (lf 198933)) (node (node (lf 19253270423560) (lf 7261199237939254) (lf 19253270423560) (lf 19253270423560)) (node (lf 34276212383) (lf 11014210853896) (lf 34276212383) (lf 34276212383)) (node (lf 61196965) (lf 12666679619622) (lf 61196965) (lf 61196965)) (lf 197987)) (node (node (lf 48057991) (lf 7191381591232576) (lf 48057991) (lf 48057991)) (node (lf 27562565) (lf 6483701435210764) (lf 27562565) (lf 27562565)) (node (lf 31871060172) (lf 16241715607602) (lf 31871060172) (lf 31871060172)) (lf 13770115551286)) (node (node (lf 50157199) (lf 8953900622737486) (lf 50157199) (lf 50157199)) (node (lf 57953) (lf 13078212672526) (lf 57953) (lf 57953)) (lf 31780407) (lf 15421668114516)))) (node (node (node (node (lf 3412485) (lf 17475986542622) (lf 3412485) (lf 3412485)) (node (lf 63275697) (lf 14521858017292) (lf 63275697) (lf 63275697)) (node (lf 42519) (lf 8174888844025876) (lf 42519) (lf 42519)) (lf 17144231350488)) (node (node (lf 27824823947) (lf 13769684058152) (lf 27824823947) (lf 27824823947)) (node (lf 33336423094) (lf 14526162438192) (lf 33336423094) (lf 33336423094)) (node (lf 113365) (lf 8314941286140964) (lf 113365) (lf 113365)) (lf 203051)) (node (node (lf 42281613) (lf 8951011183467574) (lf 42281613) (lf 42281613)) (node (lf 21998972465200) (lf 5992768952880136) (lf 21998972465200) (lf 21998972465200)) (node (lf 16270021223) (lf 12667216490538) (lf 16270021223) (lf 16270021223)) (lf 219513)) (node (node (lf 7663276553) (lf 8459668263321664) (lf 7663276553) (lf 7663276553)) (node (lf 54367883) (lf 8174063136557068) (lf 54367883) (lf 54367883)) (node (lf 8953355324476622) (lf 16248963387452) (lf 8953355324476622) (lf 8953355324476622)) (lf 15419384053818))) (node (node (node (lf 51718789) (lf 8949633572697118) (lf 51718789) (lf 51718789)) (node (lf 64320179) (lf 15347297571854) (lf 64320179) (lf 64320179)) (node (lf 126663) (lf 43073572) (lf 126663) (lf 126663)) (lf 65918651)) (node (node (lf 25097) (lf 16520084232232) (lf 25097) (lf 25097)) (node (lf 17205419664538) (lf 31733897276) (lf 17205419664538) (lf 17205419664538)) (node (lf 30257295520) (lf 8175440747327524) (lf 30257295520) (lf 30257295520)) (lf 220481)) (node (node (lf 21650812559) (lf 8738943413551162) (lf 21650812559) (lf 21650812559)) (node (lf 11428729413) (lf 8174887233413128) (lf 11428729413) (lf 11428729413)) (node (lf 16524007557320) (lf 31988440106) (lf 16524007557320) (lf 16524007557320)) (lf 26213896222)) (node (node (lf 28595749) (lf 7895894745720904) (lf 28595749) (lf 28595749)) (node (lf 8318657665534092) (lf 6486037897437196) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 16593399697584) (lf 32811575406) (lf 16593399697584) (lf 16593399697584)) (lf 15419385626688))) (node (node (node (lf 6977933276680327) (lf 8458289310373918) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7664854567) (lf 29978869816) (lf 7664854567) (lf 7664854567)) (node (lf 59093705) (lf 15966582919216) (lf 59093705) (lf 59093705)) (lf 17557085600958)) (node (node (lf 15895) (lf 17488066179112) (lf 15895) (lf 15895)) (node (lf 17062196791) (lf 16799283079276) (lf 17062196791) (lf 17062196791)) (node (lf 8530729332999330) (lf 32792176676) (lf 8530729332999330) (lf 8530729332999330)) (lf 214359)) (node (node (lf 84643) (lf 8739905486232634) (lf 84643) (lf 84643)) (node (lf 5876288089845695494) (lf 16785836374024) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 121453) (lf 8176266991667248) (lf 121453) (lf 121453)) (lf 24470383656)) (node (node (lf 50160299) (lf 8740320219015244) (lf 50160299) (lf 50160299)) (node (lf 29672015) (lf 16236615333900) (lf 29672015) (lf 29672015)) (lf 31779413) (lf 14595960645708))) (node (node (node (lf 40704651) (lf 13768341875752) (lf 40704651) (lf 40704651)) (node (lf 8668436978551958) (lf 55396388) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 108235) (lf 15968461967422) (lf 108235) (lf 108235)) (lf 213273)) (node (node (lf 79387) (lf 8950049110786102) (lf 79387) (lf 79387)) (node (lf 50165407) (lf 11291504691208) (lf 50165407) (lf 50165407)) (node (lf 64342725) (lf 13078997006374) (lf 64342725) (lf 64342725)) (lf 201065)) (node (node (lf 6587436581) (lf 8458018995867712) (lf 6587436581) (lf 6587436581)) (node (lf 5912387942937561096) (lf 10189288777740) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 12886153900119142) (lf 13493731358776) (lf 12886153900119142) (lf 12886153900119142)) (lf 15417633194038)) (node (node (lf 62738063) (lf 8953351672225876) (lf 62738063) (lf 62738063)) (node (lf 108227) (lf 8314800894396430) (lf 108227) (lf 108227)) (lf 65400551) (lf 16522790363232))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35b45fb17e82266ec9df9781c5c26e7c94e6e75de722b9de5780ddba3095cdf2539cdd77fc1aa00e41a706d81a577ec96207582260a55c772579c7577dc72e2455df312c84e212b5def04a825d741c9462478c5a7414d0f3438e6609b88da32a5deb14b8659779c1f2778dc723095ddf3958e31776c45613cc5760ee84ef13b888613c5b9f6e7826d775c8ee23c857d774c7f22ef881973ac96273a5dcf164863171dc5fa71d5dcb0659dc70868255770cbe616a9cdd76fc26e723863976edbe238c5bdb25188a22479bd970bc7fa70b5db7017812d355ce6a3555db338c8c252cacb2a74f5daf7408e2d76ac6ba36dce6a36d884d74fcc0630389bd735c5ae7359d3d70ac7fa70a5da72369cf1768cbae3095d7725588be25b5cd734385927354d833169d767684d7f3608d7d768ccfa73d81f1767c0d207d5b9b25485c66e65d9b2518bee31a85be741ccaa74189696e3c9621819b8d763c9560a79d8d11bdbee11b5d971728651177c20e1775cef200891511bc5f215f858211b9ced764ca2a29f5d8f075860a6e05d8b3008c45761cc5a73c5d8303481ed75ec96275e5b9b3169b9a0415d7f21d888675ec5d26e35d7739a8e6673e5ce373881be37a826e347cd823474d5b38e8d5975ccdde75bce3a3405d6b2ff8bf626f5d6724d9d416e6db9a73c41a70698039724dc9209b5d633958e523264de335a8d7a39a8de63438de209b88d225a5cdb16c9cda73e5c8b7228e65757c96217f9b8d756cb1e1e45d5725785ee0a2891232f5d5325785ee6e05d4f31c8c6e26f5d0f2788a7d346cd1a7438635752c95e31d86063325d471fe893a2095d431fe8825207c68e2075d3f0719cc9636c9e22b9462f636862e62d5d3b1fe881d74dcde63785d336e881f174bc1be73240eb25786162c88cc5039c0e600180e9728ca667284c5328789e23145d2b2ca8b3226f5d272f18bce26f5d232c88cb9747c45615d5d1b31985923255d17115857d744cb062c489bd72cc94e72c45df25885de075828972cc96a3758e6a3438e6672c5cbb22787f272e5d0f3798d7972fc8c629c8c4d369dcbe369497725588c225d5d0b3169b8673c9d073759d0339a8e6573fcc02075845614c84f573ec94e2fc85b232a5cf7065825573cc94e2fc85c632a5cef0d789bd73ac5f60759b8d739c2f214049770a98975738c8a625a5cdf32a9cdb3999cd739a8d6a18c5cd31b0871d733ce563945ccb25485a6082826d25dc93625d4dab38e8da9731c7f2224881a6f99b85730ce5272fce5639b5cbb20681f272dcda63958cfd72cc26e2128ca972bc60232f5cab31d8bfa729c95e1758cbd6f6cc9625a9bda3945ca32fe895e29689be31c8b0632e5c9f11584f5726cde63465c973788de638f5c9318c9c8f3439c8b39a8d69721cc5a3254af32558af1720c8b624f882171fc93a1a3882171ec52622b81f56f0c73e6f05c7731d8a333048cbd02ec2c228c80b971cce3e341cde63415c6f2788a7971ac2c671a42d70ab82d571ac1020d85bff0448915374caa27194d97216885e6ff4d2b3748d95348cd2a3485c671d8876a245475f1d7891533dc10233d4ccf199880e1a14c532da8a7d02ec0ba0be4c43310885e314422f2a78ae508ac22e08a8039000ccce0005c6308a857d113c2b212f844d334ccd20005c5f27e8ae5716cab22454e277158aed385caa22bb46b319b87661ac4dfb19989da2038689342c1f6338cce234240b302c8889364c66e1ac4d333648e163894d2b3918d29335ccd634c4cdf2618cde37e5c572a88aa62454d3b3928d39112c1861125c53086857d713ca02712c2be01c82dd711c66e0208a061aa5c4326a8ae570fc66e0208a061ab4cf72aa8361336ccda33d5c3b2aa8ae570dcd2e351ce4a351478321884fd1ddc78223a877570cdbea0975c2f22d9c2b24f8825363ce2a3635c270af808228182dd708cab604583612bcc92e22c89712bacaea2638af1707c2b602582e5706ce6a3435c177059c1a4d787ae4dc5c1b1f787c64d45c171fa87d21ee93a96dfdb7e6dc5b1f6db8c1e6c75c130248a160b95b7f6de8b466df5c0f0859c0b0458915701cba22798bd9043c10e2455c0338d8e3a35c5bff2558cba24287912a2ca8a40890b229190ad2a2ca8a40e8a4240d4a8b2928a4e43b4a872a2898a2a15bfb0c582fe58c5bcb2559bc90a1c20e0a15bf72569bc56fcc5866fbcc7e31e89bd1c8db920a5822308880391c5c72221687156fac21208580396f9cdda6f8ce563695bdf08881196f6ce563765bd71cf87a16f4c5fe4a34843212884232a5bcf25686c26f2c72e1e55bc71b0879d6f0c6c225587956efcc763305bbb255893225b5bb71cb876d6ecc95e3048c763329baf0fd85816ead64259c831e59f5ba707d9ba33438e6a33e5b9f32a9b9b3468de639d457b2ad891515dc57a24485756e5ca0e2a68b016e4c1ca08782956e3c2260a25b8b22b851a3095b87251889224689696e0c20e0a24107071826d03fc0fe0418915) (ReplayFast.packedGroup 6 0x7269fc339c810572cc20a1708c6a72c5fbf2f98c257eedc966e244f3172845613c86557edcdca34a86817eccc7615f5fa30339fa214a8e3e34181f57ebc9420499c317eac1d60a583fe13f5fa73168be63238c222d18ca57e8c52a2918c2d7e7c35e1605f9b04d82697e5c9422455f430829f41374c73225087721db82363745f931768655704c1c67045f8f3198d657e2c6d20539bc97e1cd1e3905f8374d89697dfcc763325f7b1aa825d7ddc6c21e44bab2fd8ba97dcc9fe1ab5e937a488197dbc6ae27d87797dac2967d9c13a05180397d8c1327d7c72e7a65f5b2fe8c4d7d5cbfa32e4a072818d91701c49e70184b17d4c5ba0829e817d3cb3a1e45f4b18482897d1de022065f431709e451aac0761aa5f3f2049f3b7948c8d7cdc0fa04b5f3324d82597cbc8860a25f2b24d9f2722f89717c8c20e7c7c1d61828289395ce562065f1b242877d7c5cc121848cc9768dda27505c130829c117c4c09a0375f0f1859f0b31d8cbd7c1c84a3095f031c69eff21f8c4d7bec76e01d86ad72ddcb607a5ef71cc89bd7bccc0a1178ba97bbc8da2535eeb0d685817b9c0fe04b5ee333e9da77069d02041dda60414e1b304860e32f4b0b22c8e191cec73a2c287917b7c10215d5edb3168be63295ed773c9dae6e25ed37ac9c7278d5ecf08982957b2c0620375ec72688bd97b0cb3a1e6445b07384597adc1267ad5ebf7ac9c726e25ea31719ea273c5ebb2f9894d78fcbae78f5e371469e357adc7361dc5eb3070851a07d5eaf2f99d057aac9f22b95ea71cc8915382c1da3825ea339d9c9a09d5e9f230896d7a6cb261e65be72468bbe6e19be62045e973759c1a09a5e936f88dda25a5e8f06c8bd97a2c1ca00e5e0f2f98c5a2535e0b2188285116c45a0645dbb27f86a976cddba2045d9b1cb8791731c89e2ef89262069cba6f8884a76c5c1331a85ba6e746eb2fb889e1fc8bbe2499b8a38b8e3236d9be21ba88116fec1ca0644e6b20a9c4612c4e5772d81ed33bc00233b4e4b2ef9b89391c45613b4e3b1b0870d38dc06201a8821388c0a62224e1f27c89f630f887e1c34e1b24b896d382c1ce00e4de31449e0d251c94637847232588721381c20a7824df72469cc5379c8a2766444b0c49bf90aec2ba1124cab0c89c1109cc95209c44530ae84510b9c2b20b942eb0ac82e90d5c2b60d5468319986811a1c6661a1468b1998689206c7f220648131fc8811253c94e32a427b254827909ac95209a4277254827532bc94e32b4ca72538ca532dc94e32d48df37988dd33acde633a4dc73928dc5334ce4a3344d8b3928d8933cce4a33c4d273928d25350ce1e3504ce73878ce536ece3a36e4dc338e8e352e6ce562e64dbf3958dbd359ce6a3704d6339a8d611afcd661af4df33598e1937bcd6638149873918985000ce460004dcf3918e092e6ce222e6498737b8985372cdf62614dc737c8985237cdce2374dc337188dd36fcdca237484f370884d36ecdbe2134d9b36e884d1afcd9a1af5e872f99e0731a820a7815e83071826f254826d207c8b624e881d32cc94e32c5b8b2fb9b89754c29a7545c831fe9c8137ec05637e428725882856efc95e6ef5bd72569bd51abc66e1ab4bab2008ba9064c80606442df0af82dd0bec2c20be497b255897925cc95625c496f255896d20ac7fa20a48231fe88211d0c6761d046ab19b86a91e5c95a1e5497f255897d1b6c6721b643630b183611e6c95a1e6479325687911e7c95a1e747a325687a1332c95e3324cbb2578cb9330c95e33044730b284710a4c9620a45b832589b810a2c9620a2428f258828d32fc95e32f4cc72578cc579fc8be7955dfb17d9df9177c29a1774cf70b18cf5708c2c67085e7b22f9bb96e4c9626e446971a58771778cbe67785e7731c8c6e2c49ca27498c4179cc1d6182829725882951bfca3a1bf482722e893e1fe81b22f48825342c8a63429b8579bc72e1de4d0b3428de979addae3095e6701780d9798c1c21365e5f25686c22225e5b0c89935795c95624c8971794c1fa3975e4f2fe9caf2578c7672b496b2518969782c1be7825e4b22b852a0358a4e07d9c7230a5e4725481be09b5e4375b81f5722dc8a18e5e3f0659d41340cd0238e8d7218c5e332c99bc5770c94e31a9dc1399ce6a2538e6632a5d232578b2278c4e2b2579d21352ce2a3525e3b31a894e16f8bf232a5cb372c883220b9b9d78dcbee30a4a33258861228c5e331858cc16f1c9620549bc5205c7f22055dbf2549dbd78bc2be1285e133138a262225d5b2fe8c45343c4a275684a5148c5b62f9852225481be22b9e123435ce32549ce178ac1be07c5e2703381f5041c9521718105788c34a58e5d5b01e82dd36bc6c275641fb3798dad07ac1fa20c81e9787dd6e35c481f1fe881d71fc7fa71f5e1b35f863d785c8622218c456ead9de0d29ba9784ce6a35a8e2e33e863a30a834607d5e0f07084d60c881f5782cc662f99e05724c9527245ddf3098e537778e51723c5a606f86327239cc96ecdcce)) (q (ReplayFast.packedGroup 6 0x32a542350894ee0c19509535c8fa23d88e2095847a50ce1ce15f542754095c60ea9591505d516540830650c541350594d653c8322504541754394160c29425543c3060ce950d883c956258a1f30aaa1f1882c0a2036555755595020e39591881c2aa09555b7540943287595b5880c36653b61ff55f953a0e594ed87ec23e12c61f70dd950187cc8fa238825587bca020b761eb01ca115879c1020d8807226382dd872e1ca53461e327b9c49877cb9611461db0829e45875c9ee874c0660b761cf0ef8585872c61e45661c72dd84410bdc9a60bd8039870c0a2026840986ec13651c619b2578962866a1ba865a1bf863909986ee19a257896241191fe86dc5c247061b328aa1af02882f986ac64a534617721d887a85d5b971e29b95869c8fa23d9d15573d5ce5645c132fc9c11348cd2286155cb2be95c9868c91e72c619b258a19a867c5b616c85aa410619b257896286691e2169905d866c95e25885a216b907d456c95625882a9406c95e258901a2578962866901e1709159866c95e25885a616a903d865c5c616f9061864c09285e618f16e9281854c95a258a1512d4cb52862ca0e2956187025a179366c95a257896236690d616f904d366c95a25785c216e923d2e6cb9a36651cf256895e4b085c6473501b447901a860c5b644e617f287895a2578a9e2da8b3d85eca1a0b9617714b84fd85cc7c21fb918d85bc48e097616b23e88e2097615303ea151859cc4e3118a5a749616304d9105857c2e6856ca56855cdee34d61530268155137c1c61719fc6137614f23180e1852c9fa2bb61470549df92c5cb161b387916f7c93a1cb8ade1a8876d04fc13e6f761431c189ea01a86ad84fc9e227c8c3d841d78265883ae6aa444f2e5844d58ce10665f993a0c69631841e1060c0833259361075a7830667c5643590832e0c583465875643841833a0c2964184de13684f9ab5841e106589613f65d83a65e5613b65c83a65e4613784d999a0e497c984dc38e0e6974d84cc37663e612f84b995e5de83a6697612f84483820dd974d844e112666612b12ca1270638471843e126843976e0df9735843c38a84361275ef99920de9a55848e1220e083a665661235dd83765d0611f6d09a720dd99ad71bcb6a71b596768899660dd9a9d846c066845c9fa0b75a671539a651edcffe3ea87b63f561135f2837a697610f0eb994d842c55262961070c8992d837c29a837605b2288969804c5e66e0414b052813e00e5e3f01e80822084dbb24f9d3933bc1c62fb88a2171a05a235e01225a4207086825d010c04279182762358206080808e36e819e19a8ced71fcdc275b9e3d5f9c8b62079c7e2eb81965f9610322b81f17b4c8ae7b460ff086825978fc8ae6e29e3e07c57e72fb97e583ec19683c60f723b88f21605da32fb88ae7d4820a3459d32370819676860f32c88cc6330885e30388ee2089d4227f9d4d83bc79e1e68882243829583ac8b671f60e717b865d838c06e01d8821837c20e0965c5b0d89c22716422382c82920a381d2088426374f8cc5093c24e23c8261836cc663254b2b32f8b2a33060d72298969729cc7672960d3083894209560cf242876d832c2260a360c721888821c660c30fd82957a4cbf27415bfb2469e91087c21e6fe60bf174828d82ec1ca75e60b73098e5232760b30729b8182bc20e0955de72eb9de56d7c5c66d760ab2428cc17a2c1d27a260a7173865d755df2e25c885e2189d557cbc8f223b85ee7cba0a317b8cbd827c05e7c45dab2529da9780cbbe780609b24c8979825c8ae0349eb1824c1520a35e037808811823c5ea331608b17a865d7a0c20a16e9d330719d327a060872fba051820cad63264a2728992dd81de076821a08268783a65d960870d983920e3976d820c3760de978181de076658972e0e0994581de0765ca839a653607f0d983960e39a5581ec3760df9aa981dc36e0da9735289c5ba43a4a232898a22222607322788ae22993f581bc3760e39a3181ac1c207c60672f9a051573d5c632195cd205c67e20560637949c8579acc5a79a894d817cbe62fb92597d1cbbe7d1605b23488ce6e7605704d981d814c89a813cbbe2499f455f9c1c277956e76e29dae78e55ef5b995ee05c97e5812c21a7ec41af1a781ae7206047172a0431159dd580fc5363009cbd80ecbbe30960372318a721c35e772fe8cbe79d8cc5762c53676260337338c9580bc10a00e49872618d8580acaaa71760273008536727845631284a6128807a27b82dd808cb262e2601f304a001806cb22330601723a896d789c52a78960137698dd5803c0a2799600b19d8915801ca022f660032c88cc57ffc5d67fecb226ef5c973929c966e15ff714d843e7e45ff314d9fe97fbc53a1955feb10f9fe717386557f8cbce3105fdf2c787917f4c5367f45fdb2ef9ebd7f5c5ea2ce8cc57f4cc0275685e23138cbe3318bce2879d4d7b4c0d22909ed17f3c35a0bb80397ebdfae00e5fcb14b84f1727c86221785ca7275fc73578d5a) (ReplayFast.packedGroup 6 0x867cad6233619716598f185fcad63234e6b39a9d411d3c74e3234e6b22d8e6985dd5c6444616b7118829854c2be1275e2b78a9d728355ddf2ef9ddd81ec1be781507f16b85a6478505f867905e41f60376ec88cd734c8be7345d3316b81be14995b66e28e2e3909c1a35f9d317e3c1be1499f4b16d9eb67838e7239d9d6e7269c7a05982757cec5b672488da7375d3309d816618e5cf307081f274c8cfa2369d0273c5ebf1639c8d7aec20a1699dbd7adcbe616d863a76f8d6a2368e656e8deba2369e456bdc5a606fa1da6e89c796bbc5f239154d724d88b25354e533948c8d68dd96e5539a29153da366989af61539b2968ddaee695854668d5aef154854a6bb5eb36918c1e69d5ea319c87fe2225db32269db16cbc3be0ee84fd60edaa26ac880e60e58476119b222039b2d417c5a64175e5308482ca11c89b66fa5e371fc892236f5e272c99f75777c9222268a4219f9db376c8c2d768c20a7e354af22694ad755c4b21278ba211c5bd70509bd53a1ce823a18039744c5fe8325c9f24f821a71bc1b20955be72c99bf5677c92a19f9e0165ac35a04b55cf24d95cd64ede5220456432168971573c8b206c9d41205c92220555cb074818a00e505f16885aa41755c722b9e2556dc8ae7af559f0719ea1387c9e238742f70b082f555fc5b2865557701880d955acaaa852554f0d9a079224c8926f9553322b9e351afc8ae7ac466b19a86bd54acc5a73e473f2879c6d04fc73e04f552714b9c9d545c9427ad550b0759f4936bc95e36b4c9322c8c9153ec2a27554273346827153ccc0e3019d4e7448cc153bcbe67779c85539c4b21278ba22f654df19b893e535c1b2208462f18b862218998ad534db065e7875a6bf54cf229889e3fb54c722e8db93f1cad62b28fc552fc8b224b9d3952ccc8224554af2ef9441520c912095444b5909482112993a0ca964d52ac5c2253949b212826d525c2ce84383aa84845671598915522d1ce1974f8b3e287aa1f28f913e2cfb61ec8f89520d64259f996a0c199dd51fc66e19ca03551ec93e208547707584fd51cc52684054432499f3a2064c9f1218575324c92e20848cf32488ce327543b16e851a768543723388da73854233478e7a32b54171ab876d504c9f212c51ef47b9412547838e53754130daa20147bd53a539837654651cf1738cf5456c47e55550cb001801a04b504f87f904e0e383aa553504f539839e53e4a2711f8a2641346b301d89f61ac504f25589620aa94b9406cb1a2c389bd366c78a47b4a273668a260b74d9b27e8a025734a2701c807a85a48f745588e32ef914911fc47e86a847e0ef915a52c94c60e088e111fc47e56748e352c83860dd943911fe1ca2578a26256847e4cb89624269412456942111fd4125108a26167a1ca23e88f6258847e238a19a411857e366896225582aa50d4d9b11ea20d238ca261678876255887a25884fe140847a87c447f289859e8728876255887a23888561708d9a86984fe1409276141901a11d847a11f9d4206f927234280c25054d9b171859e25688fa23da19a47b85820f081365264a27504859e4328a26510a17636685c217191ce508864e51d9471366c59e510a17610f895a25895320f1904d289d0ca289941236694430ee9531366c59e85d87c2366542386e83c252c4d9b256895e36692c1432c59e23e88f6257896286985820ee9442432905e508864e53550cb23e88f616785820ee83c286990ca5089471510c8fa23d859e16083ba0f083c6869843e51085c64329473256949a545956a858831a0c0831e56d54432568962413d472510904d51cc96251095ca4155443432942150dd4be13094ad508d56a1309515432c64e5344a2710f9412167895a23e88f62558962289a1a616083c60f083ba508943643895ca43254372568956171925248c8afa04d9495508c95a257895625890ea4f8925a04d947a13094821939471289c59e256895e255896250890ea28993e2496813685d83ce0ee947d508c43e167895a2558962508907243890ca16f8afa414a1760f483ba54a542310f859e256895617085c64b592b64758afa04da1760f483ce5255413167895a23e88f625789560d38582504843e564854a508948a4b792b61718136475944250d548b23e88f6167834e160941210f9592152895e52294931fb92e5522d59223e88f6167834e160941210f854a508947650d895a04d87ee4ae5477171843e16783de0f3a17647395ca476543b52a943a87a94cd510c3ce85d54232568956258907641b87be41c541323e88f6167834e160887621ea19a406947613f850211d948a104941250894ee854837a51854130dd83860e094fa510a1c68549411522c34e87d950a53b94f20c2a17e55d547787288fa23d859e0d385820f3943651d854a56454772568962418813649b543752283760e1838251d949287a9435543c48215f55030b282c616144df2fc84dd53cd4f2547837e55f54f30dd83aa54954bb52e94c60e394a932ac2b2))) (q (q (ReplayFast.packedGroup 6 0x87fc98e26a8bd987dcbee87f60f30a98659817c98e0d85fcf0bb84fd7f0c05e3aa5f9b06f9f997d1c38e66d5e833048cc5768caea6475d8721589156f9c9f227d88291a6c69a52bc2a64fec93625e50072549da11a6c69a1d387da401851a2fb819681481b2436500741481964fe9c7643a8c5a40153fb0659072319900706c94ae436474f1f6874e1a689220718bee065851a814900606ca10275b9de27ff93f9401cbee065851a81488ae06c9e824b1474f1f6874d3b3ce523094eab040812d39ac2c63b39fcd1d3c69a248874e7ff869a24881aa06881b21d388ae065892a3aa8e6a6f9924211585ca15d900613b5be731694af2b594ad401c2c63fb9fcd39ad00614a91b11d3c19606c874e86e924273185ea10f8506195474f06c892a06f88ae065874e4b18bbe7318e566f980d24a3474f1d3892a06f88ae76185c26f993fa4e48bbe0348e551d3c92a22b8e6a3818c6608289524fe874e344a1d9761ce06401dcc64fe4eab141852e8179f464904e6b4b792c67838da6774469b24887da1a68e6a3aa90067ff90e9401cc5a0708bee4018bae2ef90da70b903279290a9401c92a4019b893aad07222b8eae3aa9d8643a903203385ea83c9fda4365d8778e8e7237095326e28bae2ef90324368a4e70b90a939ac69a1f6892239a9ffe14681c62fb87467f085c67618c5a39c9ed675b8d5a2eb8bbe134844612ba1f685ac93e70ba16987dd5c64665fc307191b222b8bee0339e4a56d9fda4e48bae70b93f9778cd167f05ca76979a320e3995d711c5ea6cc4e6b39a9c464b79d863169ed639c8bae2ef8dc24b1953270b9ca5711c5ea3ce8f3e22ba0f24b19fda033912d39adc467048e69711c5ea16e85966cc4e6b16e81c614688ae24a8bee1d18ad6165a21e82d8e4e2eb8bbe35593fa134893e70b882a1119c4612b4e4319198f91a6c7da24887461a6905287d907224a8c66390859e1789de243a4e4314b8e4243a907224a88ae1d18596048843e194a20239a621324f891539ad4ee5e78bae2ef824639a90d9390ce42880c52a40c5de38849e0d730dcce8805ca74a38a4e44b469b1f689221a69ca614b9de23909cc2381939203480e65a95cc31d1a1f614b9de239081be4a392de730a2232f99e49778c52a7308e0614aa1ba46c5cc31d1a1f644b5ca71f4920d359c92a730469b1f689221d1869a3598bae2ef9c2e490852e87d8e424b18e064fe4d677298d6614b8e4224a81be8889de25718cfe733a21d778c8ae4b79de2571622314b8e4244b8e0646c4e431788c128888cc66c383c62db8daf69283866c64d6724a81be22b8952475820a3818c664968dae44395c633e8ce23598e4220e8c2536bc7261ca8dae48c5ca706f88ae1d1a1f644395c63388e423098bde729a05d88fcc5a88ecc26401e1aa38c469b1f6892288ea23e86e9be622d9c2e720869a5378bca14aa1ba06f912e0828e06401a2423939c1a09a813204d93e24069bf5890c92a8875be714a81be254912e0828e0631993fa1d38d1209a813204d9be64f8623f14a910d88ec52a1f6874687d910d6f5dbd61e7a237053803978dc93e78d5cc3730a21d88cc93e20a622f1759bbd88ac1fa20462271b18a3553cd4f2800622317886551e0c85e1e05edf7b7812d887cc66880445b0848459886c5ea8006217733a17d884dcc28805eb37ac9a6d883c5e21966203165a081469c1be57191a587dc52e172a1f308684567758576127825e2a2c1022a261bb178a01d85fcbbe85f61a710f865d73cd5c64424ff717586552a2c07204b49232a29cf217789223fd92524e288ae146a1ba17792522fba1a586ec5de4948bee0a6820e677a1ba4fc4ff787d8ff606ca1f187fcbe649861f73fd829a083825624fa1f31f9938186ec93e0954ff71779c963fd49231f689224fc81b224f829a82b492317792522fb851a86985de4948bee146892222b8ffa3ff829a0938bbe7809b8a19e8e32733a1ba501a17f316a17d86ec29a08385ee754a0b20a3886222081d203ea1ba00e61cf0839b820a380fa57261bb017871186adcce85f5e3722d9c7d2a2ca8a73cc7da4cf5c0b2179f093fdc7ca484474f7339be224a889a2ef88121d39e352a2cff62a29056438852e22b892a1d1896a3778dc275b903614a88ae57180ce21281ea30981962eb8bbe437893e39a4a8b438892a070851a22b8c1a25a9c9637790de370893e54c9c7e22d8a893fdc7da3fd84f314b81be70294062f99e0613c92d5702dc764b5820a30485e206f91aa5718cfa706826a04c81364f78b3a332890a1e64ff7494851a2fb81be22b8ff62549c0a50185c63169d8673c9ed639c8e762ef9d6e72680421af61a706581b281493f1702d2521468bee06fa1a670292d67d485ba3458dc275b8d5a54c86be136832246a61a706581b273193f1702d25208685d631d85821d1a1a61fe893e702825e31d821a1fe895e24f89162ad874204ba0e22ce885e7df61a722b93f27f680ce46a5c0b2578c767028581) (ReplayFast.packedGroup 6 0x71cc8d225a5c3724789696f5cb2236c483320c9f056f0cb3a36c5bb3171a1b5602d7965a2815a60259df733869b24a859a82041f31a6804207c52d310986393dcc58e7704f5b7469bb218c4d432ad874133fdbee24543b716d9e0d0d3cd7e06bc42618d40433dc852606b804231d821a180858204884261668ad60d3863e0ed8d4235d4ce31809ff9155c8b275941af3dc852606f9f4a3dc804215581ae14981be150893610981fa3388bae3d68cfe065947275b8d72166863d33fc21a33f825d3d6cbbe4934cff11592d201c84ad338c59a2b5a03618f41af24d821a06b95ce06c8bae0979d321d1812e03e9bc24b487ae48f45573dc8042086874633f8f5a14981be7e38ce22ef924e16b8555338df8e24a81be22b9d324868ce24934cff3dc804208687463d681be7e38cfe2ef87d24e14cff24a845608685f215f8c56677a1aa33f59df71e95c664ec0d245c533b166a19d3dcc8e23dc52d31d1845617c9edd3dcc7de24d8f721f492fe1d291e31eb92f1401c7d24bd4f733dc852a1f4913d3dcc0421d1821a3d688ae24a8f722ef87d24c18be688f4f7306f92f64ce8be679291493d6c1b224d825e38ec8b28389db9365cbe67ce4c2f27d89e21c341fb14981be3d6404307e8b0a0108c2e36587de3dc4d9730b85267af81be3658e3a2ef92ca2ce843a7dd890a36c91d23d6cbee16b84523cccd7218e4e3b1499ebe74c8b3a7dd890a36c87de4764db3304860e3324d9730b85267af87de1f4929130bc5267af893675d874a30b4d07304860e8004c2f1f487ae4a140432c280421499ebe24d92d230b92e67779d764a64c2f1499ebe365852673181962ef9ebe3d68f5624a81be22b8db24a688be1b09d324788b261168d063cc8e3a1c48a3a0308c2e71c9c793ccc67a01a9db228e9cd136ccbbe24a81be22b8ce319f881236c8ce20349c79010c5267af80423de8bbe3cc4f7b14988ae2f985b67914f731499ebe1eb92b9365c7ae4b04d071b09bd507ecb0a24d8f7275d81f9238c93675d41fb07e87d2499474b2c78d9625b41fb341852a238852a8908e4e706a1da1679f5239781fa24a88ae3de993a1fc88121d2900564ed2f61f393353ded14a204867e80791e5341c1be8908e5e34188ae07d95c6034913d3dcdd7624a88ae3dc92724a092662efa17e19f99393dcc92a06f88ae7a1a2424ce93063978bbe19fa2293bfc93625b4d5f304860e3314d5b0d99999301cc5a3199281136cbee1438c25114c5263709d6e35695326e2947271e84d21368b96061845270d8ca907cc8ae07c85263578f7216785a616d85ae475925a3bf8f020868c7672b892a160885e2f78c06303835e1668ad682d89be2ef92420d4c1b20d44d5f35781f21498f7306f8555357cd5e07c4e7723ba275357c92a16d859e149869a357821a1159c7615f859a3158ad63268e6246c8d7e358c41a18f4d5f24a85a6167852689f859a3048ad632f8c563268e6235f863e106912d337c4b227c94e5237cbbe325455724a859a155472735b88da758455718c8e7672441f31a681f214a914d09ec90e09741f306f869a1d181f247c8bee09e927623785564d18c5a7bb87267b5455708691f22fb8f7e3dd8c761809cae8128582217887e3018c0e111835e26f84d21558d5e0658d0684047271118725237c69a07c91f209e92760868f7e3dd859e171934631da04a72b8582119885e21f8c0e0d789be155819606c9cc64cc455747c8bee24a88ae30683524cc9fda78099de030867a4be871a27b853e70143532f59c2909ecbee24a869a3de8f7206f88ae0828c6616e85962b5a21e82d8e4e3968bae2ef8bba2ec9c1a3558d62370933209e84da155953206c8a160d49c2e33792fa34d8a4e70741f31a6892a22b874607c845671d93462f98c5a88e87272eb8bbe4cc81b285a84ad07cc69a24a927631981f28769cc234441f31a692763819346319820a24a81be22ba21e3938e5e3969c1a3418dc209a81f207d813206588de1c9872a4c88b3a1e880d21b092f9237c69a49d820a25488de1fc883a89e8c2630a8bae70b86fa4be4e7735b88da2b59d61010c52606f88ae2548be616d8c5a2539ba239c8e7638b8cfa7268c2671e81f22ef80411b5c6d628d5ba37069d026e86283085891589fe27e49d85b64b7627f16985c24d1548323b948189ed33216992c589dc91209762731499ebd52cc9b626b867652c4a7726589a629d4a070208a05781c1be7819129822c2a6822626f03996197f1c06e3aa5eef7f185c61345e473098e2e7069d027bb9e4584ae12a128626b26389923205f7b24f882a70b9be67de62676619a4a0dd9b0d76ec8b27599dba324626308e8915897caaa0d8625b89685c216e9259896d2de17191d5702c5d67028971442c52a14691091a6c7de1a662572d08ae9894c89a774624f146924d892c21a31d85811a6c61e0998699776cbbe586916703480ce4595d971729dda7654b9f2e78c81891c09a03662032b19919446cbee2f99119)) (q (ReplayFast.packedGroup 6 0x3c99c363169d06375859e740a23e3298af649381b244a524f33f8672766512b83a8cee1f987c24814f2706f8be62288cee2d0895270d86e63779d6e73c4e6b031881e1a98f122078be62289c3606f8dde75b95c625480c62d0896618782661d386e61a985ca14b845a115857613b8dca06a8e693c5c35a77f4f1314b81b237246a706f9e8633b8be6259861e0998b421d389521a986e647481b283a87e647146a706f8be6259861e0998b421d388a22549c361b98dde75b8f122f98c5a2289c363759d023298af63778dc23769cce741859e24781b2116852e250843e3c5882a12c82be19b86a53c5cbae3238c222af8a3a2e046a72509d4620a885e21886a613f82ee7eb4f1306f95c62f99e051b9c8a270d8dde3708dda6f88dd62ef8c22309852a1b94cff1fe895a1cb8b1633f4ecf2569df5372c456250820612784a604aa1ed36bcdae6c34d0b7d88269224c72e789481f20781be259861e09980c62d0874e2288f26224922e1f9851a7259c364d98ece4f048932078f262289c363769be244a81be3779d6e57180c6342889283a87e645c48932289c362249c96372489308689423c48f16493889219e87c248f913b256872e2c59bb62b78ada73b512b24788a206581b278a9dd28934f27116852e20781be259861e09980c62d0874e1768f2681184566bb85760b082ee0d6912a3f39dfe87c512b2289c363779d6e5718eda00e812a06a82053c9c0c620781be259861e0998b421d388a23429c363779d6e5719185342c0c620781be2289c363758dde7069d6e5718d0a09a820a44e4d0b04c81367d79195207cd0a259861e09980c62d0874e2074ecf78d8ddd207c1be2288b2217a843e800a22e1958bde14197e62078f2a3c99e2a83e8ecd207c8a21f99c363778dc275b8c265718bae2ef912a20791215f9c1be228820a5f99c367388dde16e910375b95c644057e708281be228a08e70d9ce23758dde16e9c1a75b826a571a161342e1ba031c96618782661fb874e031a2368a48d0a33b81be2289c363779d6e85d4d0b06f92621f9851a4e697e64ff8d0a03391b988dc1be1fb80c62289c363779d6e88d8e065719fca44c62372289c363779d6e06f95c646e5de71cba2a1469e0ea20781967794dcb3779d6e4694d371d8879133cc14288d4a3f6c38a136c683aa66147f7250890e08d877d1f8c2f210346e724788a21fc9dd22248db601589ca28486e619aca561a084d73628dfd080ccda37240c72289c363778dc28ac861e25982668b380c66e287ee1d39c7648940c78b388a270d8dde75b81be571861e25982668b1a2b2175a04a11180c62eb88a270d8dde75b81be5719c768b481b270b87e243f40c72ef81be2289c363779d6e3708dd63559c1a25487e62fb851a54c86be1359e2a32a8a3e03180ca34b8d3633c819e1fd820236d826a04d86698b4cbbe2289c363779d6e06f9cf18b3c8a270d8dde370a2b20868c7625789428b3a2d68b49b8a1fb92461fe89161cb92371f092358b4e2b231da2d62289c363779d6e06f95c62578bae1fba2d246762d78b388a270d8dde75b81be5718dc239287ee444629f24fa29d8b4c94208687fa8a781b21d788298b3dc768ac62cb38284fd8acc1be8ac861e22889660999c363779d6e57187ee8b1c74e45f445b06884598acc7ee8ac62c31e8887e33162bf06c88298acc7c21f9a2b24ae92928aecb3a8ad62b3228820a8ac872e2ce879a04c81be7a5de9670d62b3228a2b270d62b71cb9f758acc20a3779d6e3759c1a06f95c609a813646362af1808b298aac90a1de4cff6f78cfd8a9c72e2c5895a1b0873a73b8ade1a49bb573bc9be6fb9ced8a8c9421a3a0ea08f8771823dfde21f8b1e8235fdf1cb9fdd8a7c1b2081629b09e87718a5ca5e1c562934898cee4f4628f14a851a440446b11a81917bac22a7ba8039739c5f273955030869501863dbb286391fd8a2c37e6254df337c8d35860c5a6860628707c91797e0df8235e627f586987e0c1988d89ec1c616b8275349cd260b562770b282c2140507f16d907d894c5a616d929918ac62218a98b1890c62e63a623f0b282c615d623b71d921d88ac376629621f23b8cbd86dc35a1045d3b27d89f274e61ab27d8ae5867e0ea125881d85fc5ba738616b2678ae5369de0e3699d65840c90e09660b726c8ae56e9c1be6e98269820c5963264bcb26f8bca7bc5ce32479ce11d4cbe631687513b3d1ca72592a11d4de021d48ecd78ac91e78a603b0268039807c89a80e5f6f7db87717fec9267d2cbbe7465f3b1809bbd71bc93e71b5f072289c361499edf76e8de9791c59a768c42618f4ac72b19da1786c59a63e5ddf10e863506bc59a06b5dbb1668426786474324d9dc503fc0fe1d04d1b065a05109bcd1a09b474b1d28b1e23a88ee1e4887e32e4db374a8db171ccdd671c9b9d76cc8a270d5d67249a251758c8662455d332499d19734c6028125cc31499c8d590c9325909d991a8c6a252f5c9b26f8ada71ec7320d78ab9) (ReplayFast.packedGroup 6 0x4aec20e0a352b34ac92ba0e383925ef52bb4ac978a0e9a1054acc3aa0eb83965e0483720d92b25cb83b284152b30e7a00920dd96e5d0839a664432720d832e0c998dd20dd8be0cd98ad1e3c8361e38dbd493cb8a2e1923f2788a81485c9360a9897144dc29e6e051231bd868141fc5a27734db349384a5292ddae54a46977538db1050c14225982660aa86962fe9fd6292505f0869e513f8d07e4174e1f2318e1d205c8962054fdb1469c7d3d2c8ae7e846eb07086e9395c89a7f64e0b2278e55292c1421a5826625982aa2508a4a38287c22318bfa17a8cc632f890a31b87ee3f78fda74a869284f876d382ca4a1f087ee1f99371342e1aa1dc4a4b09989660aa81421a5891b2fea2191a5c8a606f8696082891a2929bce04c9e9532bdc1a3759c35292de0629287c27584a4b781814209989660aa87c23f98fe217aa01a2c8843e8008c722e18ade74f491b050826625982aa781891a8239135246c7c21f993751a5c1420419e061a5a2ba1f092bd1a5c10678187e64a54143292891a0508696868820a06f88261fb93fe6e18dd6706826a04c81366f393e91a5c91a050a1a21fb87e64e641432468a4a0418d0a524921609989660aa810625088d61fb91223d28f4647692ca1cb9bce8ad85363009b862bd8dd632b859e05083fe13f8e0a04a8695485c10677991231fb87c24ae4d0b246810634250f70339121342c7ee1f99291246c91a3759f61246ca4a09989660aa9c1a2468bca08281be3429f5208281be876826a167813648f843e14d8655246d39e292810648588922469b861f092b1246c26625982aa06f891a76987c24b0491b2298dde75b8dda6f8891a141853607d80ce43d491b2318a7272f8c4221f8c022eb870e24691d1485c10609989660aa8a4a1f9921552ac85a7bf539f2098a49485d29a76992154bac5367e452177fd91c52f2c20a7409c1a31a94a9292c91e2928dd68354a4b78192160418bca1f0a0fa7068a4a6f3813285887ee4b84a4b781896681c9c363769cce2478a4a72c86e6503521778181062f287c283e9de644dc7e61fb9395292dc1a48592e285480e62a18a4a44d4bcb0419e0688b872e2f29e26247896681c896a3759c1a1f992174e79f424a54bcb781810688b9de6485826625982aa2f2895a1fe894224494b214b845a06c8f26097812604a803a1b4873a2e78c822e984a52f2dbde1fe872e2c589423b3823208d87721de866e2b6852e3c98bc9485d2ea08287e64859b9a4e7622f0419e061f0a0f987bc136858c20a06f8269854c0d24a560fb4afa1a24fb52eb47788d64ba4ca70718ca5820cb3a5265c732c79c716edc5b63169bb670d882e25397e639e5bb716d9bb5251c94606b604735a81ad80cc5ae06b5f7f2b78b8d526c6027df4e67236a03235b4cb33998d6932bdc1a7408cae32c88da526600b0e89735292ca4a5b54a632988c4d75cdd7207b5e2b661864e65d5ddf19d866e1df5d631fb93e546ec0d245b4f131669ddd372dd3670d491b19e8919041c10622981be09989660aa85d671d8c7672a9e068069c363779d6e1fb925e46d8a6f0338a6d329cbf26e74b3729c87152cbc8a678a410709989660aa9fca7d8826625982aa78189423728f1214e8dde75b8dd67409c1a173a23e08681be22987c21fb87e6041926246e9d6229bc51207d41071f987ee04186a63c29212256872e31688c68ad8af62cd8b2e3299cee7498bde29b8c49758c0c203391963b69172256872e231a2b61b08b362cb871e29b9ced3c4cdd63c48dde75b81be22980ce07d85121fb925d3c4dd02706911604191bd372cdca75849ff27f876d372c26625982aa172821a115857e31e857614b84ee116a23e10f82ee0d69fee3728f1206a803a2658bda343600731681365675d6309989660aa9e067585faf06f8275758dd627d8c8a670d5d6310f85ce7fb8dd67069d027588b267d881061f093ed758c43e1739fee88f89427eb9d622429d9a2c586726fb8ade1db89ea2e05faf10f85ce7fb821a2509c727585f631f09239758c7c24fb923a235c91e22988d571cc95a1cb9d6276647e317c87e211b543750d81be2288be66e89c717d7c88213f5ebb06a825d7abc42677d5dff29a9dfd78dc8621405e07099896603182a977fca5e26f5df714385ae18e411b1cd8119774c7fe8025d470e09a31325c59a3255cf306f85267ae5bb737a97e735f81ad51cc8a27ab524f801849d48dc7c24bc512b1f987ee4bf51276d29a5a0dc9ab11fdc7f609751030bb9aed3c9c2ca8544e6b1cb879933bc1be51c491b2468811207c80620084711d3c72e75887a11b9cc662b2a0811a9c7ee48d40c720780c61a981be7a1896618782662d0874e22886e670d8dde75b95c644946e7259861e0998b421d38cee2f98e6a17281be259861e099874e228895214ba1f206586e614a9e291b9c6e645d4e6b33b85ca14b81b287c4cef06f8cee2289c364408ddd1a9c9422078be6259861e09980c62d0874e22886a60868e6a)))) (q (q (q (ReplayFast.packedGroup 6 0x213402f008802e055840915ec57a1624abb23b8ab9823d88a0cd985d7dfe12611c84b200382dd448c04a4485f0b29a9f7d6e9c02600d81de7a858a3773964933fc8a629bc1c229b493b24e8cfd625c43e8294cab2798bda2688a812e7c0ce0829ba5205c0d2205475f2788b6a2b944ab2e78c822e984a9023c0761d79ee5000c2b603d808e00049d30c889d12b3c05e89149d328586f601289d27588caa2b3a159618d8620e198f9618df0a6188abe5c19c4e6288c86625605b02780d97f6c30a285809685747071c180e5624c186877570762497125c183865c75fbb618987a0e1986d7dde0927c2c3aa8a25f0328582e57adc48e0935e5f2dd8ae970bd89a0e098ed624d892627838263c58930eca08d48bd22e4ecd3b2624839a0db9895624d7120da97054ecd22e624970a0e098b14acc9aa2bb522f431922e8b6836a4ac53671b780dd48bd0c662498620e39895431e1ea431922e627836a63c522f0e7837262550c762498c20e198b1114cbee11447237d987213f6c61e48b9e1a0a78fda431522f4f29db24ec93c248b87e64d953b33779d6e4c78dc21499186571884a807522f06c8dde370931e2599c2e2eb9b8a524922e2f793b26e7c2aa78653b322d87fa0759e5e1f093b13f6c1be14991867919e1e571483f0708fd920ec83e20e9b9d39bc8be8059f75210ce6e3448c6a2109cc979ac8c67c05d0720b81f570adeca037805e0945bfb2fe9ca230f5263143907d497c89a494cbbe2f99e69491c5ae16e9279489dfba81652132ef9bf947dcbfa7c251db2fe9f0d444e0aa8b050576e083d60a14f3306f85267ad4f0b06c9c290d3c52679141ef44481ee47d859a0d34ceb75b8f310d3c1ee47d84320d391da33a925214780ce18f8d7275b81ea0658f0a491889e07d874206f829e4154f0b07b91f610c851e110882614f9a8d33ac1ee47d84327d88dea35f851e18f434f07b91f61648cea0d385a6415829e494891e229896a37a8d7e4448d631478d610d3ccea07b91f61648f0a0a7925224788a625a834e37a4f0b415820a07b91f616481be109826d33ac1ee78691f51a9ccea35e41ef3c1905607b859e1a992623c28d1e39e92124948976783925d3c2df423c2521307b859e3c19056738820a3c2c5ce47646a717a81ef3c2922607b92520a99e7e7f6921107bcf0641581be2299c363779d6e07ba17649741ef07b86a64984f0b3c190568b981ee498861e259892249786a72fe8cc62ce86a507bcf0641581ee0a99252050a2ed07bcca23c1905606f81ee494897649781f287d922679f9212792911107bcf0641581be229891e70d9cb237791da75b87da489894207b9dc51a9c9761a992513c1cf0a3c185e674192520a69b828bc9e8a06aa0d28bb62f3179829a4ae9d0603ea0de25092528bbc7da48941ef06581ee0339111741c20e3c18f0a1799d058bac20e1749d058b9d25225d81f249762e3231871d8b7c2ca0b084ed448c9ca44861570898c7618185811c0c87221688822198a221c08a7d0b9c2e68558a518b6d89262c837661962d778181f11d3c95a250874d332c6160548cca24289121e888820a55e8317886560f49e816ffdc222aa9bfe0d85cdb1439cd98b4c2ca0b185898b3c20e54262c74c5909207c93498aec426107842e45462b35c2815a58162a30c282d585ac0fe2455cff262a169102c2c20b18409653c5f673f554f653a07e5539a1d653d962664837265362936c3999a0c09a09890c00e11c60bf6d58c1e6d05dcf0cc831a64d42a30a8a0bd741c2a224da241572c8a6741428b089828a4ae81aa77395ca096810a83d626f174829a196624f3728e5d869c5e68695f2f17b829a0839f2e890c256837a23706a9dcd88bdea626f622b0a79ce9886c8c2873c9360a78971728dca231b9f557e0c91e2299f8280261637819e19854c1d644d612317f857d7e8c60a7e8610f1429cd9842cbe61499cdd841db4e666a0fb0df9a5d7edcade26f5d432f389e2310462f1999fb518ae24218b862a6355be7173836134ccbfa3314ccf6f9882a750876622d86a91abc9ea1ab4bc32038cce34c8bc1830d87e88a98f9824d8f20dd989d823c38a62540b702e82fa02d8889348c3aa63042d734882d5632d2fa1ee93215fdd8ca5fd815e5c8584f006800a036572b843a1220ec83865ca4053014805a61360731c280e581ac00a0b7601b2448295802c50a41f5ff7142a069767c8aa7675fdb034a26d7f5c5e68245fa3075815272dc20e0a5481772d8815399c8d23995eef2fc9eed634d90684298d17e4c3060ca99e97bfd6c21bd9b397a5c6c61c65e5300c801604b52c300b801204b43270c992c1789c6060899f0a6ef88868305de72d58b4e6b55dcf08fa1cd76bc9c628586fa2d68a55758c9ca32a9d4f1a09d3f3628d2d4acd86e0d9989520dd2b220d5baf0898c766eb9d4971fc20e71b5bdf2ac83616f3c9620839dd16e6c84a32c572f2ef8f79524c8ae1498c254e7c8c23bf52c3619986a0d09875) (ReplayFast.packedGroup 6 0x22d94dd210cc9212694bd1ecc8b253745ef06e893675d87ba3d841ff1e381fd162c0da1c441ff1628bfa1ec81fe15081ba00589b600d80263df884217ba0a234c891232d84720368f0226980263b482fa03396565b184c65a34cb714d9fa9210cbfa25788421ee8faa80f894b1f18ffd210dba623187ba3ea458b162878f1f081b91cac5de3c1458b1ec884207f8f7e14e81ba1e3858a0a685e6196458b1ec81fe3df81ba005803200981563ab81361628f021f18ffe80f80de1ca8fa9210c9262098fed1e3c7c2402458b2fc81be170820a31a894a7d08d123478e7a32d878e20994ce1628fed20ed4965ca47b307f87b225da21a3a347b306e87ae09981fe06e801600c802604d815620e897679e80de1ec483b25d8f651eccf621cac0d257d434f32089366f341ff0d387b239785aa07f872a147883a0829ce23b4483b1ca851e39f472b16a85923199ebe18c9cde3ab8d7a20b8dc907fc7fe150834e25581ba24d94b207f87b23978592319894a00580263b1872a24a883a39f80da03396c120ec5aa210883a36f4ec71ec8e863a79ebe1478ec53a1c8c26ee4e5f3ae9ebe1478ed91ecc9b60d3854226b8c8206e9bce24d89421ec87b740287aa3f347b306e834e26d854226b8c826f3893e24d89421648c6619b85aa1ec8fee3f0a10e3c0a1762318faa19f860a6c847b316a89b615089ae3209bce24f893653389421649c3637a8d7e18c851e1eb8ec50d3c34e1ec81ba00c8026055859281547b30d387b24e78ead1eccbfa1ec88a62479c363769cce7468bae14c9e162fe87b219b891e2299c363769cce7468bae5318ea614c8dde75b895e00580267a888c63a68e7e853851e035969a20381e91ecc01600d803200981de51f87b23a19f823ab47b316485a60829c8e738850a3c0434f26b89961f58ae61eca21a06e834e1f58eca3979d361ed9b863c047b72278bfa85788c670d87b53b2c9261648c663268fc63a8c66e19d89421db47d72fe80e91ecc1ba0d3850a8869f822498bfa41f8d6e73386e603a8ffd0d3e21a0d38fee2fe9f823bea15e23187b23e6434f22e94dd06ececa3fa834e3bd8fe625588c22fe9dea3cb947e06e87d63da866e8738ea26e99cca3449cce53585323f49d5a2eb9d313bdceca3fa834e1f58f6a19b85263ed8ea23e48f2e0a7a2ce3bd8bee5359d953e4ceca3fa8f920d34fb71f58f6a1498eca3fa834e7af8f2e3e4cc763e2c95624d821a7744ecb0d387d63da8eca3e28fd23e48e4e3968e627408dc235f952a7dd8ef63f98c02230a15e3a885b64b44f931f58f6a1668f8a3f489267218bbe3f9834e230866e005802624d9d766ee8f920378fb6034867e5b34f8b19b94d60d34ecb1f58f6a1478ec90d3c7d63da89ae26d8fd62299e523fa9c363758dde7408dc254a8ef60d38fd250d8ea27dd8fe6300994e8578c822319bce2508f897ddc5262f9a01d50dde523fa87d63da8fd62299c363759d0254a8ef616d8bca50d8f2e3f9845614c85f26bb85763b29f0f0ee859a147841a6a3434f7948fea1f58f6a3f5834e3a885b650d88263f9434f1f58f6a8729e523fa8fd62299c363759d0254a8ef637a8d7e0759f0e0d38fe57c3c8ba3009ea17a1c58e8425e537a187d63da9e523f985263f588a619b891e70d8dda37a9cce35f9f0e3cb907e7468ef62eb8bbe3868fd223ba2bd7c3cc76293893e3f49c9671d8ef57a1de523f98fd61f58f6a8588ea1794cfd67a19e523cb8c762fe895e0869dd22509c766e988c63e25e873f59e524768f2d794cbfa1f58f6a7948ea27e08ef685788c61f98f91794c7d63da820a1699ce177adc767c39ba5765cfd271fe01e2ef8e327339d31293c9620899dd11d4cbbe24788a21d447d72938fd61f58fe68569c7e7278a4e3f587d63f9a15a71f821a765819609382562509e51765c7d63f98fd22938fd6484c8a24845c7f1f58fe67658ef62fb851a7a18ea20a69c7e3f48d1a77a5e877658ef63cb85ba0828a4e7388fd577ac7d626d89962f69d9600d847200596d30b784ad293c7d63f9866e5358fd22ef89b62658bda24d82a600589a60099f263e48eca2a080e229380d65b45d977658fd614b8f2e1f58fe6177a15a3a881be7a1a20e3fa5d973cb85de3a89dea1f58fe61788e063fa547f25588c27a847d72098fd225d8fd614e87d63cb9caa3fa947e3a89d0a3bd9d96041a1dd51fc7d63cb853a89b4fdf7dd9fb91f5c9763f5853a1ff854287d8ea2258829a083a28a52c89423ed8f8a1f5947e3f7628b17b865987dc9763f5820a87da17e3bd61f725d8fd68688fea14e85e21968142877c7da3ed6177300a15f25881d67a8615b031829a3a852e716992e5849dc5663660ab2508259575c07a0b7415f05795d57a4c8a67a44d0f78b8d0d829c86217991357bac1c27ba44531148d71787de1e7675eeb03488aa1428ceb33a81f5540d5027ba609314a96a533bc19633b5deb0a99de9360c1c23605d130549d11760c52e765484f22a9d81162c7f2)) (q (ReplayFast.packedGroup 6 0x250893e364427765f832264c41ff2768bc106ec1ba07f9baa0d0833e59341ff06e9646675834667c41bb06e81fe0c483165a741ff06e96720c89a9106ec30e0c7831a59f41375a9830666140e321b8915031cb3a33240371858b3a0549111009c4da00d82a209981fe30681ba26d80322658026038858a09d894205580c640281be2f9813619b87ba3ea91a62f6875260a466f14a8ed1162c1fe0a880c603882a23b681fd038c1fe30689b626587b22f682a60389925136c2a209981fe30681ba26d803226580261e384da3df87b22f68f6e2ef815639f44db1e380360a881fe13681f23f082767e39009136c0363e28c760a881fe06e866e005867200987ba7e3858a3ec403700d878e0a881fe06e8f3e07c8f2a79e87ba3c8434f22f92150a8c1fe00d84da22b878e3cf82a208389360a789a63c785260d3950a1ec8ee63cd8bee73da04d0d3c03613682a21e3834e3cf49a70a880361e384da3cf893608389621ff94fa52c44db1e382a207f89a6136829a1779d7a3c088622fb851a5378fee346878e26981fe0a884da0a69d7a21894de3fb85de3c0a0d23f08a424028a4b14689262fba01e8858e31290c29a17482260a39d7e6eb44db269878e0a881fe22b8f7e1498a423c08bee29d84da3fb8bbe8078e2e38c9d02733952a40282764ce8fc1136c66e24f882a2938bae31d84da292900929dcf022fb8f7e14981968148a75290c1fe1e389a63df85260a881d617d9dfa29081967318a7706c8fed290ca42537885e11585760f98501290cc1a00589b62658bda11596d1269c2a215382a20a79d5e0a8495f2fb81c236d494b120848620a47bf17d9d151edde2685542a30a881ba1f08ead13ac45614b8db10a8c7b20a88e8e07f80363a28ea62ef89263e28c5631d8eba2f985268078e327338c950a8c0363a281fe1ec89360a98ea67719c0a22681963ae8da62f9859e813850619641ff0a889360a89e9e07f42a31e380363cf82a240286021e380363cf81fe0a891f640242a31e381ba252878e13a8f7e00d8f3e17381fe1e384ea3df80363cf82a23ab81ba00c8026055813600580267fc8f020368ed217180ce57c44eb1e382a200d8f3e07f81ba13a845614c85f26bb85767c38ed113aceae8018f010a8c2a21e384ea00d8f3e07f91da4028c5a6538f02194c59a84344eb88681fd0a8c1fe886878e3df829a1e381ba1f1a1a63ff427731d895e19d87fe0869f9507fc1fe00d8f5206e821a09d84ea04c81360a88eb513ac0363d4827617381fe3e28c7640482a60869d823c3803200984ea0559b82153c86287344eb0a88eb617197ed09dc1fe00d8f5206e8f863e28c7640487b23fc889e24d821a09d8eb60a79d8e3c3850a360427704d81be16d8276706a04507fc54e06e403700d81fe06e84ea153c7c240044eb13a82a624d803607f81ba75da09a3728fad00dc4ea52b87b600d84ea1948e06402854e09981ba00c8026055813617a98211edc0361ed81b9194c03606e86523b18ffe1edddb23759c1a87b475319b8bbe8af8fed194c4ea07f87b226d89962f68652038c7b20a9893600580267c980e2776465313a82a616598f5153c5ba86e8f0100dc03613a81fe16586523ab82a6826854e3a74653319866e6f68bae2ef8dbd153c66e00589b6265802632687b23a680de3a98bda19f80d22ef96c900dc03613a81ba153843e0a6a0e60a685de083896215087fe52c893e25088ae179865214187b61d48f023fb85be49447531ef85be3be87523bc47bf49487aa3ef45ef0a6a1a5153c4ea829a1cd00dc4ea15087fe00d895624d854e53e8ec9153c1fe13a80361ec89b62658eb23a98bda2ef854e3a68a762909b71153c2a617b403706e80363ab87be3ac403707f89962698a7a13a80361539d5219b801600980da8318ea2705454f26b89962b9403713a85de150803626d84720a6820e25889ae1ff899652c89422b88c924ae865e0f08fc61534c9317984e917bde7e3a78eb226b89b626587b22f68ae23a98bbe88044eb1e38cb63268dba13a88b63fb85ee32485262499f4a76e8e6113ac5ee324852606e80320098f72402895e304a15e7a88eae0aa815616981365fa84ea5fb4dbb3248cb617b878e3268f0214988ae2fb866e4988d7237084da8078bae3fb88b636e4c9b19b801619c8026162c8be1624c9307f85ee326900232d8c923fc9b8637a8d7e1649da21478ed5326c5ee07f8cb606e8c923fc89263268e4e3989c1a35f9d2e3ad829e7c8a00a3c34c9b24d8592319866e19d8c9a2af876e3974edb07c8fc13b2c20e52c4ec71f181b932dc1ba1ee8cb539fc13660a4e5f1eb8fc9372c7a63f24cb732d85ee07f8fae372a2723a64dcb07f8fae0a79f223bb85a237286166414dcb24d9bce3158fb21639cd932dc5ee32d8faa07f8fae1648c6619b9bda2eb8bbe3448f9936fcd123a94d7b0759cb5347da5e6ad83726d34d1306ca23132dc7ba06e45ef17b878e3df4b9f22b852a2e7434f26b89b60d34c93) (ReplayFast.packedGroup 6 0x169826d15edbee15e89bd3b3df8a08a8ecd44dc61a3f89b313f1c5b23f1511303996c143ec0ce64e50bb033851e07d505f08985fe8b49f6940adbee88b50132ff9d6a6fb9ea5402cc0214c8c49400c50a147910d3ffca5a2e24ff37158ae53fbcb267664feb75aa1653f9c5b216a91d53f5c3ae5c44fd370492d53f3c7761de86927bd4ea724c8ea53f2c3c2697481b81888193efc43a10c91b53c3c93279b4293304861251d40c718580c682c80263c340c718580c605488860a44fbb3ee9d493c7cf1e6ad4cc73318cc2221a0193eec6062219ecd340d88262f83225814c0b6a39a9e13099d91a9c50a3409ff518fc51e033863e1a9818113dcc0a13d4f17242890e15f4ebb54981ed378dab61929b3132bc5ba7114bf323b890a1dc47a305c98ad1b9cada7ed452327b8a02312428b1e8802507ecfce14893c20a292a21b990ba177921e16f8bf207e95ca4ed46e70a292a214893c207ea1a24ed428b32b81fa4ed8eba4ef86e63ef8fba37890ba1749cea82e9d7a832921e1f9935676c8dde3709d6e0a29f6654c86be0938a3a03080768314ebb3ae8caf4c381fa4ed86e632b90ba73a921e14893c216c9e913aec53a1b98de23ae90b9378c5224f081fa4ed8de2235921d378dd821b9c1fa4ed8fbe3ee86e63f2930e0a690ba7818f151b9c5224f0921e2fc81fa4ed8fca4c3829a42e85c657245233f490ba148930e1b992a207e93b672a93be247a0d63779d6e3708dd635588a2175a04a71d84464878bee54c8de245d46e73f593be3f490ba148930e14e81fa4ed891e0828fbe3ee9ce2835859e3769e7673386e53f5c1fa4ed891e3f490ba148930e76c8dd63769c1a7339f52487a1ba1b9c6e64ee4fd33f2930e3ef8fba7cb4fcf3f2930d0d3c9360a7897907ec1fa42e829e07e90ba7ca9356083893687388620348286586809a70a41fb45d834e4ee81fa4c389764ef82a60338a46485961a81c99110d3c34e4e881fa4c3874a4f08fd24d58fce06f8be679291753f4c34e4e88b2639b434f07e930e1ee834e4d54fcf25d93bd3f2ccae42e8fca4f080364e88fd232b90ba3f293c2185854f153913532bcfce148c1fa4ed88a632b81fa4eda1624ef9d2e3f541fb07e939e4ef41fb14881fa4ee4fd779392a1148cfd633885224f041fb10e8f3273c93c24a881fa88e4fd789c92a1148c52245d4fcf4f08fcb3f385b216d8fca48790ba4e89d8e3f4c7c24ed4fcf3169176212c59a06b851e03388493c5d3be3b4c5f214c845a3b4a1f23c59d1d3f2c5aa16c85b64a8921e85190b93f1dcfa1429c89212dcde35c884a20b9e413f0cfc23f1998e0ec973d3f1c3aa0eb97b93f0d7d266a83a66cf4fb70c296453ecc1f240d4ecf24c8ecd3ebc2a68264fab796962d3e6c30a67b4f935b0999a0ce9b413e2d7ca6d38f6f0e29a5d3cacf2a0bf83063db458723c85853e1daea66f832a5b84f7f3df8f860e383925f14f8784e9ab13dfd99665c839a5d24f6f59d83765964f6b3c79ab675197953c7cf1e697839a5de4d5b7298f6a3569ab53dae06e0da99753d9c67219d87920094f635538f623d9836a0e799593d9d96e0e199453d8d54e81f83aa68d4f533d48f625df839e5ea4f630ec839a6a54f536a3979e0e89b053cfc4627184f372c68a5e2e24f2f0409be53cacf2a67183666764f2b0e383766704f232c980264064f1f0db836a5f24d43350953a51483825464d43350951e0e69449350c36e0da9461346cd1a3c78f220db8d413c8cf1e695839a5dd4f1f0e783a20dc976d3c3df660884f07618989d3c0cc0278584fd3becc0213f4a232888a813bddbde2454ef32629ec5303c21a1604b332cc8c0e5264eef3bba08e6214eef3bb98de0c098753bbc30a0c798693b9c0d24084edb1279d56095801e4174ed71fb87da45f4ed311582ee13b4ecb1478c713b1c1d61829f693aec5d21964a431818a4131ccc7243e851a4554c731428526445426331b8c7274a8261154db321549af13adc2c20b18405154c55269742e728589ce0b94eaf3ab96493acc20a85f4eaf3ab9a01342cd0a2ba4eaf0ce99353a9c72e7be9e6d3a7c5fe7da4e9b2aa8aed3a3d10646585c640a4e8b52895be20395a1352cc8656c4d3f34f8d4a6244e7f1358a55397c9ce0c28a162954e3b1b780e537cc3060b549a71bd89a5372c906239825d1ffc05e1ff880603ea03936fcdbe53d83865364dbf0ea83765484dbb52781e65074db72149d85364ca1a8618d8337c8b01350c36a5ef4d1b3468d425d983865e04d430ec838a6874d1b5e29a2a0e09aa9332ca764c74cb71f987ee4d74c9b1fea211325da166dc83225b84c934be930278190812f0c9427db4a7b1f787ee4d64a773f693d5293c7d24bf456715a8565290c2267ec46871bd868526dcc768ab49a70129d611ecc9261ec458b27785891d7ca9e1d747e30458d41102c40a1f8492f23ba2a91ecc89a780478f0719eed1d4cc16739468b24b8e3919bc5b66ec458b0168689136c2f213f42a3))) (q (q (ReplayFast.packedGroup 6 0x6d39ab617b8d1d2bfcce224d9d7603996c2086958a564841610f8afe2dd9c564e7834e6d086fa327a14a3e44c9f45b902245c8f3244f4aff24d9d7603996c20869b4e3318d9668283ca0ee85766978afe7098c9e6ce88426d591662038e971209849365c3060c8831a6669b426c3a1e285b4cc73319a5e0df838a66697ca8789c266d09efe2b5915d331cb420ee83c20f18ca7682981e6d48bdf2a48b291d2d49252646bb52f97c917bc3960e8999a5f2807265a45df6ce96c268289d26d045c70e59ab516fc3c683e42830a0802e16f85f677e85de3a58e420f09d1d16fd47e0a0802e17b8e9617f8f5a78c9b3233885be16c92221eb923116fd3ca1eb93e10a0c02e51f946233882826ad85ce6cc85be7f285c518fc05e09745c718f8f5a29c9b4205b981e1d285c61ae910d1d2d1b21aec0ce0cb96c2666867f019a24518fcbde1718ca516fc2826ad841e40c428310f946107fd3124cc867e4be40eb1858b22331402f00b874a00b86ba03a81fe1829b3217b81d608382963a581320a09ab610c91b216a912d0a0c41616f85aa4a9828244b45bf4f291b20a0c12218f41ff03a802e1ae81fe6ad842607f9ab617b934649d91f216f8d966cc82826074d9705998fa0a6934649d91f278e8e7275b86be4d088264cc889e29b914d07fc43e07f83d66cc8d963a541ff10f981e3a58d9642290026cc9b0e0f29a0a07f8f5b03996c23b9c0ce53341ff3068b421b78a726d08d926669c26124848e11d9b3a6d5984a6bc8b9607f4e974c4914e03381225b097ca3a0d84e76d42830a098f903ac6ba341802e1ae80ea1f58886754908a1f591f24d0851a41447cf6ce92165f246bb00b86ba1d2c29e63e46bb1d2802e1ae80361f3933e4b5940616a9b3218292d65018c6a4cfa10e07b47cf1f39fa23a047cf1f394d53a0c0361ae8e823659b326f183da10e9ab51f3c7ce29e4e831f79311365cfe64b785a2496474b1d2891b4f187ae4f7474b1f794d91aec29a63e42730c19a0900bd49624694624e7946200b86ba1d2893675d8d9609c94c64d887ae4dd42733a087d24ab82724aa4e8375d929689482730828271365c1be07c85263658a7509cdd762c9896e216879e04c827205f817a5b0a09e5f2474b24d9d764ba46bb24d9d7618dc0e611496c100bcd0600b44530338ee500bc02e44d9522426402f518893675d8b42328874a2c880266d484522308d3216786ba4ba863600b9ca26fe9f5a2df8bae1418abe80d86311aecb2234c859e230874a4ba86ba4109066070850a3a546bb0098b223a09ca21ae9f5a412909e14181c23a5de1e18c4e833a08e9600b84167ba46bb24a9ca26fe9f5a2eb85063d64453518874a24d9d761ae909648a84524a587ba4af445307c91ca16b845148adcc2723850a48a87ae48e52eb03992a25b0509742581f24bb90eb1ee9309425d3021ee93291aed58e561893675d874a1ae908b3b2905314f9b0d1aed096411908a1ae9081390c4266ad4aff0df999918dc59e10583d60ef83ca18d981e6979a0a35a809603d8a9a2869c1a2bf8e123838cd634e82ea7d4835532be28646b4ca74f281f25024bdf48881f2495491b24694963298cae10f92ea6ad897689692d2390953272f8a722f79b420d0912e81e91b132bc97641c90ea10f8cae6c386561769052144903132bc53639085be4144ca7524891a32b951e08298fa53e940a1708c6a32994dd32bc91a41c90ea439903214a9b0e4b485be14b9051246d4962468cad54cc0e65b0833e533c0d245a4caf524949654c951e86e94ce32b9255533c1f2533553340c843e1079ab5548c61a8639b3145dc20a45d509b426861a411957e6cc551f4a981f24b6551b0de97c9542c3d268254fb8b593ca38192a5537db321769255533d4ce48854db1f193a5535c7ea4d654cf16e851a4b454c70349111525d49652654bf03981725b054b32b590bd526c4428ae9ab5035c0d64a8949a16a80ce40f549b0349065035d2a286080d689452e752f94b24b9934d4abd49a4c785a64ab54bf42490f216a907552cc5b61709279526c5b61709269525d47e524c2a663e547f2ba93566d354770f4a291518c2aa63e54532639c69512c99271054372ac8c814f5d2722ef927d4f0d86263c53bf1cc9c226f98f154eec39261b53b75e7997a0de9a3d3f5d8f23f5986d4e8d79e65e83ae6c153572b28ad64f146bb82586ba2578cf94c3dd3a3fc43130c499414acc9924ac44db30584d94b4db0e390ce426cc52a303480ce44f525319398f9114c1c2149845218c4c2b2fb850e30a4e9f0898e9d487cc1e6a951f700291f5485c75a6d351f71cd9f6d1b9c6e61db51db0708451465c632700949107fc05607f501b31f9c793b2c61e3b2468727286852c7cb4e6e54b130c89dad2c1cb122c18b1e00989bd257c8ae2574d932739fd9057d5ee8ac81660574bd76fb901a7264b2b1e28d912bede8a41746a32f586a119dc46208746732be96dd0a2c67219d8289098c2622ca5177) (ReplayFast.packedGroup 5 0x68242d36ce86666d39b526d09b568039a0a13180962b3981d0acdb4e2a487460b4a1d687483ba7099b422708a026829b3a28383c26d582b2199981e02584c6132c31e6c3848e11d8afe61244c70ac8b462838a9285e9f0234b8bb237142d36d38a9266683ba68282d26d08b460c28e150b4d99a0ee9a0a28683c260780960ef9b322758a921d195865638b520b48b4a1e28b023848e0e3358d8e0ba84ca13384c616287066ce458b0ab8666162868237188962ed86e23178b992d4ca922d28e15295db526d38a9200b87465b08b522d79a5e0ad838a5f2a1e26d089c62839c266ce9efe295804a18b834a7139b0e6d584762e59af12d7d6c26d38a9210283ba6828b5e6d08b460c88e152d7c40a8788d965f24b535b0999a2d48b5e6824e170f08e152d7db520c19b4e0df9a5e01189d62d782d66074b5f0f084092d4db4e666837e19f9a5d295d6c22959b392bfdaf2261cdfa2e5898519fc3ba102d05219fa11a102867e6ad802e6668afe6d08b6684d8d5a0fa83f61d99a0a6079b3a2c7c6ee3644aff19f875e102c67e414802e3d9a11a6d49ab61d1958a564999a84d8d5a1d99b3a01689de1029b420cb86ee1a084d62d4440b1da876233d8566017840a891840d102c9e20b180a286c83e60178cf608a840919fdab66d38afe6ad867e34783f605b981d19fcb1e6ad9b4e6d08b5e40090526d48a9234781024199a0a0c58b2a19f981d419cf6601982be028803a0b7898a11682f93f2c0668824b1f400a1d64144aff0e897c9295defe44884d63f245c72c78cc500bc02e2bf85c63a0a1ea2954e172ca981d295d99a4199b422738f925b090525629592295871601d89f60a88e167b94a571be896632d86aa29e8b6e6ce9b522838a5637f8d8a1f69121419de5e414d6c205f9ab5171cafe3a085c5400db4e6ad83966664cb71f68cb5171cafe17196c201c812e03e9001412c45a00e45c76d3999a1719b4e66696c20df9a5e0f0900305a981d3f9c3ba6824fcb2d1a1893d6cd926824aff5f28f5a3f28afe6ad4fcb3d6874a3f2a11a6d34fcb5f28f1f0e28f1d3d6e1365f2999a0de8f1f69783c23a6c1626074aff0e88afe6d34d970f0815a6074cc70f3981d2bfc9fa3a68f1d17bc4866bc40f31bb868103bc0f203b85ed1d2d6c21aec1765f246ab27d86a917bcfca607428330c80b500bc28224d802e1d29d762bf9ab617b86ba87a8cc635646bb1ae9ab5331c21a24d80e65b0996a01b82560a984264a845ef)) (q (ReplayFast.packedGroup 4 0x6d3a1e216f999900fc02e6d482b20b4a11a5b0803e6d0809268283221ae8a0e5b087461d99b3a7bf8b4e2728e7e448409310282b20b4a11a5b0a1ea5f2815a331403f10282b20b4a11a5b089fa6d4802e1d1a1e25f282de70980ee00f807a6ce984a199858a69782b62a682d66828a1a02484ce34ba1920c69b0e12484766d59af22768985133c2b61998d8a3348dfa06185ee6d542d70b4840a87897ca0f38e990b4c2b26d4840a00b999a0b49b421339a0a0b5981e0f09a5e0de97ca1d980f26ce8d2a2d386ee3808e5d0b5d99a0b49b421339a0a0c289ce0ac9b5200ba18634b8d8a03c97ca01382d503cc9ce1d187666ce805a03c44cf6d482d26d0999a27382b2102802e1d1867e697837a5f287666ce805a1bb86823618dce17142d366682b26d4840a00b87462dd89e21339a0a1629a5e0de97ca1d9876a6ce86e25b0870276682d2871a2922b38412607864a1e2897a13146e3277805a0c180921bc9d4e85e458b10282b22dd8aaa63644cf0f3981e0ee9a5e0de97ca05aa00e5b044c746387ee46242d31108ace19084110acdb52102802e1d19b4e2a48a560ac9a5e0ad838a0df97ca666a1e2713a1d26d09b5670989c22839b3a19982d280384ca) (ReplayFast.packedGroup 3 0x2788702314873e1c28c3222280ee697951a017a05903cd99a0c1950900bd99a024803e102802e03b9a5e54683d2682999a0f7981e1d79b4228580f274f9c1d024c02e102803e6d380926d082b60ac97c90b4c3ae5f242b727187460f19a5e0ad8a9616f999a0b49c4e7099b566ce86660f49a0a28584c90b4c5be66683c66978a961d182d25b083d26828a167099b3a7139b560f49a0a0f19a5e2b383da60780f67078d2e34e8d8a0d58dfa3a585510b4c5be66687460f49a0a2c48dfe36291227099b39024db4e00f840a02497ca3c784090acc3c63db40ef10283c600f4093))))) (ReplayFast.packedGroup 2 0xadc2b658b834666342b70cb832a5ac42b3277805a1a084d639740f31598ef503bca1a360a191024c24608d891500fc2c66fb9bdd00bc40a00f80922db8a9e717803e10280922db958a564999a00b947603c96c20f49a0a0c29b42))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7009926146103710212),(9,105667),(11,60),(13,66952863),(15,8847113526531722),(16,15487683828255),(20,26345490949),(35,4511425704496542861),(36,8811376984801933),(44,4439367835568381575),(45,4439649723683007655),(46,52260007),(49,17545251864196),(53,4582707314971672073),(56,8811378326975639),(57,102537),(58,34288778894),(59,2021525393107865097),(60,2051559162478999712906),(63,1182753896725525078054541),(65,14112633700895),(67,4511425704485265035),(70,7224499296082059),(77,6485212726841895),(79,14247790450827),(80,27556889119),(82,3735817413582200452),(87,12116140038280),(100,12252775786643),(105,7507624615810182),(107,83919422),(110,8175442374234153),(122,37595654152),(123,32260022326),(124,16265550367),(126,28507678796),(127,2069861580121076435520),(128,4994006703525626914),(129,29576997004),(135,23932512403),(136,3501489495608204420),(138,6838640511356036),(139,32275028708),(147,42018956),(152,17554119163042),(154,19657937923086),(155,1173121463805031446),(156,11415496968713),(157,2143142813759340562441),(158,29581191308),(160,1178022451056588246838439),(161,21516594318),(162,62490254),(163,13078217176206),(164,17548210687135),(165,13078081645710),(168,30659676804),(172,2021312224493325861),(173,8174062588158505),(174,21035958691349),(180,18819086373),(183,59853444),(185,2165675691735796230),(186,20217230544390),(189,15896651830404),(190,30917873286),(196,5851882348365833),(201,8175442373722153),(211,115359),(212,60141781),(213,20492646372874),(216,31455794826),(237,26267917517343),(274,8174891275718697),(275,10774465837557287),(276,26884979721),(278,93843),(282,6592073953781907),(283,4151347050742367386),(284,16655125669522),(287,114353),(298,4584504604173093012),(305,16522793229352),(310,15899748822678),(311,8734768647199),(314,4476100042879233684),(315,13081444705446),(316,2217651317287017299999),(317,8562883862291606),(328,8777844433973413),(339,59079839),(340,13080635930683),(341,32808217236),(345,4006951489216804523),(349,25550480554),(350,153671001157223430222937863046298),(353,17209580414122),(375,8176265657899580),(382,34274635423),(394,13081442861121),(395,539329297475363698656260),(397,26884995102),(399,15138993279621),(404,17077666359),(410,529875341137587553456132),(411,6768205724679711),(412,8383243481292296),(413,25140471955),(417,11406963394220548),(418,7931148401453197),(421,4602202074095644322),(422,51034757697),(424,30794951373),(425,3100699847061012),(426,16313948932749),(427,16040144767620),(428,31865277069),(431,37612711432),(437,8671741968469127),(438,15833181032070),(440,3910697253358089),(441,1145039672581669839275170),(442,4263780081233417),(447,5916926726937020424),(453,31191304328),(456,1792762621681474276484),(457,22073471694875),(458,16518620176438),(462,32408182470),(464,30248091796),(466,36769852),(467,8812476094559374),(468,15899345904790),(477,31729223820),(480,14937676148390),(483,8734904181791),(484,31998186694),(485,27836124302),(486,31998186638),(487,31998184590),(488,6486040581773833),(492,8330916694072),(493,66942623),(495,17205015953050),(499,16244139924028),(501,34290918047),(504,27702433451),(509,4259152723938977932),(511,14521590422153),(516,11970670340647492),(517,5851509452820),(518,2291916331891849236),(519,28368792755),(520,15147331848340),(521,127701),(522,16797136160916),(524,25854794035223),(525,31721605260),(526,31720032396),(527,14827767981208119),(528,30254925989),(530,8743765179433),(531,37600111636),(548,32400841417),(563,51033200700),(565,17071107615),(567,13378461434423868),(568,115401),(573,8740318607605800),(582,8459670166495328),(584,8459658733853248),(587,33750620812),(590,2226677025043123094682),(593,3418940146990614),(594,15146924730021),(595,26267917806654),(599,14539473367370807),(602,47270115416),(603,59095256),(604,30256771232),(605,65389249),(606,59095200),(607,59093152),(617,7225763712521),(621,17554119161506),(628,7504533933577),(639,8636419751910090),(641,28507736741),(644,16242535594552),(648,2291601657314299973782),(649,114368),(652,34291150495),(655,31723702328),(656,34274632863),(658,8743636212279),(659,8458018995870272),(664,8777844702417592),(667,37604060713),(669,8953900354279489),(670,15420595692104),(673,33349030600),(674,27425327757),(686,8390129952855210),(689,16520096834125),(691,37558921),(698,63036108),(700,59091616),(702,2309344393156048262276),(705,8988677405264034),(706,115413),(709,32407133898),(711,3947874490272271),(714,3948291773451791),(715,13033815572),(716,66965179),(717,17143548971144),(743,8322986294798),(746,17213353486002),(752,7473201540044932),(754,55465244191),(757,2236405611060827616930),(759,3948292176104975),(764,33742489740),(769,17480565716544),(770,3429221758189727280),(771,33604335274),(778,13237652943831607),(779,16317308572358),(784,33484296376),(796,17068247773736),(804,2291438540496316174400),(805,8600952024131625),(806,17209721459866),(807,2347211118281247186984),(809,4293277224250144808),(810,17075374762184),(811,8741144846422047),(812,22076029725758),(813,32265834593),(814,34291182830),(815,34291182782),(816,34291178686),(818,8953900371606604),(819,8601302889474189),(822,207637),(823,8742039296493716),(824,66970299),(825,217873),(826,1587558321156533256),(827,19261483680287),(828,7296518382493316),(829,31858448013),(831,37606420009),(832,4185544332631105577),(833,66970295),(834,8460567282029708),(835,32808988850),(836,64072388),(838,31721608332),(839,31721608252),(840,8315627931721765),(841,27020186634756),(844,34290916542),(845,8390194910039181),(847,20562842248725),(848,29976777868),(849,201523),(850,8600958056845373),(853,211767),(854,46224548),(855,66968759),(856,42966743081),(857,100440635),(862,25549422222),(863,222017),(868,3947874892925455),(870,3717734014254083087),(873,8743636204564),(874,215893),(875,31723705400),(876,8742382893884564),(877,17209454072986),(878,14519709497401),(879,16246161098813),(880,215929),(882,55388300),(884,8283611404273825),(888,13284484347952),(889,4476743355233847),(891,208745),(892,2003119356790968836),(893,15594727956),(897,17077401119),(898,4087720768448520),(902,66974903),(903,33482459849),(904,4439367835568378503),(905,4277449768890374298),(906,34291182833),(909,15147331818117),(910,70217),(912,46170684),(913,13081847623334),(914,50497628727),(916,25923647756380),(917,16262655496),(921,43114330139),(922,31998188174),(923,32002907849),(925,65874060),(928,53549705),(929,65389261),(930,4403831274281687125),(931,4582917730230369832),(935,3501383942355362948),(936,61971139),(937,4259435575464794824),(938,27425315460),(939,4185192348230111782),(940,13034614303),(941,31993716899),(942,8459187380871222),(945,3501243204868056196),(946,33333740089),(947,1182670669746669221659780),(948,8774953510727330),(949,32265781800),(950,2032499012684277164164),(953,30117249033),(955,8175441031544873),(956,33350340308),(958,8773990094818454),(959,115416),(960,8777701752139430),(961,31720030250),(962,64073941),(963,16248049867404),(964,42979328574),(965,27296102066),(968,16662522611874),(969,48318100),(970,6204154114495013),(971,16106311734925),(972,8743630954527),(973,32407130800),(975,33604335251),(978,8330655584790),(980,16242538780728),(982,2994338027472439823),(984,31721608356),(985,122051),(986,46224524),(988,8743630960184),(990,8743644332575),(991,16791217707124),(993,8597103464998953),(994,31720020028),(996,15964965992489),(998,3320497155124253221),(1002,2996169749554024996),(1003,59087553),(1004,4329023103179987496),(1005,1700095637231528856072),(1006,17555459489422),(1007,17074673975857),(1008,16248978085992),(1009,8743765175856),(1010,43862665),(1011,1144993555721485430637708),(1012,2217651067146909806111),(1013,16239850231868),(1014,8950866227009601),(1015,31720032416),(1016,8949636802314815),(1017,23801395238),(1018,2300969356057775796386),(1019,32400841414),(1020,4331810036355540122),(1021,17549419704496),(1023,17143558688432),(1025,7472856570042944),(1026,17143959761079),(1028,308845357888066572226860500122),(1030,16386972555963),(1034,300138674135202012910626620570),(1042,6838365628992644),(1043,31733932196),(1045,23798562454),(1047,4510438267477894276),(1055,21998972203063),(1070,19253281706518),(1073,12117488255117),(1074,53549703),(1082,7262025213317696),(1085,13768878748681),(1086,34143796233),(1088,25147043463),(1090,14592988457017),(1092,52459528),(1094,17479206497832),(1097,8601228253128764),(1098,16519568343616),(1102,1140123200426475392943258),(1110,114340),(1113,28506630153),(1117,2291115285822998),(1125,2183901955753539640),(1129,3844293507684003862),(1134,17069305253897),(1139,16312470165133),(1142,11302507237635127),(1144,7261750335672384),(1147,29976777892),(1149,7755157955745931),(1156,16265816596),(1159,4185541234463371824),(1161,8330651416631),(1163,46224544),(1165,7261750340915264),(1167,17074301029576),(1169,4330223838588333599),(1171,8742317676138672),(1172,25952608828),(1175,8743636204600),(1176,22006489970231),(1192,26893910025),(1195,4582848052438531615),(1196,63822540),(1198,25543392910),(1200,53560973),(1204,25920305208),(1209,4584114689855250495),(1219,2217886527369829000346),(1230,51033184833),(1237,16522792720992),(1241,18423023689),(1255,127713),(1256,8316178245122104),(1260,23666966668),(1261,6485628823828536),(1262,11291484774925),(1263,7226772282758794),(1264,31720030268),(1269,4475043136369098810),(1278,115360),(1284,16317300164756),(1285,2180830838715845283972),(1288,19739567512638),(1289,61980324),(1292,17205014651546),(1293,17488499274923),(1294,3970782149961608735),(1296,4300479372765716),(1298,63824109),(1300,30784706189),(1308,17077420606),(1310,29046966420),(1312,65880212),(1314,8351982711292045),(1322,33481133752),(1323,115393),(1324,8458289310390814),(1326,29976774816),(1332,4258306848361576504),(1337,8741420821203092),(1339,2292093903557392440),(1340,8988606929140898),(1344,4510438477393366148),(1347,8809174864835733),(1349,53840011),(1353,29175936695),(1354,51304497719),(1365,58548388),(1370,31863166629),(1373,39129734),(1375,6768202503454263),(1383,8743762542094),(1389,16270781960),(1393,37612704278),(1394,17076634174),(1395,64078549),(1397,59853461),(1420,4185825808144715817),(1424,16385488820896),(1465,8743644329527),(1473,31720030348),(1483,8743636206111),(1529,113541694),(1533,23664336012),(1538,12113723592752),(1550,4402421487757457456),(1553,4402422449830132796),(1555,71305),(1560,44646509),(1573,32397162144),(1576,2996169743513440806),(1586,7895482454032448),(1588,13080635981883),(1590,32274502889),(1614,17481623687177),(1619,33469329055),(1625,6697148184820784),(1655,56000813633),(1689,6696721345443379),(1723,25147043494),(1725,8323796319752),(1735,8389848203586158),(1739,8668024525903510),(1751,8598060566343199),(1759,8601373761398897),(1760,25543392918),(1761,92324437),(1762,50497644599),(1763,17548607307414),(1764,25543124622),(1766,22076029697047),(1767,30115183681),(1768,28398221294623),(1773,17071112735),(1774,59093197),(1775,34288008379),(1776,34291162807),(1778,15489719176334),(1780,4042275287327608890),(1781,34291180215),(1783,33737496202),(1784,213845),(1785,16106311734922),(1786,13353362459780),(1787,8847113526539938),(1788,2125489689979423114394),(1789,31998186126),(1791,4511953608862430379),(1793,8741764418586772),(1795,8811378329081483),(1798,211743),(1800,53310635),(1801,101029),(1803,15965777612813),(1804,3970004592727493764),(1805,92324440),(1806,32274499755),(1807,28506688165),(1810,59853453),(1811,64309901),(1812,33604335282),(1813,8354875116201114),(1814,4006951487064061066),(1815,32274502821),(1817,4511953607518925965),(1818,31455794829),(1819,55918746),(1820,4602484303916276378),(1821,66942647),(1823,4265429346580024),(1824,28641167508),(1828,1173121464878773270),(1829,16265816631),(1831,55932576),(1834,34290893499),(1835,66972859),(1836,8740416812575),(1837,25543126158),(1838,4087720777362452),(1839,17144230548152),(1841,16262656020),(1843,213885),(1844,66942642),(1845,4474699542047),(1848,13035388442),(1850,25146769567),(1851,566865534806481813436712090),(1855,63036135),(1856,211839),(1857,19257440087048),(1858,8740414975519),(1859,16524545215688),(1860,27832172703),(1863,25550483114),(1864,34291180191),(1865,8777776389260450),(1869,220001),(1872,33482459832),(1877,6556962062936210),(1881,45665790484),(1882,8777913827689634),(1883,215833),(1884,24269792225288),(1885,59095241),(1890,17143955554999),(1891,59076255),(1892,16524007018663),(1894,31998188230),(1895,37600129046),(1897,55465242143),(1898,7444104398663094806),(1900,92336737),(1903,1173121188927124502),(1904,4476739051877944),(1905,29577003156),(1906,29577003029),(1907,5851883828957705),(1909,29712021170),(1911,16247378249356),(1912,56404766239),(1913,31184708207),(1915,15145839962245),(1916,16792158029972),(1917,11267322863706143),(1919,4367979984651125922),(1921,21640823327),(1922,29167271566),(1923,51304526398),(1924,2301059322084894273686),(1926,81985),(1928,5779596979229220),(1930,6801875431088164),(1931,32797451427),(1933,8670293209736358),(1934,51304494647),(1935,15147331832453),(1937,83919416),(1938,8330913534486),(1939,66974395),(1941,30255717024),(1944,10915272582000166),(1945,37032582),(1946,8776878597959816),(1948,24603604110),(1949,4602449116050059426),(1950,59087561),(1951,30252831392),(1952,17549418917543),(1953,4476815288859707),(1954,6836922120737924),(1955,17075377129621),(1957,8178677567555720),(1958,32400839822),(1959,65389276),(1962,32946379498),(1963,22006489968159),(1964,2254762350482360162346),(1965,24873615500),(1966,29568342149),(1967,8739647519),(1968,34279888014),(1970,26882675334),(1971,13081841052814),(1972,16270004791),(1973,4476815302225439),(1974,51304526446),(1975,92570168),(1976,37748502047),(1977,4511425704498371204),(1980,33618519735),(1984,2165675699789123078),(1985,31769153),(1986,16592183595696),(1988,26881102468),(1989,17557083483807),(1990,8847524772546700),(1991,24603868826),(1996,30241010828),(1997,27417975428),(1998,66968763),(1999,2201845439393737284),(2000,38419592735),(2001,16239836559921),(2003,34279888070),(2004,38401764895),(2005,34291184366),(2007,8669056259419814),(2008,180321),(2009,6836922119429764),(2010,1792762621682012202116),(2012,16864778488452),(2014,8601301947593876),(2015,4404043547412622515),(2017,193311),(2018,30253357703),(2019,17077404191),(2020,12116918815241),(2022,38406995482),(2023,17211460253338),(2024,54357663),(2025,1807455655720794762557528),(2027,38402539022),(2031,13238067549745208),(2032,27425315465),(2033,27425319565),(2034,50689719),(2035,8668436978543751),(2036,4602447398063926946),(2037,14250877730458),(2039,17555867409094),(2040,33481149112),(2041,25953136816),(2042,32397162168),(2043,33470905520),(2046,26129663820347),(2047,34288796347),(2048,34290131646),(2051,43850377),(2052,25946046102),(2053,59093195),(2055,25854794574392),(2056,32407396016),(2057,17143949522615),(2058,32274470565),(2059,3500820990655270020),(2060,42966740511),(2064,29712021175),(2066,34275423922),(2068,8330916687892),(2071,30784706186),(2073,8743636201492),(2074,59853451),(2077,23666968716),(2078,17076614687),(2080,34290114235),(2081,8326479900180),(2082,34284602032),(2084,12662669070856),(2086,59087520),(2087,26881104521),(2090,27556656268),(2091,29569924756),(2092,25543392915),(2093,32274499747),(2095,16798722586681),(2096,44648608),(2099,17280321821380),(2100,27556658836),(2101,92324444),(2102,26128994564155),(2103,29578575500),(2104,15147331820165),(2106,28642218644),(2107,16383068421774),(2108,30249680056),(2109,29712021162),(2111,29577003148),(2112,29581197452),(2113,31720032316),(2116,22860077116),(2117,62212740),(2118,62212745),(2119,31183161448),(2120,17205014642330),(2121,4331810379952923802),(2122,8601641915870372),(2123,44648588),(2124,41965093),(2125,46221452),(2127,17144229513944),(2128,31328406153),(2132,30248890015),(2136,16265806367),(2138,1182753896725525078029453),(2139,15143158494348),(2140,32266306088),(2148,20218434833929),(2149,31717382203),(2150,15350261967935),(2151,28642218681),(2152,17071109663),(2154,32274502853),(2155,30917873289),(2157,8386962400025739),(2159,2346201817042747686455),(2160,16378902418055),(2163,59093151),(2164,59853449),(2165,61164169),(2166,38402553375),(2168,61164173),(2169,25009408653),(2170,62212749),(2174,16792291459725),(2175,33350342356),(2177,7896443444081812),(2182,65389215),(2183,34290121406),(2184,8743633048086),(2185,8671741968487078),(2186,30248103583),(2189,6838846670842509),(2191,49903267),(2192,16655125669509),(2193,37556868),(2194,34275423914),(2195,99926616),(2197,62232689),(2199,31858448010),(2200,4511425704497851021),(2201,24740710456),(2202,34157218490),(2203,25953136799),(2204,16257414687),(2205,16930540701334),(2206,19662508932622),(2207,11429486858281),(2208,8811378329097355),(2211,14043232639033),(2212,12666706884649),(2213,16592450979976),(2214,15145850972300),(2215,55932556),(2216,2003299470813699588),(2217,1140123200426818990326938),(2221,31998188233),(2225,2291726911609541541952),(2226,1163494918183321801921668),(2227,34273575071),(2231,25549696675),(2232,17142341012616),(2234,7929841251599519)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25615,get4 s25615 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25615 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2568f550b4c2d2666974e0ec99b50b4cfd60b49b4d3f5c3aa0e997dd365cd963f54f574e98f561eb87c24f153a71f187de1fb93a53d5d3de1f693a93b8da265dc839a6944c133d58ee230482c20b2861207585014f2c23e4f0c2c60afa075031c29e4ce80c63a8c9360a7a0ad383c8ee83349af00582c680b49970e999550a2e12a343a2420b740271658e0d005c9ae26580262b98ea200540333079add005c02626b89962b98032005812e0a253bf14b84714cec20e0a79f314c3cc5a508428b0b782894badae26ad92970ea99753d9c572127428b20e828a20d4d1f4a58d1e68c83866b840270098b263d952d31cc9c561db45232f3852212c4f7b17c9d1d031c06e0314cef82c8e964ae4b673969ff92becbbe5b945570d68af90edc3b63de8e722eb9d6e33b85552d5cb662d552ab0e783726949a5a3079a3d4a5cd1e0da839e69e46830c78681496e10649699b60e1995d496c3760ea9a79494c7c61ee92fd48edde66b98b666db4b632d89aca2d29acd2d8cb5a2d39ad92d5cb562d89b651a1d0021a1523757a974e0ce97d548cd2325ba83b25ff52330ea83a65bd4d9736583aa0e9971d365d7020ec9879178c5e23659e821e0522b6af983e2039ad1348d22a0e38d2148ad8660e79879488c3b26b852175c297120e397010a2c3c60f0828932dccb643851ff23aa1013f4c5121e34de3033a09132dcfd250149d732d89d51fde2de1fd49d7275938a1f493c5204cde263e47f70bba2c905ccbbe24989426f89cce7598812323819619e8abe1fd416f602816e05981725be51fb67e96560cc994147ce2b67c4418f12c818e1284a632ff88c62985137827840d448c30258e509f66b9b160cc96d5426c31e62048cf7b88a6d0d1da666be432b16e92d10c4c8ce0ca95fe0d198750bfc2fe4269f920c442ff426963a0bf9655426d68a7e4997532bccae40c4f875f78c865f84e532f98c5a2ef8e52807432b233832e0ca9615325cf8627b8c95425c59e738508b8a39181419c8a606f9d7283546971368695414ca9e2cf504b173853a3919d1e0bc83ea80983e60d7828a749504710f9fed145ca461459b15404ca6628250031f992353f8c2ca78b44f70b2899a0af89ba2f684a1117c45e13d4fcf5f597ae30797e13dbe0be6c3494b70989493c7d2526ad4f131cd93bd19fc07219f442b1468429237c51e23746ab1d986a93bdc86a4044edb7718ed93abddde3f34e9b2ff9e113a5c1520099f6531fcc7e7e74e7f81da25e20d4e636189901397dc2250d8915388c7c24c24a2f28b8b89100c3d61008b81094c1aa2508251385d8426b0880e6b74e1320398b9383c91e383425304a825122ecbd222e8c3d098c2623578025383e24e8364e03229850a37edede70d4dcf1f987da4bb4dc71848d790c3c3420c3988936ed8626474d9714e85e28b79fd1357cb3a3574d9368483065b64d6f56995c21d6946d2facbea7914263183826119bcfe219b4c632b294b12fad9de35b4be31f787ea4bb4ad314681ed237c52a14491f9233d60662f833a619489b62d971605c96111e8d60a1e8970d19bc66e86f91fd1c9c7fa4c3466f19b957e411442b2fb9e6109bcaca10a8f1209b88d21c9483306f9175206d60662e86f662f469b1a697e6398419b2268bbe249881905ec5267918d7275b8dc235b9cce6f888ae2ef8926731a01e2378832233933a204819a2fa8be23189d9e2b4862d05bc16e05e95d1237c9262374d8f24d829e7828971362d3021f49319360c9262ef889a53b4bc35228d591eac98a1ea4bb77ae8bc11f2dd4275a9cbd1a1c6864c447ab2678aed0dec37a57846872ed87ca1ea92f1012c04a1a14d3b216887e84f4d2b1eb87da4c84cd73c99d25334c06a1c3437b598837a58b4cc70399e662318cc3029870d317c9428a642e702582e5314c88228d439353a95360e4945d2d7cb5e0934c3b5bf97b620397c530cc29a0934bb74be87a64c84b9b66397ba0de9a512e5c7da4504b5f097820e0aa42d70b59aa66a3834a59d42b70ad996259d833a6a94b530278e212c4e1d28758b032808c412bfc8ee7c64a970f483ca34c4a7b59896b60e295e1295ddd683f49db36e95610dfda3e6c1837e65e49d71fa8a79261c98662899ed261c9860c19dce65e498758b83025a442b31bd82b11cfc23e3f746bb1ae873e6c0830266348972259b361be96ad225c6ee1bc96b1222c7d21f691691c1c7066cf473f1cf86b91d7da4e662837e6ca473f0c7830a65e47031c08ead0ebd81a5bc83ae5fe470b0eb97b11c1d98e0df9a511c0c7020c2832258b470366396b20c19a011aeda0264d833667b468b1bd8d911a0ca16294467f87882de14e9fe117bc2aa4f045c77a282850a5de8a0a540ff09180fe02445bf2bc823e1a2458b15c8ba611c44d7766885a6ee415701c80821df40b3055840a02c44cf6ef9bde33044cb0a9824d102c0aa055433f560956e203949d0bbc2ee41242d70b596b20cf9b010b5c3460d096910a0ca2a30e8281) (ReplayFast.packedGroup 6 0xe5839e58b47875a096360e396b5020c3c2020a0210f9d1724088f3245b40ef44f87d2450408302083c20538b2632d8c6203b838e0e58c3205f96b503bcc622c983e630c8b2605383c20208cb61e1898203b968233bc3aa59d49836ab83aa6b640ef0c180462d0a19203b8d2e2608d25318c3c202099762c9814e0f0808232d8c626664cb724d810a32d8e7e086825e39b9ec932dc05e47c9fc1318c39e30c817e58d4c332aa89e21358aed0f9c0820f083e62c98c3264d992e0e697261359fc205f961d30cd9ea0e39a092e0cb82485839a4ee4b8348598b20e998652d8c9e22bb49af06881aa26b40830f08b2604280828978b85020cb260f0861e053810a0d78b620208aee2c983c22e1461f27e861d020c2c676689323c3872e21986ce27e877200f80823b34b630b180722a2822a24c893a5259c3e44e43571e7879a216a01503dca9a03d83552d5c0fa02b80392bed5ae56a891529bd5425518915272c85e78d4557287855525dc59a358492b49f92767819061248c1fa1f687ae4f6491b0f083be4ae42b359b99d269c82b269a487b21e81f90ffc3fe7c543730dc891a6ae836a698491b0e794ed0dcdb2a69383726a748ab0d882260a5422f27e822d204cb562d8472b0fc8d1919ae1160b7861f27b8b81179cb76310421f123847608745e327286ee2838669174c20e47ea0a914dcea214d9339172c9420a6a0de17491f916ed316248934914dc5fe52241e30ca85ba25d81e214d900e43b940e4f394c61ca8d664b845370788aea0a9893614d8c6243c90be172851a07b85e28659075178ddc683f9fc613c45cb24a8e5243782a62bc45373a8933a4b095a5078c2a625d9e7e078939642b872a3a8851a065a0862bc9381078c2a624d897625c886214d89360a99e7e0348972218885a2bc88aa80490f24378be61fc89262ef85ca07b952641d8596836819a3608e4e0789daa17890cd172c51a2be954e82145bb0ca82a624d897222f8976172917e0ca85ca25d85ba1f493cd172c2a624d897222f885a25d85ca4e580d217887ba4f945cb22f885a2bc85ca4e0939a2ef8c5a3819ed63ae9291172c1be03487ba17285e35909bca0fd83de0399606583836a58045cb4fa8be6792918d16ec1be07c82664f48be67928fb114de01243b44f31729d1d0cad33e0ca872a43881ee14d84f250045374cf832a1ca90e207b853617992d616e85e250145e74cf832a07b8ffa41245bb4cf8596170881210791a90cad1aa17990e216e933e107851218789420ca92d6246a0fd0cac5960ca491b107851218789422468a6e6c3851203383b20e996a6661a11a6c64a6f16e933e1938f1e16592d614e82068a7940212384964fc8bbe3df491b4cf841e16e891a1939795246c51216e97ad187c5ba4cf93c62ba935604897aa5c7864e5e245e716e933e3fe829a1798cee06a8c3116ed33e3fe85ba173861e0a69d1247e8f55187d0e2071891a50091aa4cf861e24893c61468bee0339e4a395938a46993f1246d0e216e933e72a882650193f2778889e75b8a6e46a45bb4cf85ba17985ea32d45bb4b5859624690e216e9b31246d33e3fe820e0a69fd647e8919569c5e652255937e1a279171ce96171517706f91754cfd33e563c59a00b5177109858e45d558717c9fcd55fdeaa12c554f772907554edc7607b553354b95320da836653a553354d837653853bf67f96aa6c89b262749b29084c21a08493bd548c06e08e9c667b9551f11584a1546c42e46d550b443851a46b55036c381e661254fb5b0966e0e095e946ec0ce46e54f36c18c1e6cf54ef0e19a21487c03253b8386449921e6a354ef68b9a1a3079a25537c24a8984d2334898f261b839662c45572ab89bd005c01615545e300585e11fdc0161fd4cf30058cf1052c016052469700586951f2c0161f24cd70058cd50bbc0160bb403f005803d171c016171429700582953fac0163fa502b00590291b9c0161b9457b00585792f5c0162f54ecf0058ecd1c8c0161c8505f005905d3bdc0163bd4ed30058ed1536c01675a4ec70058ec5535c0167da4e9f0058e9d533c01653c54c7005a2e952fc0167a249b700589b552cc016540549b0059dfd44ec01644e5497005a2a5524c01673b493b0058939522c01688d422b0058229088c016088547f0059e7551dc01674941a700581a511bc01611b546f0059c31518c0166fa54230059bed4d7c0166fc49bf00589bd00ec01600e517f4e581f24d74fb33ec917d359cd6678e53f70da9eb100cdaca00c9a954f8c99a82d53df588992a0c699490ccc3aa0cc96a20c096510ccc3320c199f54ead3aa66a837669b53ab0ea83866554f9b4ea83363e653ab64d831e65e509f42793aa0cd833a5a953ab788998527ac9ea38350db6a590da6b253a76b29aa60ec9785436c31e678487b43681f24fd48370ea83b25cc410f20e83c620d40ab005887a21b80aa08a810e00e51fb049812a448c0167a29b813f5c85621d8c4504dd1fa04d831a448495b)) (q (ReplayFast.packedGroup 6 0x27c8f7e08484ae2e2855600b8b2655580fe3e6d4fe0e395513dfcc1647382461974f33165912d084c25608484ad305e1ea35648572ba88567fa8cf5215e1ea21584b208fa0c121dcc167d78a35215c9f22bb885687f8aa22a98aaa87a87fa456809283048572a88aa62aa8aea1588856024a1ea83048572158876456a1e23134563214886a562952e313836a0dd8b7687a94e1157c5621579c653bdc12a3bd4a9b2a698ed3cad02614a90c13bdc12600e4ed753294a60ea94c11fdc7f65e74ecf66797ce0e99b293a1cb5a2d38995394db060e2979d38ad652592838658f4db301585e1369d9020ec9715275cf566fd89d51b4ced60ca87de45e414f1b4814e1e54d8f27e8cbb26182dd327cc9e63849ab0d8898e26a8289327d8d60ec970d261c07a01c824d02fc86e219880602f475f61a98e20ea98d51d4c7521d7431b0df89860cc8c724f7831a0e1993d31cd6220e1963531be26a7b94bb701683361784b9b10f8ae92e4c9fa5754b570ce965d2a6dc2e626971a0dda1ea61d4a2f0cf83863a2497f6909b020e083765e9a1ea65f494f25f897a217a21d20dc8364e847872e687860e0894d27fd94a5da83a668f49df5d083025d749975f69b460e999b1260d48a3a8494f0dd973d1c1d3aa1c1490f0da9785237d6ee05a95dd20dc8365ea83a6660484b0e197dd1fdd76a0dd97311e1c9965dc477b2aa9be50ebd2320eb412f00a800e04b47531d483860dd999d1d4d9520ea9a611ccdab648897951b9d6020dd95fd037d8fa64783aa61f409b02680dd1a6c3c27b3466b0959fc609646371cc89bd18bc1be16d863a76f8d6a35c88da7409d6e741894d178cb4e17840170b18015076c1da56145872498e51155cba63b3454f0b08b5513dc2c6155446f0b28ba226f441b149919509bc59a09b440321d8ef50bbc2c20bb437b27e89ee2de436706f85b6147841a18e9dbe35a8d722369d0275b894e20b90b905fc9360de9d763068366034817d0dec40216d846e31680d61a6837911bdf8e100c28624d9d7616686350fee2961c58a6a52443e723b85850dec5b6316884a46043670a189360359e9e0d9437303396890d9d0b216d93623168699066cda6066862281942873a8933a01b829e24d80d60a189710d3c20e0a79c6d0a1c8627cd82850bcc8de31c42b747686390abc2ae1db8ade33d846e11587510abc98270840bf02f803905fc59a44440d73a189323eb9bba22f80e603588b270f951605f885a3fb8862217877204aa1ea8788e0e0aba00215387f60ad82f23038f3e52c80be0fd8b790bcce5619b93bd0adc54e6ee885e80088b222f80d670f89321dca1ea1db890e383a1e204a8fae0ad83d22de42b719a83ea160866e0dc42af22c88be70f89321dca1ea3839c4a264a1e204a95160af8862216840236382ae02f83fa0f286690abc8b22178fae3a18cb600e8db2116846238a861905fc2be218885a0d5853e11d877204aa1ea878803a0bb80be10089c9035dbba22c88be218885e3eb89323a1834e035821a05f82c60d682ae14f8c6217c8f161408bb604a82ed0abce860d380d605f835a0b19bba21688be03988620ab82b606a81a232d80be0fa83ba0bd924d0adc8b23a18cde7018b8e0f18b790abce863eb9bba05f88be03988b20f082ae4a88786337a13608f93f90abdbba3a1817e0fb83c20fd88b218a8b8a701823e84d417f3a18fae0d380d66ee88be03988b2218885a24c8e0613d817e81d821a09791f62ed8cb624282b6160417f3a19bba22c8fae0d380d63818932826823e0ab817d0adc3ca0f580bd0abccde7018f620f68b7905fcc0e2428cde53989fe12c40d76ee88be22c89320de812a035925a71a9c222639415035c37a0498fae6ee88be2168fee39586e603988521d189562b686aa1d8a25e035962e5ab96620ab805a277836659d8b762db93fa22596b25ae80922838a9a3208b9218b40d70de81268979bba22f86aa3a18fae2168fee39586e603992a203583e605f841a0ad9962659923e3ca82f2186417f05f9aa21bc8c9d0f9cfae6ee88be3a1885a3fb8e561b980e61058b763e480d2327437b3a18fae6ee88be2168fee39586e603988b224c91f639f84161dea25e2dd837a4a88f920f986fa05d97b91dec77a70888391b9dbba22f88b22178fae24c8e862c88ce23418cba14f890a2448c6e2eda12a13d812a3bc9f721b94a2b28a8a2d1dcdc261dd8772845890e7ae4f1f16692a10dfc37e3c7994a0ea9a453c7c3760e199813b3c57250d4ebb64e84521e390fe1ee9105395c59a165926e1ee9265381cf7a14f4d4b35294e253d839e53a4d4b352838e0ea9549352d57a0e595352bec90223f8afa3529571360d6c25b88c865b64d674c787d24c1463f40181f9037deca18f80dd33bc0ee10983e61f48cca4098f324604cb706a81a200e4357116853d020c0822c9835530cd6323e68c320cc83220d29931318c45614f4c330cc963258a831e58749831158f151e1c7862608cee5894983) (ReplayFast.packedGroup 6 0x53e80ce15e47430f282be084870b2de8c422f18f211b5ca7279a448b23a8ab9063ccba063440336998e9063c2120638d950c6cece0c683b20ea97390c6c70a662418f0388212063806e3aa8fdd063c0e204b9d5612c849e2e89c9e2f687420848fde4b08f2210f83ba0d789be5368a5a28d86c63bb86ce15e8685038c21206380e2712894204a831a08d823a3b6431b084818e0f280e2049812a2509c4a2f1847e10f84021f5831a08f8f2652f848a2018676397925915ec50a44387c2441448b3c98e9e755431b049812a834891a06885c600882c2799831a3af850a3b04403038812604a89427128bc6035847e10f82aa3b68fde3b5848a06882c60f183be0ee803a5338e5e15e84021b540e311f88ba20e83c20ef80d610f892e2508b5e1228d9608c82aa15f9cb670880e122ec0d610f849a2508b5d0f9c572496418f3438fe208483ca22e9c4a0f984b206383c60ee810201b89aa00e901a11994da26f86d729686d522ec2121dd9c260b443e7712873e12c421310f82120b183ba2aa82f22db8b761799d420bdd4aa5368a3651d42132dd82120f29d4252a82f62bb83e68b88b1284b43e72dd94aa1ce939e179843e84b8b122e484862d783e61a194fa13e858e54042f70f2939e2dd94aa75085e60848d862db843e2b689421f294da22e94762d791f628d81a206a82f50f2c43e0bc421310f82f210f8b761798bd21ac94aa75082122db939e331a2e20f28aee34d8c490f2cada1ce8685084c47e36183ca43287aa0be812e87a8b6e2dd8b423b28e821799d4251d84be2a38aa22a9909e0248a960929d5630383d6084a13261f4a972a8812e71595220869d550f2e1ea2db8b7610f80d62b68ade1d98eca53685e63fa94aa33194762188d364278a360f383ca2a59cb60aa8d6e6414d872db8b7610f899a0af89b226e8f263f88aee0358d861d99e8e331871652a8d36312909e1428ebd361c2be84b47f71fd93b535bce8e35b87c24434d6f16c85ae40f475f0aa875d351dc2601d8eaa0df4d2f4a896a532fc3ba31cd9ae650832258e4c4b40098c92e5cb964534a2f2b38411112c44a2db83c61c18a2e0ce830a38a4a2f28b8c4a0c88c7258b4c4b64a83862be4b9b0c7834a5874afb3ea833a0c2964928bd93e66a832258d438b28b8afa0e283b268f4afb5da83863944a2f69197aa0e09b05133c1020ef84cd253c23e75544cb12384c91d6c75a822864e190894d286c2a682680fd276c3c649648ff3db88e60e19a71239cdae1dfdb7a3079b691d6c5ea83c46f77128d190e4cb9a0e4839a0e994e1158d2a236044fb03490f50cfc9824ce42eb2ab8b7d012c1be09b40032f080e60ba804a01c82be08f84fa000838654b83ba04083c202f40030ba804a08f833e000956650a81e652844fb00089d9012c2ea0cf8fae1209026570804a61842eb0cf87fa2f09c3e0ba87fa23f88e61df8d6e07e433f2e489fa3f342eb0baa1ea0cf44bf20087fa1588bd90cfcdca2e482eb0ba848224188e609787fa2f09c3e0ba84860cf84be0e184fa54b46670d789bd13ec1020ee80722f082be0f080e602f44bf0ba87fa2f09c3e12084863a242eb13e955e2398666241957a3ec952e09783ba5448002559849a40384be0f183c256e948e28680960ba8d2e351844e0ef854656544fb19984fa0ee8fb254b44fb3128ffa21a886e00084fa23f88e61fe8bc270f86661df890628b8cbe361849a12f8ee20ec956e507875a48086f63fb8af9312cffa00088fe23987fa2f09c3e199877e126a1d63128c864034ffb1998dc9361d45a0ec956132fd55a0ec945528bd5060ec9445199d026012952e19995c20e18ff9199c002140dc4e129404b01c82be0ee810271a83c2263a1d202f40031fe8bc270f902201ca1ea71382de1238476263902671a952e28b902223989061238256193847601c902624082be201886a21b800215383d63a5850232f866e56640032f0902212380e601c82de26384764099c6a54ba1e287a87fa70f804a56894a255795aa523942a0618001012d02201c82de26384764099c6a54b848e713a1e21fe8bc270f83860cf955a5279572521818655b8002039941d000c666015804a0008d85409c9062409431408c906239a16d2f0dc262f04fb33ec957a0e2945d403d46a0ec95bd401c90623982593fec23e5304c4b21a8852312956e560956255c945e541875a307831e4604fef27b8d0d3f3dc4a3724fb30e183825194faf24188e60954f7f3df843210d93353dfd14a10e919d3b8d45e321946932bc2f2639436f54b836e517836a513436f0e0836e54d4bc321988521c4a1d61c347f71fd838227f414346b814240e40ff2ba843e03f4b9b2f08391235d1be32b903a235911503fcb9a03fa1352e6d56a2e64c173b883820db9aa52e6cb9a03f8f69243d77224397b92f0d44e0e3943d215cf6e3f383a666199be30799ad084d9d26018b2a69f40ff2e680fe08fa1ea2f040ff3058cf62aa885687a92b22ba8aee7ff89e2))) (q (q (ReplayFast.packedGroup 6 0x2de4097004899a263898a10f8956035833211280964328e820be89367a782f2063837e35180821f88eaa71a806e08684b20fe89e630c8ced063c9f287e93f9025c44a0cc809620e82121fd4097112833203d8012270843e2d083c60f083ba020818e2dd9d4227c821221580960c0859a4ca430303587ae332817e4c640970ee86ba025418f20d831a0eb847a058975a5cd8302063447b058862211e83aa26589de1e28e8d11ed7265d184c2366444b00489ee28089fa0cc843e0de8c420f184490ccc43e3bf88c214f40f70ef80f60cc83da0e2c38a004444b0bc8dad0e2c37a496433300489fa084a26503dc43e14f939e004843e14f8bce18685420f683d60ef82aa61883323f78f0664597f2646848e11d80f660c8d3e63343330f683d6004843e2b78e1e34e879e78686850bde11e2be8c720dd85790acc59a312428307f82820ea96da6099a126da868a6d842831779b4d07fd9ae669994258e89d266d4053847828201481fe6d49b3a3e485e10a0d83666e99a631c8db107fc3760ac404f5f2a12e66683c20ee804e273981e8a89a09004c01210f82f214f9b0e10f80120bc853e0a09c4a07f80e20bd8307692837666142f77128b420f083ba2aa8aee1d99b1260599fa6c58b1e661428307f843e6c382820f097ae05898150a0c7f6709a1d21c58f1e577838259740e307f80e20f083ba0a08836709a1d2056c15a0bd99ee6c094d25a489a66bf415b5ea981205696a10bdc3b257797565e989d25e842e76c39b1a0ec97ad07fcb7603883c207f82837128a3d07fc83687488de6c683b26c340e30df9c4a0e24013038847e004939e07f82e60bd816a0c183322dd8a7203982810ccc3aa0dd82ce0cc8b6e0f487060c299cd0ccc3a60dd843e0cc83ce02e844a1e7a2e2312444b03980a22318cd2036433318d83321128b790ccc2ce1e1830a5d4430710f82c60f183c20ee83062dd8aaa53683323128e6a2bb433323184950c1c3c60ea843e2de8a724a880e65b642f76c383760c183c60ee82f62de833229c80e50bdc2c62dd8aaa0bd85e50c1c2ce0df89fe2dd844a2d5897d0b9c1fe4e783c907fc01207f82730b38272166a11249682a33068b422dd8b6e6d49b4228389ce1128a525b08dfe0118d2509ccc1a2d083c20ee82722dd859a6079b420b99a0909cc3c60ee83c22d0859a3299b4d07fd39e00482ce11f80e207f83aa09c82a211e8b7a0a083ba36442830ea83760b3837e36f966a0a08306673447b0dd843e2dd847a15e463718d99ca0c1966518dc33a0c2963d15eda720ce966d11ec3a60b382c60ef83c20ee8aaa48d810289f82aa22a812a2bb42730ea837603988c629c82722db844a11e82c60ee8aaa536849730fa22651d447b0b3a12d112ce821d98cc509ccb7a0f19a7907fc01211f80e26c3816b0b38b42562816a03986de29c9b4207f830a3f9a12d07fcace8038f5a607416b0b38f925b0828209c40230488ad66649c4a5ef40134e780126669c4a8748749004c01216683c9004c1fe666801206a816a2dd844a00882c20b180da84b823e2a6857a1b9444b05a801207f844a84b801207f823e61f423308c8c4d112cb762aa94da32f80e623187ca08cc49630f416b03881fe49682c6661801211e849606a81fe05a8a7220986ae29682322508e0e1db8baa18d423307f801206881aa10f823200e82d2040925908cc01a4328d9620e82aa08c83be0f0829505ac16a0a88b7905ac1aa03980da23180221c2849630f8bf63c88b79004c1fe004963a112816a600444b0f083ce4968b7631c42a30f48b72112406b16392a1004c0e629c88c607f999a209847e01a8cc61c3887e02986c630f80da2f180123c889be2de8aaa84b406b0398a72231843e01a82a20368b5e00886b22de83c62c38dbe5368b511b5c3be0f09cb507fc8260389c26712a1d20b78cba01e874207f86d61248b361d595e230e91651d5dc261d581765ab475705d87565af95fa1dcc80e07e46d75e781765a441ff07f874239d9c2610f859a16587721b58122373931107fc74239d9c26209843e166859607f877311d82aa083a12249d87da49a41ff10f86d65e88dce07f4743250877115ec32261743cb10f914e1f087e62e59146224913d025cb420f183c20ee9b0a60399ee0258b2a7c08a926c08b766c1418f5d697c22f797bd038c50608480e20ef83ca49640e3141857a14180e21d088c206382120b492c204b823e08d8fea31f9d551d0c50606380e211f821210f82aa15e820e1f5874222e883a0f09b9272d886221b88ea7089d560908e5e2458bc62e98d0d23ac2c631f8fe922ec50608480e2063843e0aa857a1d0820e4b0812e08f84b27558bc631f8f22536947629688ba0f083ba3149cb522ec50608492591d0c3be17f883a04b894d15ec0e20639c4a8749c261b5843e0f283be4e783c20f182aa83b843e1a1859a1d243cb0f2939e1d08b720389c4a87482de01e83ca70986d60af821210f8b5e23a848a3fa885a1e48686) (ReplayFast.packedGroup 6 0xa83da0f4806a03ac93625b878211d89c9011dc268758045000c06a03a800210f847e03d838a341827a17b80d624d9d7603982da29e92a205f90f90b6dc4a01c8c6d09ec38a11680ea01a82be05880723e240eb09e82f612288f223b806a70982be10f8dba09182aa74880ea00a83ce0f5827e051845a1c880660b694fa0b9830612484767bc89ca26f949a7a5430711784da26f430314c8ef90bdc06a0c0827a01a82be10f845a0bd8b5e06a81620aa97050bdc06a0de9c4909ec8e201a843e24d80f62de837a4e7a1e20b78a82395807a09e8b150abcf7a39542a33a0970503dcf7a03d8029058c20e3b140f7180a249027c12a04982ed01ac0f610f82a20aa80de01a843e03d82a20aa81620bd83be33d809e086a04219a409f058806a0bd809e0ee8b7610f80f60a882aa1d18766642991258689a6623409f33d83be0b19fc2799876a1d9809e08682ad0bdc43e03d82a20aaa0c10b9c43e4a8858e3de84f901ac43e03d82a20aa98fa058801200a8b227ce84ce3f78b762b789f63a086e61c5806a13e42a3058843e0a8801200a81ca2668b2213386161f582f20df948a50442a308381d61b5925a25881d6182843e03d86d672d82a20589f1e091823e2b383de0f39fa23418b760bd85320b942f72dd84b221d84ee27c84be715846d0b9c50638183563a5807604a87161a182e659b96c20dd96390b9c4fa46e858e7708f9264e42a30588d0626c89ba4b0a23e89d886a4968c82719427345a87da457421f035821e033901e4508042455421f035817e29d80ce40f804246f418f5b083aa5b640f7087802a05880d624d895610f9e9e25e896e214885e21880f60ef83ba04080821f89b2e27280923189bdd03dd25a05880d624d896e214897a08f82367a7821e00a895610f8abe2dd8b6e715818e1418e062bb89f277c816203589367a79d7616f821e4329e6610f80f605f8a7605a87d21c0858e4a640f703d8d8a161863d063c95605880d624d897a08d896e2149c560638aed087c16210f8b22341939e004853e0bc84ce063837d058c16224da12e0ef821e800885e25b421f05889367a7816284b80820a180d610f821e05f8a761eb93ee01090d5087c16284b808224d80d610f9d7608787d243a421f47892ed05ad1861f49171058e12e0f082d22dd83ba05a83ca014816260783a660041cb10f802a1f5853d05ac16a072820e03ac0ea79c8029072c43e6e7416b0f0a12d03dd31e35987ae39b932d014d7d65d3830a5d8402b00a828601440b714f82f2056404f2c981521e7404701980e603688be330402b01180f60148012262804e00a8b762b780b638780e61b5816a84b82f643282f905ac43e16680ed02dc01200a89f2013804603d8052264843e14f82f20c180b684a402b013804603d805210f905600a853e0bc8a1102dc3be1a6402b0048a66014899a2f3802a282404f03d8052013886e2588012262886222180b6074899a10f8b420b4925a79981020f094be01d806e0a08a662798331013c8862208862011801210f8c2e84f80e614f82f21668d2d011c0f6014896200489c2266898a10f958a013821e218888607281d202d9a0a0118b6e27c89f684f8272344853e06a8cdd011d99a0b4925a79983c60f096c26d4981e0118df1013c012263804e0b49c6a496404f6668012264843e2dd8b6e27c9b426d4a12a013853e05a82a1087c01226685fe0899ece0f0813a054814615d8c0e4968cb608789f62b79f7a6129b566ce880e248402b00a85fe7b383c215d883a118807f01d8e9d00ac05208389620048992263a26a00a84720b9807e12b402b00a88060d8883a091808d0b9c20e004899a264847253584ae0ef823e20e427308985fe3a5a1b60a5421f27c83e503dc2e610f801201480f627b8a0208382720f5827e310899a08782da535427310f801201480f627b8a020eb827272d43af0f683030de80110b9c43e004805203d89ee280905609cc8622218c3d03dc9fa266853e0bc82e636b820e01c83be0f081020a540970e18c866a0405310f801226380f601489fa02582aa7098272100824e19b8482295427309c830277189422a2a0f50c0c21a120824a5438576383866909cc66e71a8e61084c31e7c040fb39d9c51014c052025843e03e82aa36540fb025843e03e853e0aa8cad03ec43e0048096014a12e0ee8e1e0aa80e603e4053084801227d8b7603d8b6e2b7898a43282fa0c08716025843e01482aa03ec43e89f987e58682724a84053084801227d8b7603d8b6e2b7898a43282fa0c08716025899a2d083ae0f080fa0bd8cb622280510ebc43e00482122b789f203d8b6e26290ca0be899a104810232d833314f84b10c0dfc228b421302580f610f82121d483021cf866e08688ee881421300483c6084843e14f8a662de42130258012263843e08484b201b873e71a8eaa08f894211f83321d790120bc433308684a21558ed6023431b56294fe0ea95c1084c01227982110c0c752303866d084c9da)) (q (ReplayFast.packedGroup 6 0x8e8cf684d809308e80fe25080922aa8cf689783ba0048112613825a00b864e70e839a63681ca75088560b68f31024d15a08e80fe0a4a12e1d98762830864a193823e37480921048f260df84a9104c766456823e374957d08ec442496841208ea1e2112823e091864e192844236b84521218c42709894a118809600b44636d3877e69e9b5a6de98566d8854a20392cd114c41208e844a08f864e140444b36e844308e841271a898e71280de71a898e0ef9c4a0ee847e193823e03a849e21b886a13f881d08ecd1e1049c2271aa1e62ac823910fc3325a04413048828a0f183c20b49c26004821d055c942055440f19f82890e1c3866a043a35e683a26a1440b0e79295100c64e830438f1cda2810ddc12604a85c50bfc64a83042930dd952d046c216046422382c82c2153822109cc292755416b0048f6103be1363568cf60fe838e338803e03f9fc20bfa1363568eaa01d871603b827205f81690fecd5a2aa803e2d8438f3568aaa00f8b6235683ea2e2403f00fa1363568cf61da87622b78ada84d8d5a0b1955603c8566100827b2c68f3628a913502fc27a0a8403f84d8d5a33d87621da803e1d98ade2b6812a456821a35682c684d8102035874644e94920fe8b1a28a80be102838e66696c26ce9b521b89a09102dac65a2997667a86e26b9438f0e399a21898c4903ccf9a56240bf0b180f20fb80bd100c21a524403f7fa850635680fe2b6a1360e28ce27f291ce41182c6040876a1d887662b780d6456823e086913a5248b1a3cd8a2a2e2840e03982fe0a6840a00f8caa23284ae28884463ae942d00fc21a3448c9a14b850603f8ade5088c76035891231588ee2af8bae124803e3bca13624ea19e1aa80e62088a2a0bf888e0a681424468c2638b8e3238f9c1a7339d363239db223490327e691890c8d6da6da832268443e70f986f259b836a5a243e76b1836a69a43df019a1ae26282dd0d8c3626d243db180a23e26d403f126803e84d438b3cb865d0dec80254c82c62aa89bd00fc49a3568aaa27c839a2bb876200f89a22c68ffe7a3403f08f8102126803e0de437753f8376562427322282721f991790cec01246b82db1fb91b508ecd4a4138239000c002310427766e83aa6dd423b0248d21000cfd609da1e212c80023d88d4a04082da08e824a5479c590b6c27687880023d88a5a299810200f8d4a3f584b23f889aa12884660b689bd09dc00209d8b862dc872909dc276000865509dca660b482de09d807a12942772998fe229682de01e833a09d8466199433b0388d190a2c02e0a29a7a0ec977909dc12200084a627b8276764838a7df833a1768f010cec0e2048428b0e0884909dc12227b88c60389d8a3118bf60a241cb072963209d8fb658a42770ce82750f5c1d66e043d3615985a2d198510f2c99a26c8ae202d43af33a9b9a18e42eb0ba8d190e6c9f270e412304887310e2c9922688a7d0dfcade533437b52e94de52994b60e394c1045c98e6f98112045856624585ea89a43636ac83a25f143573c59c210cdc39a57943330e783b257643073d88d1a712a1e228082f748782f64aa93f653c42f7449839e0da9a750b9cc1624342db2ad94dd01ad46201a8cb50b3d1b21e3910d0acc4c685c87c60ca42af114810645a42a333d8572719427b24488fa24188f215b9bfd087c77627541db34a9311072d6320cd8b99058c21a2509029048c1225f7839e5f241230e8839a6d3401708985fe3cf801616040f730081d903ac1027089bde02440e3004844102dc2be0b18f6102ad2524c987ea4bc406b049a0a9011c94277b4023008818a6e3402331d86066e380aa4ae401310f806a70980022dd8b6e27ea11a004871600880462bb8aaa2a982ae7a687920f38002011806a27e8aee2a987aa36382de0019c262dda11a1c5801210f86da7a683d605480ea0aa4047000806a00ae1ea1d0402301a8002846a1ea1d2400300083ba01a802a0358a8a011802202d893608140b71239aed011c06a000802a0358a8a01183ba0f09c2610f801227b939e02d4023000806a0ee83be00884ee124853200a8d060358a8a011843e854893603880f605f9d7615840f70358cca0878122578402300a8d06000806a0ee83be121848211da1523c08022038c00200a808210f88e23954023000806a00a80d62a2893609782160d8898e70988420ef82ce10f80e203d802207e40f730e984604892ae3ca402b00083ba0ef806a10f802a03d82aa058827a13b8482072427b12381cb32e945209341631158e46775815b1239dc500ac0020ef83c601a82be10f802a05682aa05881ca34c853d072d47e0bc8c9d058c0020f184cd056c06a00489ee263802a00083ba0f083c6709843e07287d63ee82f271a8362613815903dc1d61b5400310f80022c883de0f6802a03d816235e85ed058c0f60008b2200a8b722c9806a70982be10f845a09e87760ac871601981620aa82a109ec0022c8802a01a845a03d82be10f807205882aa36e40f70008b22) (ReplayFast.packedGroup 6 0x3f876a08f84b233789f21fe821a7fa8ff101ec0fe00091ce196823e01e89566ee849e21480bd01ec00202580122aa82c603f98da0238079025c65635691ce84d403f0a9802a086864e1918d5a84d80f2555823e31f809203f803e0a89eaa12b40934ba80960249999025c40a7d1405b644988e642992261f830a01685e1023c02a023802a000856a0bf8d5900cc02a173802a01e8032023c002196823e24084123d9925901ec02a17285ce00a8002086865a08f803231f957e00a821a000865616083c60f0874e0ee865a25094260c6808e01e871679980a61c38782105874600082b21ae827604d9e2a66d8b4a02541370ea9b6a6c68bb66d8407b00a8002039813607f807a063412f000a12d044c02a7f9803200a8002173821a31f811202282d1044c12e00c802a173865a0868c7e000811208f83ba0f183c212c8cd6298815639a82b1055c0e604d412f00a8032173865a086815615f8c7e000811208f83ba0f1a26e0918456432812e077808a256831a85a84b23358bfe3a686ce30d8a35055c03200a85ce196821a000811208f8f65044cc7e496808b7508ae500cdfea00a400b0b48003002801200c800219f8386044400b02289ee0b78032000853a195800a1dea1e2048408b00c8002022815a0559fee087a1160028779055e02a14e8c4228084860b78f12055415b00c815a000853a02280fe087821206e83e2195421f14e82ea3108292280a069084c0fe00c800214e82be1b489662308c423138a025368aae1d68361056c00214e8b02874408b19f800101ec0d20ab4033056803203f89fa2e482de0a98046086802900cc40e000c15a0a98032056807a000808a044e02a709821e048408b00a839615d407b0449c4a2808992878807287a802a00c815a709829a08f8d1213a808a084807a0b582ce0bd823a3aa407b0229c4a2649c262808d1200a815a08f84ea044a1e201ca1ea192833a096837e01e8ea90b5d1a25468aca38542cf10b8aca6a5421340d832a78191b5025c51207b408b71289927098a02344802a056823e13a898a878807287a808a3a08eaa432802e0be8095022c03200a8112056825a7128a0208f84a611189927098d1213aa1e287a808a04181e210882ce1458a46490922a0df83c608442cf5028fd2495425b1759bbe89283c6195408b71289927098a02344802a056823e13a829a044803202290ee1fb90e5022dc4a2809c26344829a263a1e287a837e3cb86560f182120228329084db7e2919b1e2d29b69022c08a07b411301ca1ea00a815a709864611d9dd615d8f161db8ea9022dc96437407b056829a00a81420b5810646691b24438bbe6d74033044838600a821a056829a7098d120e8825a00c864e123852e11d825e15da1ea01c9c4a8788eaa2df9f0a0fa80e600b807a05082d60418ee6360407b0c88c8632540330e1802a096811201e808a0048031022c4f2391835a0bb4033096838600a811201e82de27e815a0e8803202280320e1802a3fd811201e82de27e9c26344815a0a6823e1298446084814208e82d604182cd0b5d01640b9c9640c423b54281061469015084c8d63aa8305022dc260818f520b6908a1f6950900cc25a0e1802a044807a0b789ee27e898a05683a20a685422d0808a08481ba0308e820008206065841e00c421386b82fa0b590ca3d4841e08e408b096838600a8ff6044807a0b789fa05683a2709821a0a682be44e808a08482db086823e2bf950d084c2e2129844608482da43987c243442db041940a1379255084c9fa0c183ea187408b0e19c2605681120e882be01e82de27b89fa264898a34481ba0398eae08f808a084841e60e910a6a3421310790da14a8c866a6408b0e18112096807a0b789fa27b81ba036808a2709c263448b420ec841e4368c866b482da0849a990ecc41e60e8c0a492425b0e182590e8c02a091824200080fa19184a5044c38600a821a28084861269c4a0b7811201180fe048423b08e93a501ec07201e800212943971928f69025c0960c843870a981590a4cd1a6f98655056c15a0a48d8e5c14293056829213283810a4c38600a815a0a498f90e1c15a7ad438319683be198415b712898e0e08a8a71a8f2e250815a196437f0df8f6d0e0d0c60e0865a52b82590dfc8e636b837e0e14383190847615d94ae00a437f30788fd0a4d7220ec83826478292629436320481e10b6da0e681839e67940333d493a600c83620ec82d90d8c9c60e899da0d8844e3078d5237b868100cdb4e00c9a8a6b79aba12e8c8a495906641642db5e4978a3219781000c47600a84860008482086a29e89b825e25080fe28182da3e183b26159b7a6d8880e21e81fb1f681f90b6db566ce984a1f387710a4dfea80a425b173802908ec34a10f400311d823a11d8486000802a31089ee0b79c26120821a097824e011864a03fa0f6087c3c20f1821d000cc422dd800108edfe600a4113093864a03e40930e59b4d00ac09208e802a03f409304480923564113)))) (q (q (q (ReplayFast.packedGroup 6 0x8046008806a4c1891e31688a670d8dda7338c8e2af8dde3708dd674093022f99eda7e98c222bd80f24bf407f0008046008806a4c180522299c363778dc23769cce3759d02316891e083882606c93022d794722f99eda1678af601f91e635e809a0328bae7e98c8e30892fe03dcabe03cca3a2de40cb0008cce158407f000804601481b22d788264c0802201a93062299c363778dc22478f5e3799b8a20f92662eb886219d807e20a406b014803600080464008021014c002011802237380020118022032806a0148c76086894271c900101ac0024c180ca0869082011802203c8942041825606580fe00080ca08690820118022041894209581960948f5e209806a4bd9d0a2cb91e614180f503fc00201180224c0921272792f503cc00201180e73738021032c00242080460089266032a1a24c140cb0009082499820a01180220148b2203293023249db23759c1a7d491e66f588ee244825671b819648492f5032c046008909634c4053000804644a8021011c00201492ee01190824e780424c04053000804642080521cb80ca7b081322ce9d9a21fa082499939e4c08b9e44f40cb01484d60009306014804642089362bd80e649980ca6f2885a25b40e77d085c24c340cb00093063168046420813256791e60fd8f79014c00203592fe1f180f1011c0020a192fe4ce8ea20a781a22f880023d7837500cc012014402300092fa00890aa032920e16b80464e380324769ead032c0024be80324a3802242a9c76045402300080ca09980464e392fa00d8021032c00209980464e392fa032920e7e88021032c0024e492fa16c80024e480464e381124be404700092fa011939231680ca194920d032c00201180324a392fa045994e42a404700c9e4e4a34033000803242a92fa16485a603993920aa9ebe63a850a183920d00cc0024be8c66083826603993923e880ca1168dc600c938e03f852605281aa011403300092fa03993920328dc63e88612075845a164820e20985320c0937e51f845e0ca843a3b186960f381aa2f38031032d20e00081c24be850a41f80ca35c938e75b88264df889e42e9169039c00231a92fa16a80e67a1938d039c0024be85aa04d90aa04e80e6483413b00092fa31a865104dc00245d92f9039c0024be860a0398ee645a851e14c9695045c0024e482660aa81be10985b6166826e62c80120ca40fb115853217c8f7a44080fa0d68cb5008c0220459f0642a411700880fe7c18f9e4e48526316811216785aa16c928e4838d7a04e814604580de4df41170758fa208381a611a8ec6011c0462fa9359044c00214988ae783925e39c8e7a4df81b23708d7e24f8b5e7ef86323dc8bae3218cce6f49b5903fc02203f8112045812f164802d045c0f228c8c761f0928d044df0648340ff03f80ca4a38a421818fa23e7820e1198c7e2cc9cae03789be21783524df40cb00081c222b8fa63e78bee143859271f85a2498841a1a9937e35a8d722eb8bba2ec819624f8d563709d6e2d7842a1348c2a1af8cce0328a160619b4e0678ac208040ff1439ede76c40232c280224298e92037402314980f23a8819600880fe821938605f87c64e040ff03f9d8e48240ff3a881960669d664868daa88a8e5a7fe9299008cea2065933a01b829e24da2ce03f920a3ba9d660088daa2d991c503fcea2065933a01b829e14988ae24da0863e58982008859e4a285921a940f300092f203c936e03f937614981124de81164288ea20a781968b3920682181b24da411700092f203f937603c936e24d89563e3a27207c92864d4821a035937216680de2b2936a6d388b21c9411300080fe4dd80f24db92f204490a25cb83b64da411300080fe4bc80f24db93763a8829e0658af2066936903fc0f24e7936d03cc0024bc9f6237a8d7e25d916103bd8c6384982d037c59a05e4097250825d023c20e0a5408b086935d01ec00207687da388407775b8d7225d405b22981be25140531668e4100fc00214f403312c9c2660e402b06f9d9d002c0ee0244003002802a000803d00ad4ae00a989600080de52b802a086803200080fe2aa9c3a1d1a0aa636838a27d83c60ee805900cc0020028402356400b0008052496807a00a9fea022865a002823e000807a04480322a19c0683a9c821a78ea900cc002014807a00a9fe6002808a19683c20ee823e0f182c600c8eaa7f0807607f82822b2818e0f481e66c6408b000805201e802a7f9864a037407b014800249682a60e0400b0028053000807a014895603f80d624c808e1d68966078a12e0359e7a73f9d0e0398aaa0e683c60ee808a21584d607291be46e8672464408f195839281d811670e405300a80521738659014c07a0448002014802a08680fe250825e025a12e1928aaa7148c7a0239eaa128408f2b79e8e128405300a9fea00a808e15686562aa807a00098da7aa8856105829a044807a03f80020ee8142014a2920e99e2a650831e66b408f04b807b000807a8308a1a00a80024568112) (ReplayFast.packedGroup 6 0x5c50a0ad400356380020c68105000c296000896200a85f673aa22a0ca88a6011813601481560b68c5a76c8dda0279d1e240805a04e801605c405b25881b203aa29d014c02a6538001011c02a17e800100ac1ee00a8826000a21a0ca813a6e18dde75b8cfe077402b000802a09182da0a7a1ce3a88af20b880fe065881604e402b055802a04d81ee0a5800214d832a2289db23778dc20b89fbe39287e62eb813a0988d1100ac7b6000c046000802a0ca8052016815676c8dd63779c1a370807207b8bee7d481062b49cae0f6a01e217835204e4073014800201c8d5e087407f0be8795016c0022fe805200a832a011805a041807e3ac81ed01fc0020148bfa016810601c821e2ce8046082802a0ca891e6f0890a06fa0d63759c1a09a81321e6407300a87c20ca405b00a832a014800282087c208740530168046000807e014405b011802a0ca805216988a606f9f623779d6e42e9131014c02a0ca805a011402b01482ee4e781560c781ee011832201c81060aa89322fba1da3458dc275b802a03f943a807813901cc32224c8296000939e05580460c781ee0718c761808b32892a04a0d78f3e11989be1a8813a2ef892672e81960818ef67e2821e1ee80fe05a80720b589ee00f9c050c8d39e0c881550bbd39e25982ed0c8c52a077431f00080520c69c76041431b165802d049c9420e3411b04981190c1c22684842f73f6826d008c71e00842d71c380210acc71200842af1a78021098c68e00841af29c802105eca5e008416b1a48021059ca6a008412f22d802101cc6ca008406b2318021014c0020149c76014800201181ee16b860216684260389a9d014d39e011805207b82e273585ae4b891da77d806a56d9b8a0599591014c046000939e01485a64b88f463d0807203792c901cc8b20d48261014c04606f939e01492e2149816a01acbae2ef95ce4b24053011859289c8fbe20c40475638179000d58e01a893675d80020ab8245000c1de01a817a06f8136000807200880468888155011c89e23381ee00881be0338c5a249880a2308c0214c805201188463678cfa393884e06585220b5821e3a98abe3238bae20386fe402407379e8069011c2962f28045014c29681e80470118105000c00201c8139000c12e01c93fe4678002014412f43780732c2806b56380720ca88a670d8dd601a817a04d815604e9ba27819c9e0ac40730ca891e01a9b863769be2563817a04d81560b69cb27599e062509dca041406b0ca82f601a90f201c812e41d407320990de6e18dd6740952a01c406b0ca82f6209806a6ed93fd01ac32a0bd9b8637a8d7e01aa03207b406b0ca82f66e18dea35f806a0ac81ad0bdc1360ca891e209813a05e9d0a72c81ee01a8105073c1ce11a40eb834801700580e90b8c1ee142851a05540ab87588662f087fe1e580220b8842602a42e3241890254f86ee29b42df0f9802d0b4c71600882d21bb86fa59e42d31c5802259f86f26af429b00b843e0cc8335093c00a55a8121085c59a16581a5064e1c2518412b3d88aa22a9899e263837a47b8915005c20e040812a52f85fe00594d65228572064415f03c8bf1042ccb651b40b31c6802102bc24e02b806289197f502bc0ae093848e2e040af02b815e0fb93b102bc24e02b8d1a2e4a07502bc24e06a815e4f0810a26b912202b84822e040af18a8006401815e02b801e00682164f08a5613b889a1e8829a0b48cf20b88bfa02c88c60bd42177cc821a085824e39f89862e482de8178d190c0c716225802105ac59a05a42ff06a805e09342fb1b0802105adc92399863103fc8be00840fb75d8021020c08203f80fa05a40030008f7d02ac00202a42f70008c490bcc0022e542ef000a2c50bac00224a42e300082f10b6c00216e42d700092510b4c00219b42cf00093d50acc0024b942af0008a4d0aac00249142a700088f5010c00201042a30008c050a6c00286642970008f810a4c00245342830008f75038c002038427700082a909bc0024c742670009141097c0024c2425b0009085094c00247a4247000931508ec0024c4421f0009325084c0024514203000926d07fc0024c841e70009271078c0024cc41df0009151076c00249f41cb000911d070c00247041bb0009269069c00249d419b0008f19063c002423417b0009091056c00241841570009349050c0024d0413b000933504dc0024d341170009345044c0024a04107000927903fc01280889ee03e801202086f503ec0fa27880d62bb873a2168efd03ec01280840f3709801200240e70008a25032c716008409f08987bd026e0ea008407f16b9539012c5ae0124023563802101cc1ee01ac5f288f8045014c51e033862d011c0fa14c9aee0278ed1008c002011802225080e5008c00201180222299c363779d6e0148cfe44f405300080520838f5e479845a01a81aa3b1406b000845a01f92f601180520838f5e2d7806a2eb8bbe4c0853212c80723b1406b00080460088052229806a6538026499406b)) (q (ReplayFast.packedGroup 6 0x1dd9c26016406f05e800100ccb8a00c4043022800500cd23a000401308380120a3824200c82c601c81d2075818a21b89621629c0e32d4013054801100cc01201c81d2023948a04f8cb5004c06e0048032010933a3d54043026823e52282ca010406f026803201c886e0838962027823e01b948a092822226c89ba88fa16a10183ca2c88c81027c09a81d8d1a27e803201c886e083896202b8242389409b0b1833e522803202680123d5409b0938aea048403301c81d2075818a21b896200c82ca174827e32d8126162811900cc072074808e00b803232d835a165800500cc09a00c40830af93e220e40736e09cb606a81a202081a206a9b8208f9cb601c9cb60f0809e72d883a4f88e95027c2be3a5409b0268345023c2ca0b1a23e0018552023809b152854668e408f0b282c688f80060d18551020c01201cd3ca3a5405b3f0810e3a140570208001012c86222082d500acb8e000402348b802a008a1e202b403f115800500ac0223488aaa0fe98d9008c41e62f802234098820c29866846804a00898be620830a619849263198b232198c1008c04a008847601c805a008804a00a80ba0f79c2620680b201a803d00ac54260b98aa06184b60ae8d4e709849233698ba03b8056067402301682c262c804a0c480a200a84e213998aa010802215180060d68b82017822a073803900ae1ae00a8b82348827a73f407362a98b2001922e15183e262d405b012848e0c480a255d404b01c804a62f98ae0d2805a581404b0c9804a87a80ad01cc0720c398de0c5988501cd8be42698ad016cfca0c9404b012839e6388342643404b635834263b4043634803315d800500ac3e248b402363f98720cb98b5005c1ae0004007563800606e80320304007072804200180d6000843600588c2255894203380e21f182022b287ea1cb9e560be87926f2802a2b382365068022849968100ac72e035802a3c3404307280ce038841e010804738e9689010c01601a87ee00087c206b80f2016820100cd39e005c07200c80460128072011801600c809e01080d6020811e1ee929d011c032027804601c808e858800607c80d6472408f0118ede00c80720278002023804247287ea031809a03791d1023c07200c809e858800500cc07200c808e00582860358082047906a1e9906d023c032011904201c809e14988ae0a18dfa0014033011800200c90420318ea202340c701c804602785260659cc606c91d100cc07202780160009ed203fa1ce00c87de1f1906a41b872e0be9f4d027c04601c80323d391de005809e0319079027c07201191de012807201191de00580824af80771ee811d012c04a000404700c8046027803101cc03201c81da027800203a800601d81ba076803201c809e00080ea030c7da00140771f987c208082fa7f74073030800607681c201c815a07c81ba0358002254851a03680fe01d40db0359ed200040c30768136070407701d80da02681e501cc51a2fb8ea20d3819681481e500cc0c200080320308002076807203ac9660a180d605681f206e407307681122f988ae0a880c2000800624795ca70d859e3758dda3779d027338dc27b68af604182ea04d81c2075845a72d80720b38c8e03d8c2101cc7e624f81b2066812e01c80ea05281ba1eb820104dc8ae70d8dde370891e39287e6489813607941070448be600195ca167819a041820e0f585d271b81c206e8a4a079410700188ae70d8dde75b815a06f95c607240fb1fa80f9030c10603041372eb8139041c7ea041813504ec12e3c2413709d811f24d80f9041c29e02340c363e859a04181ba25087ee00187ea03041072d087462b1409f563809d030c0fe25c409f02781da05681be030800607c81ba03687ea03f80ea0b38f4a07240eb0989479036c19606c81be07688ae07982ce2499d663828da20349c1a03688da2b29441036c1be7e6826a08081320be9bc9030c1da22b809e056891e781896a3769be203080da09588ee38640db2448e19030c19675981b2079409f32884b630486120cf808f1fb800501fc72e01f40872499f3d01dcbbe1fc8bee6e295b61ec8e2e03086ea19e895e1ad82b101ce0e206d8e3678f82ae0214067035800100dc00206b805900aca9e342401b0be879e2c98001005ce02001c00644b400f0048001001c01601c800600f802a371813208381a614780ce10c80364ad82160278d61001c0160038146001401706982767864007006800601c92da069843200a8f3a0238dc61678016475400f00a8076036800e06a82fe017806639d827675582720ff8dc501dc07237892d901cc1a614780ce01c907206f88264b1889e01d81f501cc02a00d87d64ad87c6000402b06992de44b8432316802a3f191d500ad2de31681a644b8432033851e0d9907208381d601c859e72d813203a802a02792b503ad12e25d81a5027cd7235d9d6e33981ea06081961eb811e02592a501cc3ae18e882e32c405b0be82d5014c7d206b4047341800100ac5b67e89071) (ReplayFast.packedGroup 5 0x4800600a801203c800600082d28468012002400300480020af8009000c01203c894200180020c085960278106032842610787ba084400300480060004013004842e0019ad62d69ae1004c01210b800605587661d882d200780de00c80a605387ea0b5885e48e80ea0224033004842e00187660b4805e007810205a803a4d9801e2aa80120378766055800600c82d6217923a03a83f601f80ad00cc012001880600780de2aa815621c82fa02f815a02b8031007cd5a004842e00187660b4805e1d8876a05a818206180e602a81924b4401310b8006004801e81d82e606189fa2d3978e87481765a1401f25080121fa80060688aaa27d807204495162fc8c5e012806247f80da010801e029813603f8275010c9424f08109004c05a001c0e2004800625080fa10b9ab61fb8161004c0060038012028812202e8172347401300380f20699516043a1ea3da400701080120018942019800a01ba1ea09d812501bc00a27b80f2347876e02884f602683f20d54043001800d004c06e010800600380f2028800a87582de87a80b205b815e0fb819e004809501bc0060318a1e03080b601b89ea035406f00180c601b89ee002406f03180c20204043001816601b8092003808e3ad80d6010813d024c16601b80c603080b6035808302d812e010c09a0674007001804203881b28788091010c00606c87ea1dd826285080e210b829a05b81760fd978a2d2978d001c042020828a278814a05580e20db8d42001404301080e28788f61010c0e2278816a05580d604687621da87661fa809e010817a04a8db603981aa87588660ac41b327881a103fc0fe0b5408b2d0905101ccb42022400301c8001014c05200040ab2d080a9020cb4202041670598001057c15e00041631508215001c16200141af093800103cc0f2000400b002800106ac55e00141a70fe8001068cb4270e419f0c18005013c04e000419b714800505fc17e000418b0a18001061cb4208b41832d09c5d05ecc0e00141731509c6905acb424f8415b7348005055cb4273f414b2d09449051cb06000413f0018bd60004137417800504bcf22000412783f8005046cb4263641132d08d09043c5428974107000913a00140f70008ce200140ef727800503adcae00140df1508cf5036c54270840d75088005031cb7200040c32da800102ecb0e00040b3089800502bcb422cf40a32e18001027c21a001409b1198005023c5fe001408b636a1aa03240732e3a11a002405b))) (q (q (ReplayFast.packedGroup 4 0x96400b00188a60038bae009800200188a670d8dd6706958e007859e1f09fae04c8012097800a006401f000800607e800200188a670d8dde75b802a00582760038bae5638df60659482066803e0048021005c002563802a0bc800200188a6563891e25a8dde75b8cfe00e87da09440131f68007000958e00a801601e958e00a801200d8005004d58e00a88260788012316801e0454013000958e00a823a2b5800e2eb87d2227808619e80121eb81fd007c002563802a08e87d201a802e01482823a08031003c00e00080e23a0801d003c00e00bd58e00a829210780e20dc4017563802a0a4841e03880ce011400f005800b38e800e034968a00080d200b839e0da800a5b6956a59b40170c680f6229891e25a8dd60058002563802a01e87da006826e09481527698259008c25233f8265005c13a003802a00e8276008958e00582a6649403b000958e00a9fa201e401701a801640240370be804d00ccbfa30f82322f18bce39d81467d5402b01d8002062805600a803242d402b00089367a7805600a93ae00cc7d2047402b000805625981f2047825e034817e6bd80f60bd4007001818d007c00206b8f69001c0020018239004c06a00d400707c8141000c0e2) (ReplayFast.packedGroup 1 0x800e00280e26b84003000a256001400f10b8005002caca001c00e2eb80062298026002802a005827603b400b0008006005958e00287da)) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2249:=zu 43 0 [42,47,11] (by decide)
  have Z2251:=zu 43 0 [42,35,11] (by decide)
  have Z2252:=zu 43 0 [42,59,11] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  intro h8 h12 h16 h22 h40 h62 h64 h76 h78 h84 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u104 := (R u40 (m.sepC 39 (by decide)) 40)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25615 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [47,59] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1194 87),(zp true [47,55,59] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1412,(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1412,Z1412⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(zp true [26,35,37] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u87 Z1613 87),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 51 4 (by decide))⟩,⟨⟨Z991,(zp true [31,35,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1873,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨(R Z2810 u23 23),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(zp true [26,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [14,26,28] [] 0 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(zp false [5,17] [46] 0 1 (by decide)),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨bk43.2.1.1.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩,⟨⟨(R u87 Z342 87),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1466,(zp false [23,51] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 21 3 (by decide))⟩,⟨⟨(R u78 Z710 78),(zp true [26,41,47] [] 0 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1656,(zp false [3,18,23] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2645,(zp false [20,27,51] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 59 5 (by decide))⟩,⟨⟨Z1007,(zp true [31,47,59] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1939,(zp false [5,17,53] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2840,(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2840,Z2840⟩,(zp true [28,55] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [14,31,35] [] 0 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u90 Z1341 90),(zp false [6,27] [46] 0 1 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1516 u94 94),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z758,(zp true [28,31,62] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1754,(zp false [3,23,53] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2678 u84 84),(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zp true [14,26] [16] 1 0 (by decide))⟩,⟨⟨(R u22 Z1103 22),(zp true [35,41,55] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R Z1995 u104 104),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u104 104),(zp true [31,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [14,37,59] [] 0 0 (by decide)),Z141,Z141⟩,⟨Z1365,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1365,Z1365⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(zp true [26,28,31] [] 0 0 (by decide)),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1588,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1588,Z1588⟩,⟨Z2522,(zp false [18,20,23] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 42 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,38,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u62 (R u22 Z2743 22) 62),(zp false [23,33,53] [] 0 0 (by decide)),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1177 87),(zp true [37,41,62] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26),(zp true [37,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [59,62] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u87 Z1200 87),(zp false [3,17] [46] 0 1 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2176,(zp false [6,27,53] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u12 Z1421 12),(zp false [18,53] [40] 1 0 (by decide)),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨bk109.2.1.2.1.1,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [26,35,55] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1617,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z1617,Z1617⟩,⟨bk49.2.1.2.1.1,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 54 2 (by decide))⟩,⟨⟨Z995,(zp true [31,37,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R Z1885 u104 104),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2818,(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2818,Z2818⟩,(zp true [26,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [14,26,47] [] 0 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1279 u26 26),(zp false [5,23] [46] 0 1 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨(R u87 Z346 87),(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1477,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1477,Z1477⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,20,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 24 5 (by decide))⟩,⟨⟨(R u78 Z719 78),(zp true [26,47,55] [] 0 0 (by decide)),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R Z1672 u94 94),(zp false [3,18,53] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2650,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z2650,Z2650⟩,(zb 61 1 (by decide))⟩,⟨⟨(R u22 Z1051 22),(zp true [35,37,38] [] 0 0 (by decide)),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u40 Z1955 40),(zp false [5,18,20] [] 0 0 (by decide)),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2847,(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2847,Z2847⟩,(zp true [28,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [14,31,55] [] 0 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u90 Z1348 90),(zp false [6,53] [46] 0 1 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (R u62 (zl 61 0 [60,63,57,53,29] (by decide)) 62) u64 64)⟩,⟨⟨Z455,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z455,Z455⟩,⟨(R u62 Z1523 62),(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94) u128 128),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨Z775,(zp true [28,35,55] [] 0 0 (by decide)),Z775,Z775⟩,⟨Z1769,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1769,Z1769⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,27,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zp true [14,35] [16] 0 0 (by decide))⟩,⟨⟨(R u22 Z1107 22),(zp true [35,47,62] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z2043 u104 104),(zp false [5,23,57] [] 0 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(m.sepC 56 (by decide)),(zp true [35,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(zp true [14,38,59] [] 0 0 (by decide)),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1383,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),Z1383,Z1383⟩,⟨bk45.1.2.2.1.2.2,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,28,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1601,(zp false [3,5,6] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [18,20,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u22 Z895 22),(zp true [28,41,62] [] 0 0 (by decide)),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u62 (R u22 Z2752 22) 62),(zp false [23,51,57] [] 0 0 (by decide)),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1181 87),(zp true [37,55,62] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u40 (R u8 Z2062 8) 40),(zp false [5,51,53] [] 0 0 (by decide)),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90),(zp true [38,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1214 22),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2203,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z2203,Z2203⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1431,(zp false [20,53] [40] 1 0 (by decide)),Z1431,Z1431⟩,⟨bk45.2.1.2.2.1,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [26,37,47] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1626,(zp false [3,17,20] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.2.2.1,(zp false [20,23,30] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 56 1 (by decide))⟩,⟨⟨Z999,(zp true [31,38,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R Z1889 u104 104),(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u87 Z2822 87),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩,(zp true [28,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [14,28,31] [] 0 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u90 Z1286 90),(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u62 bk45.2.2.2.1.2.1 62)⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1505,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z1505,Z1505⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 28 0 (by decide))⟩,⟨⟨(R (R u78 Z723 78) u94 94),(zp true [26,55,62] [] 0 0 (by decide)),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R (R Z1677 u94 94) u128 128),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2662,(zp false [20,30,53] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 61 5 (by decide))⟩,⟨⟨(R Z1093 u86 86),(zp true [35,37,59] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1979,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),Z1979,Z1979⟩,⟨(R u40 Z2856 40),(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 Z2856 40),(R u40 Z2856 40)⟩,(zp true [31,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,35,38] [] 0 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R u90 Z1355 90) u94 94),(zp false [9,53] [40] 1 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1573,(zp false [33,53] [40] 1 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 41 0 (by decide))⟩,⟨⟨Z813,(zp true [28,37,41] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1774,(zp false [3,27,53] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zp true [14,38] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1111 22),(zp true [37,38,41] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2048,(zp false [5,27,33] [] 0 0 (by decide)),Z2048,Z2048⟩,bk113.2.2.2.1.2.1,(zp true [35,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(zp true [14,47,55] [] 0 0 (by decide)),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1388,(zp false [17,23] [40] 1 0 (by decide)),Z1388,Z1388⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u12 Z568 12),(zp true [26,28,62] [] 0 0 (by decide)),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1605,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1605,Z1605⟩,⟨bk113.1.2.2.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 47 4 (by decide))⟩,⟨⟨Z936,(zp true [28,55,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u40 Z1838 40),(R (R (zp false [3,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 Z1838 40),(R u40 Z1838 40)⟩,⟨(R Z2781 u126 126),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zp true [26,28] [16] 1 0 (by decide))⟩,⟨⟨(R u87 Z1185 87),(zp true [38,47,62] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u40 Z2066 40),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 Z2066 40),(R u40 Z2066 40)⟩,bk43.2.2.2.2.1.1,(zp true [38,59] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u8 Z1218 8),(R (R (zp false [3,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 59 1 [58,51,27] (by decide))⟩,⟨⟨Z300,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),Z300,Z300⟩,⟨(R u90 Z1443 90),(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,18,27] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u78 Z698 78),(zp true [26,38,47] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(zp false [3,17,51] [] 0 0 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 59 1 (by decide))⟩,⟨⟨Z1003,(zp true [31,41,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk109.1.1.2.2.1,(zp false [5,17,27] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u87 Z2831 87),(R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(zp true [28,41] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [14,28,47] [] 0 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1306,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1306,Z1306⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u8 Z365 8),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1510,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1510,Z1510⟩,⟨(R Z2483 u104 104),(zp false [17,23,57] [] 0 0 (by decide)),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(zb 31 2 (by decide))⟩,⟨⟨(R Z748 u16 16),(zp true [28,31,41] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,23,27] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2671,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z2671,Z2671⟩,(zb 62 2 (by decide))⟩,⟨⟨(R u22 Z1099 22),(zp true [35,38,55] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1991 u104 104),(zp false [5,20,51] [] 0 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2873,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z2873,Z2873⟩,(zp true [31,47] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,35,59] [] 0 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1579,(zp false [51,57] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [28,38,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1782,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1782,Z1782⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zp true [14,55] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1115 22),(zp true [37,38,62] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u40 Z2054 40),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u62 (zu 57 0 [56,59,61] (by decide)) 62),(zp true [35,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.1.2.2,(zp true [14,55,62] [] 0 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1408,(zp false [17,51] [46] 0 1 (by decide)),Z1408,Z1408⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 9 1 (by decide))⟩,⟨⟨(R (R u12 Z588 12) u16 16),(zp true [26,31,47] [] 0 0 (by decide)),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u87 Z1609 87),(zp false [3,6,30] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 48 1 (by decide))⟩,⟨⟨(R u87 Z980 87),(zp true [31,35,38] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u40 Z1850 40),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(zp true [26,37] [32] 0 1 (by decide))⟩,⟨⟨(R u87 Z1189 87),(zp true [41,47,55] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk43.2.2.2.2.2.1,(zp true [41,59] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [47,62] [16] 1 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u87 Z1196 87),(zp true [47,55,62] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp false [6,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk107.2.2.2.1.1⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1413,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1413,Z1413⟩,⟨bk109.1.2.1.2.2.1,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [26,35,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1614,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1614,Z1614⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 51 5 (by decide))⟩,⟨⟨Z992,(zp true [31,35,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1879,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1879,Z1879⟩,⟨Z2815,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩,(zp true [26,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [14,26,31] [] 0 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1254,(zp false [5,18] [40] 1 0 (by decide)),Z1254,Z1254⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩,⟨⟨(R u87 Z343 87),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1467,(zp false [23,51] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,20,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 24 1 (by decide))⟩,⟨⟨(R u78 Z712 78),(zp true [26,41,55] [] 0 0 (by decide)),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1657,(zp false [3,18,27] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨Z2646,(zp false [20,27,53] [] 0 0 (by decide)),Z2646,Z2646⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1008,(zp true [31,47,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1943,(zp false [5,17,54] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2841,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩,(zp true [28,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [14,31,37] [] 0 0 (by decide)),Z87,Z87⟩,⟨(R u90 Z1342 90),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1517 u94 94),(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94) u128 128),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 33 0 (by decide))⟩,⟨⟨Z772,(zp true [28,35,38] [] 0 0 (by decide)),Z772,Z772⟩,⟨Z1755,(zp false [3,23,54] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2679 u84 84),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zp true [14,26] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1104 22),(zp true [35,41,62] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1996,(zp false [5,23,51] [] 0 0 (by decide)),Z1996,Z1996⟩,(R (R (zl 55 1 [54,53,63,39,23] (by decide)) u104 104) u128 128),(zp true [31,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(zp true [14,37,62] [] 0 0 (by decide)),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1371,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,28,35] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1591,(R (R (zp false [53,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1591,Z1591⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 44 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,41,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u62 Z2748 62),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1178 87),(zp true [37,47,55] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90),(zp true [37,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1201,(zp false [3,18] [46] 0 1 (by decide)),Z1201,Z1201⟩,⟨Z2177,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2177,Z2177⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1422,(R (R (zp false [18,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1422,Z1422⟩,⟨(R u109 Z2328 109),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 14 2 (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [26,35,59] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1618 87),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [18,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(m.conC 3 (by decide))⟩,⟨⟨Z996,(zp true [31,37,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R Z1886 u104 104),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2819,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u128 128),Z2819,Z2819⟩,(zp true [26,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [14,26,55] [] 0 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u90 Z1281 90),(zp false [5,24] [40] 1 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R Z348 u72 72),(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1490,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1490,Z1490⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 26 0 (by decide))⟩,⟨⟨(R (R u78 Z720 78) u94 94),(zp true [26,47,59] [] 0 0 (by decide)),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2651,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z2651,Z2651⟩,(m.conC 7 (by decide))⟩,⟨⟨(R Z1068 u23 23),(zp true [35,37,41] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u40 Z1956 40),(zp false [5,18,27] [] 0 0 (by decide)),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R u40 Z2850 40),(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u40 Z2850 40),(R u40 Z2850 40)⟩,(zp true [28,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,31,59] [] 0 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u90 Z1349 90),(zp false [6,54] [46] 0 1 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (R u62 (zl 61 0 [60,63,57,45,29] (by decide)) 62) u64 64)⟩,⟨⟨Z459,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z459,Z459⟩,⟨(R u62 (R u22 Z1528 22) 62),(zp false [30,53] [40] 1 0 (by decide)),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 33 4 (by decide))⟩,⟨⟨Z776,(zp true [28,35,59] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1770,(zp false [3,27,30] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,27,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zp true [14,35] [16] 1 0 (by decide))⟩,⟨⟨(R u22 Z1108 22),(zp true [35,55,59] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z2044 u104 104),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,bk49.2.2.2.1.1,(zp true [35,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u12 Z161 12),(zp true [14,38,62] [] 0 0 (by decide)),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1384,(zp false [17,18] [46] 0 1 (by decide)),Z1384,Z1384⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1602,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1602,Z1602⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,23,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 47 0 (by decide))⟩,⟨⟨(R Z907 u26 26),(zp true [28,47,55] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1182 87),(zp true [37,59,62] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u40 Z2063 40),(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 Z2063 40),(R u40 Z2063 40)⟩,(R u90 (zu 57 1 [49,41,25] (by decide)) 90),(zp true [38,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 (R u8 Z1215 8) 22),(zp false [3,51] [46] 0 1 (by decide)),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2204,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z2204,Z2204⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨(R u78 Z282 78),(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u12 Z1432 12),(zp false [20,53] [46] 0 1 (by decide)),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 17 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [26,37,55] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1627,(zp false [3,17,23] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 57 3 (by decide))⟩,⟨⟨Z1000,(zp true [31,38,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1890,(zp false [5,17,18] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u87 Z2823 87),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(zp true [28,37] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [14,28,35] [] 0 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u90 Z1287 90),(zp false [5,53] [40] 1 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨(R u8 Z359 8),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1506,(zp false [27,53] [40] 1 0 (by decide)),Z1506,Z1506⟩,⟨Z2435,(zp false [17,23,30] [] 0 0 (by decide)),Z2435,Z2435⟩,(m.conC 5 (by decide))⟩,⟨⟨Z724,(zp true [28,31,35] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,20,51] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2665,(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z2665,Z2665⟩,(zb 62 0 (by decide))⟩,⟨⟨(R u22 Z1096 22),(zp true [35,37,62] [] 0 0 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1988,(zp false [5,20,23] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨(R u40 Z2859 40),(zp false [51,53,54] [] 0 0 (by decide)),(R u40 Z2859 40),(R u40 Z2859 40)⟩,(zp true [31,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [14,35,41] [] 0 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R u78 Z492 78),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1575,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1575,Z1575⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u78 Z819 78),(zp true [28,37,47] [] 0 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1775,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z1775,Z1775⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zp true [14,41] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1112 22),(zp true [37,38,47] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u40 Z2050 40),(zp false [5,27,51] [] 0 0 (by decide)),(R u40 Z2050 40),(R u40 Z2050 40)⟩,bk113.2.2.2.2.2.2,(zp true [35,47] [32] 0 0 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(zp true [14,47,59] [] 0 0 (by decide)),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1391,(zp false [17,23] [46] 0 1 (by decide)),Z1391,Z1391⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u12 Z579 12),(zp true [26,31,35] [] 0 0 (by decide)),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u87 Z1606 87),(zp false [3,5,53] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨(R Z959 u23 23),(zp true [28,55,62] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1840,Z1840⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(zp true [26,28] [32] 0 1 (by decide))⟩,⟨⟨(R u87 Z1186 87),(zp true [38,55,59] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,bk43.2.2.2.2.1.2,(zp true [38,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u8 Z1220 8),(zp false [5,6] [46] 0 1 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R u8 Z309 8),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1446,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1446,Z1446⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 18 5 (by decide))⟩,⟨⟨(R u78 Z699 78),(zp true [26,38,55] [] 0 0 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(zp false [3,17,53] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2626,(zp false [20,24,53] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 59 2 (by decide))⟩,⟨⟨Z1004,(zp true [31,41,55] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u87 Z2832 87),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(zp true [28,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [14,28,55] [] 0 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u90 Z1335 90),(zp false [6,17] [46] 0 1 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R Z1513 u94 94),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R Z2484 u128 128),(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 31 3 (by decide))⟩,⟨⟨(R Z749 u16 16),(zp true [28,31,47] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2675,(zp false [20,53,57] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 62 4 (by decide))⟩,⟨⟨(R u22 Z1100 22),(zp true [35,38,59] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1992 u104 104),(zp false [5,20,53] [] 0 0 (by decide)),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2879,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z2879,Z2879⟩,(zp true [31,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,37,38] [] 0 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1360,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1360,Z1360⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u90 Z505 90),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1582,(R (R (zp false [51,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1582,Z1582⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 42 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [28,38,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1784,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [14,59] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1119 22),(zp true [37,41,47] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u40 Z2055 40),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u62 (zu 57 0 [56,61,41] (by decide)) 62),(zp true [37,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1409,(zp false [17,53] [40] 1 0 (by decide)),Z1409,Z1409⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R u12 Z590 12) u16 16),(zp true [26,31,55] [] 0 0 (by decide)),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1610,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),Z1610,Z1610⟩,⟨bk113.1.2.2.2.1,(zp false [18,27,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 48 4 (by decide))⟩,⟨⟨(R u87 Z981 87),(zp true [31,35,41] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1853,(zp false [5,6,53] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2787,(zp false [24,30,53] [] 0 0 (by decide)),Z2787,Z2787⟩,(zp true [26,38] [32] 0 1 (by decide))⟩,⟨⟨(R u87 Z1190 87),(zp true [41,47,59] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk107.2.2.2.2.1.1,(zp true [47,55] [16] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [47,62] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 Z1197 87),(zp true [47,59,62] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),Z2155,Z2155⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u12 Z1419 12),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨bk109.1.2.1.2.1,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [26,35,41] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u87 Z1615 87),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2574,(R (R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2574,Z2574⟩,(zb 54 0 (by decide))⟩,⟨⟨Z993,(zp true [31,37,38] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1883,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1883,Z1883⟩,⟨Z2816,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩,(zp true [26,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,26,37] [] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1275 u26 26),(zp false [5,20] [46] 0 1 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.1.2.1.2,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z344,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z344,Z344⟩,⟨Z1468,(zp false [23,53] [40] 1 0 (by decide)),Z1468,Z1468⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,20,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 24 2 (by decide))⟩,⟨⟨(R u78 Z715 78),(zp true [26,41,59] [] 0 0 (by decide)),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1659,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1659,Z1659⟩,⟨Z2647,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u128 128),Z2647,Z2647⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1009,(zp true [31,55,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u40 Z1944 40),(zp false [5,17,57] [] 0 0 (by decide)),(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨(R u40 Z2843 40),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u40 Z2843 40),(R u40 Z2843 40)⟩,(zp true [28,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [14,31,38] [] 0 0 (by decide)),Z88,Z88⟩,⟨(R u90 Z1343 90),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2241 107),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 (zu 61 0 [57,45,29] (by decide)) 62)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1518,(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94) u128 128),Z1518,Z1518⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z773,(zp true [28,35,41] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1756,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u128 128),Z1756,Z1756⟩,⟨(R Z2680 u84 84),(zp false [23,24,53] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zp true [14,28] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1105 22),(zp true [35,47,55] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u40 Z2006 40),(zp false [5,23,53] [] 0 0 (by decide)),(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u104 104) u128 128),(zp true [35,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(zp true [14,38,47] [] 0 0 (by decide)),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1377,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1377,Z1377⟩,⟨(R Z2294 u76 76),(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,28,37] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1599,(R (R (zp false [54,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1599,Z1599⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [28,41,55] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,33,57] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u62 (R u22 Z2749 22) 62),(zp false [23,51,53] [] 0 0 (by decide)),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,(R (zp true [19,38] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1179 87),(zp true [37,47,62] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u40 Z2060 40),(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u40 Z2060 40),(R u40 Z2060 40)⟩,(R u90 (zu 57 1 [56,41,25] (by decide)) 90),(zp true [37,59] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1212 22),(zp false [3,23] [40] 1 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2178,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z244,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z244,Z244⟩,⟨(R u12 Z1423 12),(zp false [20,23] [46] 0 1 (by decide)),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,35,62] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1621,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z1621,Z1621⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 54 5 (by decide))⟩,⟨⟨Z997,(zp true [31,37,59] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1887,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,⟨(R u87 Z2820 87),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(zp true [28,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,26,59] [] 0 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u90 Z1283 90),(zp false [5,27] [40] 1 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R u8 Z354 8),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1503,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1503,Z1503⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 26 2 (by decide))⟩,⟨⟨(R (R u78 Z721 78) u94 94),(zp true [26,47,62] [] 0 0 (by decide)),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R (R Z1674 u94 94) u128 128),(zp false [3,20,23] [] 0 0 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2659,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2659,Z2659⟩,(zb 61 2 (by decide))⟩,⟨⟨(R u87 Z1082 87),(zp true [35,37,47] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1962,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z1962,Z1962⟩,⟨(R u40 Z2852 40),(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 Z2852 40),(R u40 Z2852 40)⟩,(zp true [28,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,31,62] [] 0 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u90 Z1353 90),(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (R u62 (zl 61 0 [60,63,53,45,29] (by decide)) 62) u64 64)⟩,⟨⟨(R u12 Z474 12),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨bk113.1.1.1.1.2.1,(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 34 5 (by decide))⟩,⟨⟨(R u78 Z806 78),(zp true [28,35,62] [] 0 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1771,(zp false [3,27,33] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.2.2.1.2.1,(zp false [23,27,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zp true [14,35] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1109 22),(zp true [35,55,62] [] 0 0 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z2046 u104 104),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(zl 56 0 [57,58,60,40,24] (by decide)),(zp true [35,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(zp true [14,41,47] [] 0 0 (by decide)),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1385,(zp false [17,20] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,28,55] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u87 Z1603 87),(zp false [3,5,23] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 47 1 (by decide))⟩,⟨⟨(R u90 Z929 90),(zp true [28,47,59] [] 0 0 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1833,(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z1833,Z1833⟩,⟨Z2763,(zp false [23,53,54] [] 0 0 (by decide)),Z2763,Z2763⟩,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1183 87),(zp true [38,41,47] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u40 (R u8 Z2064 8) 40),(zp false [5,53,54] [] 0 0 (by decide)),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126),(zp true [38,55] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1216 22),(zp false [3,53] [40] 1 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2206,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z2206,Z2206⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R u78 Z291 78),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u12 Z1433 12),(zp false [20,54] [46] 0 1 (by decide)),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [17,18,20] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 18 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,37,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1630,(zp false [3,17,27] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.2.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1001,(zp true [31,38,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨bk45.1.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u87 Z2828 87),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(zp true [28,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [14,28,37] [] 0 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1292,(zp false [5,57] [40] 1 0 (by decide)),Z1292,Z1292⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1507,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1507,Z1507⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [17,23,51] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(zb 31 0 (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [28,31,37] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,20,53] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2666,(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),Z2666,Z2666⟩,(m.conC 6 (by decide))⟩,⟨⟨(R u22 Z1097 22),(zp true [35,38,41] [] 0 0 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1989,(zp false [5,20,27] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨Z2867,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),Z2867,Z2867⟩,(zp true [31,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,35,47] [] 0 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u90 Z1357 90),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1576,(zp false [51,53] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.1.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 41 2 (by decide))⟩,⟨⟨(R (R Z828 u72 72) u76 76),(zp true [28,37,59] [] 0 0 (by decide)),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1780,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z1780,Z1780⟩,⟨bk113.2.2.1.1.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zp true [14,47] [16] 1 0 (by decide))⟩,⟨⟨(R u22 Z1113 22),(zp true [37,38,55] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u40 Z2051 40),(zp false [5,27,53] [] 0 0 (by decide)),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(zl 56 1 [57,58,60,40,24] (by decide)),(zp true [35,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(zp true [14,47,62] [] 0 0 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1392,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1392,Z1392⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 7 4 (by decide))⟩,⟨⟨(R (R u12 Z586 12) u16 16),(zp true [26,31,37] [] 0 0 (by decide)),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u87 Z1607 87),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 47 5 (by decide))⟩,⟨⟨(R Z962 u23 23),(zp true [28,59,62] [] 0 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1841,(zp false [5,6,17] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,(zp true [26,35] [16] 1 0 (by decide))⟩,⟨⟨(R u87 Z1187 87),(zp true [38,55,62] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,bk43.2.2.2.1.2.2,(zp true [38,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zu 59 1 [51,43,27] (by decide))⟩,⟨⟨(R u87 Z340 87),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1452 90),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.2.1.2.2.1,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u78 Z702 78),(zp true [26,38,59] [] 0 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2628,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),Z2628,Z2628⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1005,(zp true [31,41,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u87 Z2833 87),(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(zp true [28,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [14,28,59] [] 0 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u90 Z1336 90),(zp false [6,18] [46] 0 1 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R Z1514 u94 94),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(zb 31 4 (by decide))⟩,⟨⟨Z750,(zp true [28,31,55] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1731,(zp false [3,23,33] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2676 u84 84),(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 62 5 (by decide))⟩,⟨⟨(R u22 Z1101 22),(zp true [35,38,62] [] 0 0 (by decide)),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1993 u104 104),(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R (zp false [53,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,(zp true [31,47] [32] 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,37,41] [] 0 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1361,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1361,Z1361⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z512,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z512,Z512⟩,⟨Z1584,(zp false [53,54] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 42 1 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [28,38,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2731,(zp false [23,30,53] [] 0 0 (by decide)),Z2731,Z2731⟩,(zp true [14,62] [32] 0 1 (by decide))⟩,⟨⟨(R u87 Z1175 87),(zp true [37,41,55] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u40 (R u8 Z2056 8) 40),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R u62 (zu 57 0 [59,61,49] (by decide)) 62),(zp true [37,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1410,(zp false [17,53] [46] 0 1 (by decide)),Z1410,Z1410⟩,⟨bk109.2.1.1.1.2,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u94 94) u128 128),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 11 0 (by decide))⟩,⟨⟨(R (R u12 Z591 12) u16 16),(zp true [26,31,59] [] 0 0 (by decide)),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1611,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1611,Z1611⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 48 5 (by decide))⟩,⟨⟨(R Z986 u84 84),(zp true [31,35,47] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1856 40),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2795,(R (R (zp false [24,30,63] [] 0 0 (by decide)) u64 64) u128 128),Z2795,Z2795⟩,(zp true [26,41] [32] 0 1 (by decide))⟩,⟨⟨(R u87 Z1192 87),(zp true [41,47,62] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.2.1.2,(zp true [47,55] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [55,59] [16] 1 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u87 Z1199 87),(zp true [55,59,62] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2175,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1420,(zp false [18,51] [46] 0 1 (by decide)),Z1420,Z1420⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [26,35,47] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1616 87),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,53,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 54 1 (by decide))⟩,⟨⟨Z994,(zp true [31,37,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R Z1884 u104 104),(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u87 Z2817 87),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(zp true [26,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [14,26,38] [] 0 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1276 u26 26),(zp false [5,23] [40] 1 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2225 43),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨(R u87 Z345 87),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1471,(zp false [23,53] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 24 4 (by decide))⟩,⟨⟨(R (R u78 Z718 78) u94 94),(zp true [26,41,62] [] 0 0 (by decide)),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1668,(zp false [3,18,51] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨Z2648,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(zb 61 0 (by decide))⟩,⟨⟨Z1042,(zp true [31,55,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1949,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u128 128),Z1949,Z1949⟩,⟨(R u40 Z2846 40),(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u40 Z2846 40),(R u40 Z2846 40)⟩,(zp true [28,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [14,31,47] [] 0 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u90 Z1347 90),(zp false [6,53] [40] 1 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2242,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Z2242,Z2242⟩,(R (R u62 (zl 61 0 [60,63,57,53,45] (by decide)) 62) u64 64)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u22 Z1521 22),(R (R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94) u128 128),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z774,(zp true [28,35,47] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1768,(R (R (zp false [3,24,63] [] 0 0 (by decide)) u64 64) u128 128),Z1768,Z1768⟩,⟨Z2681,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩,(zp true [14,31] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1106 22),(zp true [35,47,59] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2008,(zp false [5,23,54] [] 0 0 (by decide)),Z2008,Z2008⟩,(R (R (zl 55 1 [53,51,63,39,23] (by decide)) u104 104) u128 128),(zp true [35,38] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(zp true [14,38,55] [] 0 0 (by decide)),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1378,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1378,Z1378⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,28,38] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u87 Z1600 87),(R (R (zp false [57,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk49.1.2.1.2.1,(zp false [18,20,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 44 4 (by decide))⟩,⟨⟨Z883,(zp true [28,41,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u22 Z2750 22),(zp false [23,51,54] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1180 87),(zp true [37,55,59] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u40 Z2061 40),(zp false [5,30,53] [] 0 0 (by decide)),(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90),(zp true [37,62] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 (R u8 Z1213 8) 22),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2202,(R (R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2202,Z2202⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z247,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z247,Z247⟩,⟨(R u12 Z1430 12),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 14 5 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,37,41] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1625,(zp false [3,17,18] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(m.conC 9 (by decide))⟩,⟨⟨Z998,(zp true [31,37,62] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R Z1888 u104 104),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2821,(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z2821,Z2821⟩,(zp true [28,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [14,26,62] [] 0 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u90 Z1284 90),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u62 bk45.2.2.2.1.2.2 62)⟩,⟨⟨(R u8 Z356 8),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1504,(zp false [24,53] [40] 1 0 (by decide)),Z1504,Z1504⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 26 4 (by decide))⟩,⟨⟨(R (R u78 Z722 78) u94 94),(zp true [26,55,59] [] 0 0 (by decide)),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [3,20,27] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2660,(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94) u128 128),Z2660,Z2660⟩,(zb 61 4 (by decide))⟩,⟨⟨(R u87 Z1083 87),(zp true [35,37,55] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1976,(zp false [5,18,53] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2853,(R (R (zp false [30,57,63] [] 0 0 (by decide)) u64 64) u128 128),Z2853,Z2853⟩,(zp true [31,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,35,37] [] 0 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R (R u62 (zl 61 0 [63,57,53,45,29] (by decide)) 62) u64 64)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1572,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨(R u78 Z807 78),(zp true [28,37,38] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1772,(zp false [3,27,51] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.2.1.2.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zp true [14,37] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1110 22),(zp true [35,59,62] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z2047 u104 104),(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,bk113.2.2.2.2.1.1,(zp true [35,47] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zp true [14,41,55] [] 0 0 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1386,(zp false [17,20] [46] 0 1 (by decide)),Z1386,Z1386⟩,⟨(R u45 Z2312 45),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z559 u76 76),(zp true [26,28,59] [] 0 0 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1604,(zp false [3,5,27] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 47 2 (by decide))⟩,⟨⟨(R (R Z932 u84 84) u86 86),(zp true [28,47,62] [] 0 0 (by decide)),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1837,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z1837,Z1837⟩,⟨Z2772,(zp false [23,53,57] [] 0 0 (by decide)),Z2772,Z2772⟩,(zp true [26,28] [16] 0 0 (by decide))⟩,⟨⟨(R u87 Z1184 87),(zp true [38,47,55] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,(m.sepC 58 (by decide)),(zp true [38,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1440 90),(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk109.2.2.1.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 18 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,37,62] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1636,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1636,Z1636⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 59 0 (by decide))⟩,⟨⟨Z1002,(zp true [31,38,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨bk109.1.1.2.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u87 Z2829 87),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(zp true [28,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [14,28,38] [] 0 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1293,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1293,Z1293⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1509,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1509,Z1509⟩,⟨(R (R Z2482 u104 104) u128 128),(zp false [17,23,53] [] 0 0 (by decide)),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(zb 31 1 (by decide))⟩,⟨⟨(R Z747 u16 16),(zp true [28,31,38] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp false [3,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2668,(zp false [20,51,53] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 62 1 (by decide))⟩,⟨⟨(R u22 Z1098 22),(zp true [35,38,47] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1990 u104 104),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2870,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),Z2870,Z2870⟩,(zp true [31,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,35,55] [] 0 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u78 Z503 78),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1578,(zp false [51,53] [46] 0 1 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 41 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,37,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1781,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [14,47] [32] 0 1 (by decide))⟩,⟨⟨(R u22 Z1114 22),(zp true [37,38,59] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u40 (R u8 Z2053 8) 40),(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u128 128),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,(m.sepC 57 (by decide)),(zp true [35,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zp true [14,55,59] [] 0 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1407,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1407,Z1407⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R (R u12 Z587 12) u16 16),(zp true [26,31,38] [] 0 0 (by decide)),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1608,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1608,Z1608⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 48 0 (by decide))⟩,⟨⟨(R u87 Z979 87),(zp true [31,35,37] [] 0 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u40 Z1849 40),(zp false [5,6,27] [] 0 0 (by decide)),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(zp true [26,35] [32] 0 1 (by decide))⟩,⟨⟨(R u87 Z1188 87),(zp true [38,59,62] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,bk43.2.2.2.1.2.1,(zp true [41,47] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 Z1236 87),(zp false [5,17] [40] 1 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨bk43.1.2.2.1.1,(zp false [9,23,51] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z341,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z341,Z341⟩,⟨(R (R Z1464 u76 76) u84 84),(zp false [23,33] [40] 1 0 (by decide)),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,18,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u78 Z708 78),(zp true [26,38,62] [] 0 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(zp false [3,18,20] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2633,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2633,Z2633⟩,(zb 59 4 (by decide))⟩,⟨⟨Z1006,(zp true [31,47,55] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2834,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2834,Z2834⟩,(zp true [28,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [14,28,62] [] 0 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u90 Z1337 90),(zp false [6,20] [46] 0 1 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk107.1.2.1.2.2.2,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R Z1515 u94 94),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2486 u104 104) u128 128),(zp false [17,27,51] [] 0 0 (by decide)),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(zb 31 5 (by decide))⟩,⟨⟨Z755,(zp true [28,31,59] [] 0 0 (by decide)),Z755,Z755⟩,⟨Z1742,(zp false [3,23,51] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2677 u84 84),(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84)⟩,⟨⟨(R u22 Z1102 22),(zp true [35,41,47] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1994,(zp false [5,23,27] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R Z2888 u128 128),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(zp true [31,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [14,37,55] [] 0 0 (by decide)),Z139,Z139⟩,⟨Z1362,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1362,Z1362⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1585,(zp false [53,57] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨(R u113 Z2521 113),(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [28,38,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1807,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1807,Z1807⟩,⟨Z2734,(zp false [23,33,51] [] 0 0 (by decide)),Z2734,Z2734⟩,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84)⟩,⟨⟨(R u87 Z1176 87),(zp true [37,41,59] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u40 Z2057 40),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62),(zp true [37,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1411,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),Z1411,Z1411⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 11 1 (by decide))⟩,⟨⟨Z618,(zp true [26,31,62] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u87 Z1612 87),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 51 1 (by decide))⟩,⟨⟨Z990,(zp true [31,35,55] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1861,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z1861,Z1861⟩,⟨(R Z2809 u23 23),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(zp true [26,47] [16] 1 0 (by decide))⟩,⟨⟨(R u87 Z1193 87),(zp true [41,55,62] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.2.1.2.2,(zp true [47,55] [32] 0 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
