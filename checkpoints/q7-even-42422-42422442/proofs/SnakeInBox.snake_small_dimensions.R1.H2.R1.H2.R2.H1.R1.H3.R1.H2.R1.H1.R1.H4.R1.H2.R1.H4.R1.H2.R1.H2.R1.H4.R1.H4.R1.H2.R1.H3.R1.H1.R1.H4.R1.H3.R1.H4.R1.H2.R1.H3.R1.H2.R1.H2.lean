import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s25248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080976073842098252) (lf 57349) (lf 57349)) (node (lf 12685041829) (lf 1098994319904112696) (lf 12685041829) (lf 12685041829)) (lf 729173) (lf 17249050865)) (node (node (lf 2080497671) (lf 1135020364117164056) (lf 2080497671) (lf 2080497671)) (node (lf 16980123837) (lf 140751448145932) (lf 16980123837) (lf 16980123837)) (lf 1990851) (lf 3391803)) (node (node (lf 12953329823) (lf 927851485944463432) (lf 12953329823) (lf 12953329823)) (node (lf 13893181639) (lf 1098982773421408318) (lf 13893181639) (lf 13893181639)) (lf 13429734148749317144652) (lf 3244397)) (node (node (lf 1053936882281627786) (lf 1135012667535818816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062963875027697804) (lf 1153051259327840312) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16846332147) (lf 1135014319085289502))) (node (node (node (lf 2483134469) (lf 1135039060579942512) (lf 2483134469) (lf 2483134469)) (node (lf 34638441930803) (lf 1152999579059339272) (lf 34638441930803) (lf 34638441930803)) (lf 1007643) (lf 3482023)) (node (node (lf 149536802717704) (lf 7084369466302363254814) (lf 149536802717704) (lf 149536802717704)) (node (lf 12819292319) (lf 1044949472289554446) (lf 12819292319) (lf 12819292319)) (lf 16443613413) (lf 3408201)) (node (node (lf 1315106069256880132) (lf 138550008840276) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035271) (lf 1099008062188847212) (lf 128107132035271) (lf 128107132035271)) (lf 9298240007368016167084) (lf 3473785)) (node (node (lf 8707655931444491223180) (lf 8855365009061525962828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 1044949475510779966) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2023667) (lf 131954482970736))) (node (node (node (lf 1677795335) (lf 11543412760) (lf 1677795335) (lf 1677795335)) (node (lf 9076653868811560468630) (lf 936846588155150344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778319) (lf 3490073)) (node (node (lf 10330573028832560988168) (lf 8265042151815214858270) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197744825) (lf 792727003643379754) (lf 141300197744825) (lf 141300197744825)) (lf 1908841) (lf 3490127)) (node (node (lf 12282290311) (lf 9298059833138968330294) (lf 12282290311) (lf 12282290311)) (node (lf 5302231115) (lf 1153024870108856362) (lf 5302231115) (lf 5302231115)) (lf 16040943823) (lf 11543273496)) (node (node (lf 16040419495) (lf 140751649472524) (lf 16040419495) (lf 16040419495)) (node (lf 1080987069898653896) (lf 140753461969006) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1024123) (lf 900825489529700416))) (node (node (node (lf 10403045515) (lf 1008911876090232856) (lf 10403045515) (lf 10403045515)) (node (lf 4094058523) (lf 720654015100207116) (lf 4094058523) (lf 4094058523)) (lf 843877) (lf 3326247)) (node (node (lf 1548449) (lf 864791195556511798) (lf 1548449) (lf 1548449)) (node (lf 1630403) (lf 140749300826160) (lf 1630403) (lf 1630403)) (lf 7181262891) (lf 3408225)) (node (node (lf 12416491657) (lf 7600959383852160712768) (lf 12416491657) (lf 12416491657)) (node (lf 59928551661581) (lf 1044949474571255856) (lf 59928551661581) (lf 59928551661581)) (lf 132507192074449) (lf 94568940027934)) (node (node (lf 1450157) (lf 950357389318963242) (lf 1450157) (lf 1450157)) (lf 974871) (lf 141304224719085) (lf 918844288233209928)))) (node (node (node (node (lf 155655) (lf 1008919579315667022) (lf 155655) (lf 155655)) (node (lf 2007219) (lf 140750105600060) (lf 2007219) (lf 2007219)) (lf 6510288921) (lf 17248952513)) (node (node (lf 13892706443) (lf 1080987063388209176) (lf 13892706443) (lf 13892706443)) (node (lf 16980091053) (lf 828750301896310798) (lf 16980091053) (lf 16980091053)) (lf 7852597349) (lf 3375425)) (node (node (lf 123158188531870) (lf 1135017068803883080) (lf 123158188531870) (lf 123158188531870)) (node (lf 13893165191) (lf 1062957274937262148) (lf 13893165191) (lf 13893165191)) (lf 132507057873069) (lf 3285391)) (node (node (lf 95119232770189) (lf 7600977402648716738632) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556239) (lf 9002893916859104002108) (lf 61028197556239) (lf 61028197556239)) (lf 2007157) (lf 105564660326464))) (node (node (node (lf 2617319431) (lf 900806791724777496) (lf 2617319431) (lf 2617319431)) (node (lf 65424767508519) (lf 882793497022201864) (lf 65424767508519) (lf 65424767508519)) (lf 1728667) (lf 3244301)) (node (node (lf 3691192343) (lf 8264961087021922041886) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 140751448162318) (lf 1581121) (lf 1581121)) (lf 15369543845) (lf 3539273)) (node (node (lf 15369347237) (lf 7379562420672666271798) (lf 15369347237) (lf 15369347237)) (node (lf 128107668906181) (lf 1153018272636338212) (lf 128107668906181) (lf 128107668906181)) (lf 9298240007367613317292) (lf 3219847)) (node (node (lf 11879669927) (lf 1135019264605585484) (lf 11879669927) (lf 11879669927)) (node (lf 123709085573321) (lf 1153052359242137662) (lf 123709085573321) (lf 123709085573321)) (lf 16577781943) (lf 900827140072210486))) (node (node (node (lf 13490004103) (lf 864791188308672536) (lf 13490004103) (lf 13490004103)) (node (lf 3825655833) (lf 936853185225015304) (lf 3825655833) (lf 3825655833)) (lf 1585320401457348696) (lf 3440927)) (node (node (lf 2080595987) (lf 918821191039942686) (lf 2080595987) (lf 2080595987)) (node (lf 106115288670369) (lf 114360619106346) (lf 106115288670369) (lf 106115288670369)) (lf 13282160193960349040712) (lf 3424597)) (node (node (lf 12416508069) (lf 8855355989767643299894) (lf 12416508069) (lf 12416508069)) (node (lf 99740291179273090748661770) (lf 1153049059365027882) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1974385) (lf 105564055535640)) (node (node (lf 12819161231) (lf 116009483894820) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 1153055660595642472) (lf 1990867) (lf 1990867)) (lf 16980599027) (lf 927847087293972544))) (node (node (node (lf 7453250302387237781643) (lf 927851479636181016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228276267) (lf 114359947853836) (lf 4228276267) (lf 4228276267)) (lf 106994141370981130044981282) (lf 3309867)) (node (node (lf 10551960965571011592206) (lf 100067101540406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 42336097181701) (lf 846777895753318456) (lf 42336097181701) (lf 42336097181701)) (lf 15906726059) (lf 3514795)) (node (node (lf 15637881009) (lf 9298059838636526469184) (lf 15637881009) (lf 15637881009)) (node (lf 12249124504285601153036) (lf 1153049059767681072) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 132507057856721) (lf 864780749256523806)) (node (node (lf 1974449) (lf 950367284923760682) (lf 1974449) (lf 1974449)) (lf 2023641) (lf 1139548161054703804) (lf 1008916278633300040)))) (node (node (node (node (lf 1335431) (lf 1135020368882270286) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 17181573215) (lf 1515685) (lf 1515685)) (lf 15101272265) (lf 141303419248833)) (node (node (lf 927828394254614662) (lf 864785697058848798) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738356211743) (lf 936838891976294414) (lf 35738356211743) (lf 35738356211743)) (lf 7315693605) (lf 3506497)) (node (node (lf 417827) (lf 1080976072298594380) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 129756332032108) (lf 57729259986953) (lf 57729259986953)) (lf 132507057823917) (lf 3457393)) (node (node (lf 97318390243469) (lf 927851480038883400) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879339913230) (lf 140751448539196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7852564565) (lf 113262785298510))) (node (node (node (lf 10134560903) (lf 1008893184392282136) (lf 10134560903) (lf 10134560903)) (node (lf 93696104703966975552176150) (lf 140748226887688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 137453047988378) (lf 3457297)) (node (node (lf 84022336846697872777953286) (lf 7527136360068471586846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738222010417) (lf 1153055654555844622) (lf 35738222010417) (lf 35738222010417)) (lf 7449927719) (lf 3391821)) (node (node (lf 1324087979878400006) (lf 8265006136212335362102) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128107132035209) (lf 140751448342564) (lf 128107132035209) (lf 128107132035209)) (lf 1648379043718709326) (lf 3441021)) (node (node (lf 12819243175) (lf 1080987063388209236) (lf 12819243175) (lf 12819243175)) (node (lf 132505178579145) (lf 1153049061109858372) (lf 132505178579145) (lf 132505178579145)) (lf 7852597305) (lf 918841538581725238))) (node (node (node (lf 2885787659) (lf 100061195714584) (lf 2885787659) (lf 2885787659)) (node (lf 1515703) (lf 1044949471886901256) (lf 1515703) (lf 1515703)) (lf 141302345441489) (lf 3178789)) (node (node (lf 1269899) (lf 927828390294700062) (lf 1269899) (lf 1269899)) (node (lf 9445602264933595545776) (lf 828759099197292592) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15638241481) (lf 3424599)) (node (node (lf 11879637129) (lf 9298086854736732602422) (lf 11879637129) (lf 11879637129)) (node (lf 15772278987) (lf 936849889374437424) (lf 15772278987) (lf 15772278987)) (lf 62129722695729) (lf 112163272884248)) (node (node (lf 855780697633505422) (lf 116011631378500) (lf 855780697633505422) (lf 855780697633505422)) (lf 729159) (lf 2072701) (lf 1008911880586788928))) (node (node (node (lf 11610988683) (lf 1135017065582231576) (lf 11610988683) (lf 11610988683)) (node (lf 11585104751532353863706) (lf 6936768482219049484300) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1876163) (lf 3162419)) (node (node (lf 86441664369572064459407374) (lf 900825490133680192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 140749837697080) (lf 125907840344261) (lf 125907840344261)) (lf 16846250155) (lf 3228003)) (node (node (lf 1044936280432230564) (lf 8855355995265201438784) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 130305886871749) (lf 1153024870645727282) (lf 130305886871749) (lf 130305886871749)) (lf 141303419314385) (lf 918823944785068062)) (node (node (lf 132504104607917) (lf 1071972721200316458) (lf 132504104607917) (lf 132504104607917)) (lf 1728663) (lf 17249034431) (lf 1135017068199903304)))) (node (node (node (node (lf 106663500660870) (lf 1080987066810892384) (lf 106663500660870) (lf 106663500660870)) (node (lf 16443220133) (lf 936825697433911304) (lf 16443220133) (lf 16443220133)) (lf 680011) (lf 3227907)) (node (node (lf 3288440841) (lf 94568603877406) (lf 3288440841) (lf 3288440841)) (node (lf 12953575607) (lf 936849887092736014) (lf 12953575607) (lf 12953575607)) (lf 15906709733) (lf 3227973)) (node (node (lf 1466531) (lf 1080977171810222158) (lf 1466531) (lf 1466531)) (node (lf 12101532526851584983048) (lf 1062977066146562152) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 139104127590573) (lf 3375481)) (node (node (lf 130303739076749) (lf 1008916274136907848) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656582) (lf 9003074060844199149628) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2023543) (lf 123158389948512))) (node (node (node (lf 11208351879) (lf 105564659515416) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 936842190108573704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241820749) (lf 3375385)) (node (node (lf 100066162565254) (lf 8855301933377975222302) (lf 100066162565254) (lf 100066162565254)) (node (lf 1441187619047702576) (lf 140748495519780) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638257831) (lf 3359055)) (node (node (lf 10847144912192639614982) (lf 7600959378354602573878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262138234951729288) (lf 140751448358950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194319) (lf 138551552344099)) (node (node (lf 16040583345) (lf 950352988990685192) (lf 16040583345) (lf 16040583345)) (node (lf 1008921229322191048) (lf 1071984268622545000) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 13872483031964266987576) (lf 1080963977066709046))) (node (node (node (lf 9597722763) (lf 900825483422728216) (lf 9597722763) (lf 9597722763)) (node (lf 4228358187) (lf 140751448113160) (lf 4228358187) (lf 4228358187)) (lf 140752589619408) (lf 3326245)) (node (node (lf 12684894363) (lf 1134993975838146590) (lf 12684894363) (lf 12684894363)) (node (lf 1597507) (lf 114361021759536) (lf 1597507) (lf 1597507)) (lf 8255283307) (lf 3440987)) (node (node (lf 15637733513) (lf 8855446061760190873654) (lf 15637733513) (lf 15637733513)) (node (lf 59928551710789) (lf 1153024870511509552) (lf 59928551710789) (lf 59928551710789)) (lf 1657386792527921200) (lf 123158389325848)) (node (node (lf 1071961176731336846) (lf 17181179999) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 974931) (lf 14020088513050138345532) (lf 1135012667535654947))) (node (node (node (lf 112161729912970) (lf 1080976068271767576) (lf 112161729912970) (lf 112161729912970)) (node (lf 12953559213) (lf 936852085981806604) (lf 12953559213) (lf 12953559213)) (lf 1892547) (lf 3424567)) (node (node (lf 855771900802187414) (lf 1008911881190768704) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125358017388738) (lf 114361961283646) (lf 125358017388738) (lf 125358017388738)) (lf 68727060930667) (lf 3228009)) (node (node (lf 1400875) (lf 8855365002464456196160) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1153024871048380472) (lf 130306155323533) (lf 130306155323533)) (lf 8892402629997261095088) (lf 1008913529518686238)) (node (node (lf 16308953267) (lf 116012436815920) (lf 16308953267) (lf 16308953267)) (lf 1108004269683425430) (lf 140754267586750) (lf 112161125466188))))) (node (node (node (node (node (lf 90117) (lf 1135019269370642508) (lf 90117) (lf 90117)) (node (lf 1548467) (lf 116012436914236) (lf 1548467) (lf 1548467)) (lf 5973385241) (lf 17249050849)) (node (node (lf 5301723143) (lf 123151745450008) (lf 5301723143) (lf 5301723143)) (node (lf 1548461) (lf 1153049057351761932) (lf 1548461) (lf 1548461)) (lf 1597603) (lf 3244349)) (node (node (lf 15100813471) (lf 109962706190408) (lf 15100813471) (lf 15100813471)) (node (lf 15503794375) (lf 140750240350270) (lf 15503794375) (lf 15503794375)) (lf 13429788191944845590604) (lf 3309933)) (node (node (lf 97318390292645) (lf 8855446067257749012544) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 9003083065844430651448) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662515) (lf 100067102187574))) (node (node (node (lf 4630618117) (lf 94568603435032) (lf 4630618117) (lf 4630618117)) (node (lf 31339772796967) (lf 792721504474628104) (lf 31339772796967) (lf 31339772796967)) (lf 104576584825608356753915930) (lf 3514795)) (node (node (lf 3422740499) (lf 7379517371482252951582) (lf 3422740499) (lf 3422740499)) (node (lf 1564855) (lf 1062963870799069198) (lf 1564855) (lf 1564855)) (lf 15906676933) (lf 3424585)) (node (node (lf 1315106069256880132) (lf 1080987067414872160) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455614601) (lf 140753327358060) (lf 114912455614601) (lf 114912455614601)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 8707709976289488486540) (lf 9298086866831360507980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 1071971073275052094) (lf 114912858317001) (lf 114912858317001)) (lf 16577880247) (lf 864791194952532022))) (node (node (node (lf 1677795333) (lf 123156845821976) (lf 1677795333) (lf 1677795333)) (node (lf 1515577) (lf 936849886690082824) (lf 1515577) (lf 1515577)) (lf 778271) (lf 3522841)) (node (node (lf 10330573028832560988168) (lf 8855337962174994251806) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197744817) (lf 801734202898137130) (lf 141300197744817) (lf 141300197744817)) (lf 7584161895) (lf 3539279)) (node (node (lf 15503646887) (lf 7600977392753112088630) (lf 15503646887) (lf 15503646887)) (node (lf 7181279307) (lf 1153025969620500522) (lf 7181279307) (lf 7181279307)) (lf 16040911055) (lf 13087637528)) (node (node (lf 12819193999) (lf 950352989393338382) (lf 12819193999) (lf 12819193999)) (node (lf 1728595) (lf 140753864622196) (lf 1728595) (lf 1728595)) (lf 1007731) (lf 900827140743299136))) (node (node (node (lf 11476787339) (lf 1080969471201902616) (lf 11476787339) (lf 11476787339)) (node (lf 8254890035) (lf 936826797213990924) (lf 8254890035) (lf 8254890035)) (lf 876645) (lf 3162411)) (node (node (lf 12684894349) (lf 900819992575541302) (lf 12684894349) (lf 12684894349)) (node (lf 1663171) (lf 846774597218435122) (lf 1663171) (lf 1663171)) (lf 16040960235) (lf 3440993)) (node (node (lf 15637880997) (lf 900825484228100160) (lf 15637880997) (lf 15637880997)) (node (lf 12249124504285601153092) (lf 1062963873080770608) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 141303419363537) (lf 107213927727134)) (node (node (lf 12953460909) (lf 950360687853895722) (lf 12953460909) (lf 12953460909)) (lf 103367511432038938879508502) (lf 141304224653501) (lf 927851485340483656)))) (node (node (node (node (lf 548875) (lf 1080977171206242382) (lf 548875) (lf 548875)) (node (lf 12685090981) (lf 116012436930622) (lf 12685090981) (lf 12685090981)) (lf 729161) (lf 17248821441)) (node (node (lf 10671480967) (lf 1135030259721961496) (lf 10671480967) (lf 10671480967)) (node (lf 1564735) (lf 114359947870222) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 3408193)) (node (node (lf 303139) (lf 927853684967718988) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 1071964474192019524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127639725) (lf 3342703)) (node (node (lf 130303739125925) (lf 918844280784126024) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339946054) (lf 1153029269363392572) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8389566579) (lf 105564659540032))) (node (node (node (lf 2617368583) (lf 918821190502694936) (lf 2617368583) (lf 2617368583)) (node (lf 34638307680295) (lf 114359947821064) (lf 34638307680295) (lf 34638307680295)) (lf 2056395) (lf 3293453)) (node (node (lf 2080563219) (lf 8855256897381701435422) (lf 2080563219) (lf 2080563219)) (node (lf 35738356260921) (lf 9003056021156922195982) (lf 35738356260921) (lf 35738356260921)) (lf 9003074085041038983332) (lf 3244363)) (node (node (lf 1876133) (lf 7527136373262611120182) (lf 1876133) (lf 1876133)) (node (lf 119310502109321) (lf 936849888569131044) (lf 119310502109321) (lf 119310502109321)) (lf 1957999) (lf 3375485)) (node (node (lf 12819243179) (lf 8855446073854818779212) (lf 12819243179) (lf 12819243179)) (node (lf 132505178595529) (lf 1044949475913433156) (lf 132505178595529) (lf 132505178595529)) (lf 7986913385) (lf 918834384642424867))) (node (node (node (lf 13422895238) (lf 900819985864507416) (lf 13422895238) (lf 13422895238)) (node (lf 4362543129) (lf 936856483759947784) (lf 4362543129) (lf 4362543129)) (lf 1585320401457348696) (lf 3473695)) (node (node (lf 2080595979) (lf 8265060166213724373022) (lf 2080595979) (lf 2080595979)) (node (lf 141300197695649) (lf 1098971778305130538) (lf 141300197695649) (lf 141300197695649)) (lf 16175145191) (lf 3473749)) (node (node (lf 11208532105) (lf 9298077847537477845046) (lf 11208532105) (lf 11208532105)) (node (lf 13893214411) (lf 1153055656434892842) (lf 13893214411) (lf 13893214411)) (lf 62129856946281) (lf 107215269134360)) (node (node (lf 16040583335) (lf 116009618112550) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632900) (lf 1153052362329145452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980599019) (lf 927848738507571264))) (node (node (node (lf 1155085) (lf 109956800512024) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025017882) (lf 140748226920460) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 1892581) (lf 3326251)) (node (node (lf 10551960982613777399830) (lf 1008906383632629814) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 855785095008075832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846282987) (lf 3539297)) (node (node (lf 15637815433) (lf 7600977398250670227520) (lf 15637815433) (lf 15637815433)) (node (lf 12249124504285601103884) (lf 1153051258790969392) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 132507057856689) (lf 878307491057238046)) (node (node (lf 16174817457) (lf 116012436766762) (lf 16174817457) (lf 16174817457)) (lf 1777815) (lf 1153060609204256956) (lf 1008916280780783688)))) (node (node (node (node (lf 1597575) (lf 123158389325908) (lf 1597575) (lf 1597575)) (node (lf 16443187365) (lf 140753326932051) (lf 16443187365) (lf 16443187365)) (lf 15034163400) (lf 1157563658807279808)) (node (node (lf 1006739465) (lf 900814494077878302) (lf 1006739465) (lf 1006739465)) (node (lf 4228309023) (lf 1153011674090078222) (lf 4228309023) (lf 4228309023)) (lf 7852564549) (lf 3522881)) (node (node (lf 1351843) (lf 1135019267827138636) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 130855843659886) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091597) (lf 3482023)) (node (node (lf 130304007577765) (lf 8265069196502723313736) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 8707908141265799938108) (lf 131405666967695) (lf 131405666967695)) (lf 16980549875) (lf 11544059988))) (node (node (node (lf 11208302727) (lf 1080950779503951896) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407757334) (lf 936838891573641224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510321749) (lf 3490065)) (node (node (lf 10671546503) (lf 7600923336363444011038) (lf 10671546503) (lf 10671546503)) (node (lf 11806208975238779568176) (lf 846766900637040676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986798631) (lf 3440973)) (node (node (lf 1324114369164140578) (lf 8855301946572114755638) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8560262142083443769540) (lf 1153055656032239652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1648379043718676558) (lf 3506557)) (node (node (lf 11879637135) (lf 1135030259721961556) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353741) (lf 1153051260133146692) (lf 132506252353741) (lf 132506252353741)) (lf 1693418338862825560) (lf 927848737836482614))) (node (node (node (lf 2885804043) (lf 1008906378532012056) (lf 2885804043) (lf 2885804043)) (node (lf 12953526455) (lf 1062963870396416008) (lf 12953526455) (lf 12953526455)) (lf 123709622460577) (lf 3195173)) (node (node (lf 10671579275) (lf 9298086841542593069086) (lf 10671579275) (lf 10671579275)) (node (lf 9445602264933595545760) (lf 846773497706807344) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16175145161) (lf 3539287)) (node (node (lf 15637815463) (lf 1008906378532257846) (lf 15637815463) (lf 15637815463)) (node (lf 13893197963) (lf 9002839867066505691184) (lf 13893197963) (lf 13893197963)) (lf 1657386792662171752) (lf 113260637044760)) (node (node (lf 1071961176731369638) (lf 14161674400) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 974937) (lf 68727329366077) (lf 1008913531800387648))) (node (node (node (lf 13758472331) (lf 927853678659469336) (lf 13758472331) (lf 13758472331)) (node (lf 1548349) (lf 936845488911941644) (lf 1548349) (lf 1548349)) (lf 1876131) (lf 3195187)) (node (node (lf 88521357582479) (lf 918839888643194944) (lf 88521357582479) (lf 88521357582479)) (node (lf 112163609419970) (lf 855787294031331388) (lf 112163609419970) (lf 112163609419970)) (lf 15772246187) (lf 3342691)) (node (node (lf 1044931881714614408) (lf 9298077853035035983936) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130305886871693) (lf 1153025970157371442) (lf 130305886871693) (lf 130305886871693)) (lf 132506789224625) (lf 918841536971112478)) (node (node (lf 16174817457) (lf 1098994318964588586) (lf 16174817457) (lf 16174817457)) (lf 2023623) (lf 17249001711) (lf 1135017070347386952)))) (node (node (node (node (lf 872488965) (lf 1080987068958376032) (lf 872488965) (lf 872488965)) (node (lf 2007205) (lf 1152998479547695112) (lf 2007205) (lf 2007205)) (lf 679963) (lf 3252619)) (node (node (lf 149534520999944) (lf 1008900885134966814) (lf 149534520999944) (lf 149534520999944)) (node (lf 12953575583) (lf 936852086116024334) (lf 12953575583) (lf 12953575583)) (lf 16443580645) (lf 3293509)) (node (node (lf 1351717) (lf 1135020367338766414) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534344) (lf 1071984265401319528) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 130307497500845) (lf 3408249)) (node (node (lf 130304812884109) (lf 1080973869248577608) (lf 130304812884109) (lf 130304812884109)) (node (lf 936862535504150670) (lf 1153051259596275772) (lf 936862535504150670) (lf 936862535504150670)) (lf 974963) (lf 131952938975267))) (node (node (node (lf 13355835527) (lf 109962706092056) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 1153014972222357512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369941) (lf 3408153)) (node (node (lf 1261038683667218440) (lf 9298023791147809767454) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1441187619047669808) (lf 114360350670886) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16577847527) (lf 3408207)) (node (node (lf 1499303) (lf 900819986669961270) (lf 1499303) (lf 1499303)) (node (lf 8560262142083443769480) (lf 936845490925207594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1974511) (lf 89620801110040)) (node (node (lf 16040468623) (lf 116012436488200) (lf 16040468623) (lf 16040468623)) (node (lf 1080978823360118984) (lf 140753059315816) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1693418338057388088) (lf 1080971125167358006))) (node (node (node (lf 10403029131) (lf 918839882200645656) (lf 10403029131) (lf 10403029131)) (node (lf 4228358171) (lf 9003056017858387312648) (lf 4228358171) (lf 4228358171)) (lf 123709555343520) (lf 3162407)) (node (node (lf 1269901) (lf 8855446048566051340318) (lf 1269901) (lf 1269901)) (node (lf 565315) (lf 1044931881311469616) (lf 565315) (lf 565315)) (lf 7315742795) (lf 3490139)) (node (node (lf 12416589989) (lf 9298167919530025418806) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 936853187909369904) (lf 42336231399437) (lf 42336231399437)) (lf 141303419363565) (lf 131952334995480)) (node (node (lf 1450033) (lf 950352990869733412) (lf 1450033) (lf 1450033)) (lf 679959) (lf 14020088509751603462204) (lf 1135012670153392192))) (node (node (node (lf 1171471) (lf 1135019264605519896) (lf 1171471) (lf 1171471)) (node (lf 1581245) (lf 1153024868095590412) (lf 1581245) (lf 1581245)) (lf 1990891) (lf 3211577)) (node (node (lf 855771900802187406) (lf 1080969475228827712) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1630279) (lf 1044939577892864062) (lf 1630279) (lf 1630279)) (lf 68727060930661) (lf 3309929)) (node (node (lf 1342130965958639626) (lf 9298086860234290741312) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886822541) (lf 936856486981173304) (lf 130305886822541) (lf 130305886822541)) (lf 9445818464106941382832) (lf 1080953531370700830)) (node (node (lf 133053122240674) (lf 1071953475720077360) (lf 133053122240674) (lf 133053122240674)) (lf 1777753) (lf 140754267521214) (lf 112163272949836))))) (node (node (node (node (node (lf 155653) (lf 113260637093966) (lf 155653) (lf 155653)) (node (lf 1466533) (lf 140750105501756) (lf 1466533) (lf 1466533)) (lf 6510288969) (lf 17249050817)) (node (node (lf 5301854223) (lf 131948912214040) (lf 5301854223) (lf 5301854223)) (node (lf 16980091053) (lf 1153055654421626892) (lf 16980091053) (lf 16980091053)) (lf 8929278100447367282850) (lf 3326269)) (node (node (lf 123708011454623) (lf 1008916279237279816) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 114362363936836) (lf 13490512007) (lf 13490512007)) (lf 13429788193594314358860) (lf 3342701)) (node (node (lf 97318390292621) (lf 9298167925027583557696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 1153055657374416952) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16846315699) (lf 107214598930486))) (node (node (node (lf 4630814725) (lf 819741997224149016) (lf 4630814725) (lf 4630814725)) (node (lf 34638441930791) (lf 828750301493657608) (lf 34638441930791) (lf 34638441930791)) (lf 1728715) (lf 3547567)) (node (node (lf 1237015) (lf 7527091324072197799966) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1071971070053826574) (lf 12819292319) (lf 12819292319)) (lf 15906676901) (lf 3457353)) (node (node (lf 1315106069256880132) (lf 1135030262943416416) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035269) (lf 140753864228980) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007368015970476) (lf 3539321)) (node (node (lf 8707709974640019669132) (lf 1008918473160163404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 140751448555582) (lf 123709085573325) (lf 123709085573325)) (lf 2023655) (lf 878307492667850806))) (node (node (node (lf 4899020805) (lf 131952938975256) (lf 4899020805) (lf 4899020805)) (node (lf 35737953558553) (lf 936852085713371144) (lf 35737953558553) (lf 35737953558553)) (lf 1843297) (lf 3359007)) (node (node (lf 1261056277933662216) (lf 9298059819944828796958) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 141300197744801) (lf 846770199171924010) (lf 141300197744801) (lf 141300197744801)) (lf 62129454227529) (lf 3375445)) (node (node (lf 12282290311) (lf 918834385179476022) (lf 12282290311) (lf 12282290311)) (node (lf 5167996939) (lf 1153029268155433002) (lf 5167996939) (lf 5167996939)) (lf 1958119) (lf 100066497314840)) (node (node (lf 16040583339) (lf 116012436537358) (lf 16040583339) (lf 16040583339)) (node (lf 696403) (lf 1153051262549065832) (lf 696403) (lf 696403)) (lf 1007723) (lf 918839888039215168))) (node (node (node (lf 13624270987) (lf 1135012667535654936) (lf 13624270987) (lf 13624270987)) (node (lf 4093992987) (lf 1152999579327774732) (lf 4093992987) (lf 4093992987)) (lf 876647) (lf 3195179)) (node (node (lf 103364831690892) (lf 918834391085056054) (lf 103364831690892) (lf 103364831690892)) (node (lf 1613893) (lf 855781796473192498) (lf 1613893) (lf 1613893)) (lf 16846266603) (lf 3473761)) (node (node (lf 15637717129) (lf 8265042170506912530496) (lf 15637717129) (lf 15637717129)) (node (lf 12249052438445024641036) (lf 1071971072335527984) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 132507191877809) (lf 819744752982736926)) (node (node (lf 16174686381) (lf 950362886877184042) (lf 16174686381) (lf 16174686381)) (lf 1777875) (lf 1153060609606975676) (lf 109962102210632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080977173353726030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1548473) (lf 17181573203) (lf 1548473) (lf 1548473)) (lf 5973286937) (lf 141304224686305)) (node (node (lf 13892706439) (lf 1135039055815114776) (lf 13892706439) (lf 13892706439)) (node (lf 4362592311) (lf 1062937482520002574) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3440961)) (node (node (lf 319523) (lf 112161729445964) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 140750643003460) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 3375473)) (node (node (lf 103915460059277) (lf 8855355999663247949896) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322848423038629232654) (lf 1044949475376562236) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 7852679253) (lf 107215270019136))) (node (node (node (lf 4765048839) (lf 927828389891653656) (lf 4765048839) (lf 4765048839)) (node (lf 34638307581975) (lf 1044923083607834632) (lf 34638307581975) (lf 34638307581975)) (lf 1663131) (lf 3326221)) (node (node (lf 2080563207) (lf 9297978755151535980574) (lf 2080563207) (lf 2080563207)) (node (lf 35738356260913) (lf 1153049057485979662) (lf 35738356260913) (lf 35738356260913)) (lf 7449944167) (lf 3293515)) (node (node (lf 15369347237) (lf 7600923349557583544374) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 936852087592419364) (lf 128106595131529) (lf 128106595131529)) (lf 1648379043718709350) (lf 3391869)) (node (node (lf 11879669903) (lf 9298167931624653324364) (lf 11879669903) (lf 11879669903)) (node (lf 132506252353743) (lf 1062963874422947908) (lf 132506252353743) (lf 132506252353743)) (lf 7986913337) (lf 918834390481076278))) (node (node (node (lf 1138699) (lf 918834384642424856) (lf 1138699) (lf 1138699)) (node (lf 1405158271937331224) (lf 9002893888271801679880) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 193520556818524) (lf 3490079)) (node (node (lf 253979) (lf 8855355976573503766558) (lf 253979) (lf 253979)) (node (lf 141300197630113) (lf 140748898172970) (lf 141300197630113) (lf 141300197630113)) (lf 15638257865) (lf 3490133)) (node (node (lf 15637733541) (lf 927841584434233398) (lf 15637733541) (lf 15637733541)) (node (lf 15772262603) (lf 936846590839504944) (lf 15772262603) (lf 15772262603)) (lf 62129856946225) (lf 109962102112280)) (node (node (lf 16040386703) (lf 116009886548010) (lf 16040386703) (lf 16040386703)) (node (lf 12544200349672429731908) (lf 1153055660864077932) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2056435) (lf 105564055699520))) (node (node (node (lf 5167489035) (lf 1008916274136809496) (lf 5167489035) (lf 5167489035)) (node (lf 11585104751533024952346) (lf 1153011673955860492) (lf 11585104751533024952346) (lf 11585104751533024952346)) (lf 1925349) (lf 3178801)) (node (node (lf 10551960982613777399822) (lf 1080963977670688822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 114361558630456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943819) (lf 3162467)) (node (node (lf 15637880969) (lf 918839882737614912) (lf 15637880969) (lf 15637880969)) (node (lf 130306155323595) (lf 1153052358302613552) (lf 130306155323595) (lf 130306155323595)) (lf 141303419347153) (lf 900809546275553310)) (node (node (lf 12953460909) (lf 1044951123436044330) (lf 12953460909) (lf 12953460909)) (lf 1728711) (lf 17249034487) (lf 1080973872671359048)))) (node (node (node (node (lf 1335435) (lf 131954482479188) (lf 1335435) (lf 1335435)) (node (lf 2007225) (lf 140753327775852) (lf 2007225) (lf 2007225)) (lf 761931) (lf 3162371)) (node (node (lf 3288457229) (lf 918828892587393054) (lf 3288457229) (lf 3288457229)) (node (lf 12953575607) (lf 936845489046159374) (lf 12953575607) (lf 12953575607)) (lf 7852564517) (lf 3547567)) (node (node (lf 1368227) (lf 113261241073742) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534404) (lf 134154378543220) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 139104396091565) (lf 3506545)) (node (node (lf 130304812916909) (lf 8855365006862502707272) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532717199) (lf 9003056046445689634876) (lf 131405532717199) (lf 131405532717199)) (lf 16980549861) (lf 13087637588))) (node (node (node (lf 13355786375) (lf 1134993975837704216) (lf 13355786375) (lf 13355786375)) (node (lf 101717107957911) (lf 1153011673687425032) (lf 101717107957911) (lf 101717107957911)) (lf 6510321741) (lf 3522833)) (node (node (lf 12282224791) (lf 864777995511398430) (lf 12282224791) (lf 12282224791)) (node (lf 11806208975238779568176) (lf 114360216453156) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6912794663) (lf 3457357)) (node (node (lf 1324114368157466630) (lf 9298023804341949300790) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7969930299079227113608) (lf 1153018272770555942) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175194347) (lf 3539325)) (node (node (lf 16040468647) (lf 9298240000213807661152) (lf 16040468647) (lf 16040468647)) (node (lf 132506252353737) (lf 1153055658179723332) (lf 132506252353737) (lf 132506252353737)) (lf 1693418338862825528) (lf 107214598209590))) (node (node (node (lf 2885902347) (lf 1080963973643681816) (lf 2885902347) (lf 2885902347)) (node (lf 1581241) (lf 1071971069651173384) (lf 1581241) (lf 1581241)) (lf 141302345441441) (lf 3227941)) (node (node (lf 1319067) (lf 1008893184392724510) (lf 1319067) (lf 1319067)) (node (lf 9445602264933595480224) (lf 855780696961564720) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1080992019110461640) (lf 3359067)) (node (node (lf 12416508041) (lf 1080963973643927606) (lf 12416508041) (lf 12416508041)) (node (lf 8634004080183119200394) (lf 1153022671488221232) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1657386792662171696) (lf 113262784528408)) (node (node (lf 1071953479747289230) (lf 130856044986478) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 729111) (lf 14020088513050675347548) (lf 1080969474624847936))) (node (node (node (lf 112711552835723) (lf 112155823800344) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389140541) (lf 9002803818478277361676) (lf 8389140541) (lf 8389140541)) (lf 1925351) (lf 3227955)) (node (node (lf 105014166282383) (lf 927847087897952320) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026932878649893058) (lf 114361827065916) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9224444023324234301610) (lf 3178857)) (node (node (lf 1044936280432230536) (lf 927847081992372288) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 130306155323589) (lf 140751448457266) (lf 130306155323589) (lf 130306155323589)) (lf 141303419117745) (lf 927848736225869854)) (node (node (lf 1466419) (lf 140751649718314) (lf 1466419) (lf 1466419)) (lf 1630359) (lf 17248936127) (lf 927853684363739212)))) (node (node (node (node (lf 2483101701) (lf 1135030262339436640) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675520901284) (lf 720654014831771656) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1007691) (lf 3260675)) (node (node (lf 1225005487863463944) (lf 1080958479173025822) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1581247) (lf 1153024868229808142) (lf 1581247) (lf 1581247)) (lf 15638241477) (lf 3342661)) (node (node (lf 160531180961796) (lf 123156845822036) (lf 160531180961796) (lf 160531180961796)) (node (lf 12101532535098123517960) (lf 140753058922600) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 139104127393965) (lf 3424633)) (node (node (lf 6936768500368374268044) (lf 9298167929425630068808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 1153052359107919932) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 974951) (lf 131952939393136))) (node (node (node (lf 7305658333200028598407) (lf 112161729380376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 936845488643506184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369933) (lf 3424537)) (node (node (lf 1261056275853262856) (lf 7600959365160463040542) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1441187618913452080) (lf 1062940782262845478) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16040911047) (lf 3440975)) (node (node (lf 1368199) (lf 8265042165009354391606) (lf 1368199) (lf 1368199)) (node (lf 8560262142083443753096) (lf 1153018273038991402) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175194319) (lf 107212987154456)) (node (node (lf 12819194023) (lf 950352989259120652) (lf 12819194023) (lf 12819194023)) (node (lf 1080987069898670284) (lf 1071986467645800556) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1693417238545760312) (lf 1135007172595253302))) (node (node (node (lf 11476770955) (lf 927847081589604376) (lf 11476770955) (lf 11476770955)) (node (lf 8254906429) (lf 1153049057083326472) (lf 8254906429) (lf 8254906429)) (lf 140752589619360) (lf 3211559)) (node (node (lf 12684845197) (lf 9298167906335885885470) (lf 12684845197) (lf 12684845197)) (node (lf 614467) (lf 1062946279820984368) (lf 614467) (lf 614467)) (lf 7315742763) (lf 3318163)) (node (node (lf 11879620745) (lf 9298239977124063477814) (lf 11879620745) (lf 11879620745)) (node (lf 59929625468997) (lf 936856486444302384) (lf 59929625468997) (lf 59929625468997)) (lf 132507192107217) (lf 131954482479128)) (node (node (lf 7583834161) (lf 950352991003951142) (lf 7583834161) (lf 7583834161)) (lf 974919) (lf 141304224768237) (lf 1135012667535679552))) (node (node (node (lf 2080497675) (lf 113255335444504) (lf 2080497675) (lf 2080497675)) (node (lf 16980123837) (lf 936853185493450764) (lf 16980123837) (lf 16980123837)) (lf 1925315) (lf 3326265)) (node (node (lf 855771900802154638) (lf 1135012670757371968) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5302198343) (lf 1062953976402378814) (lf 5302198343) (lf 5302198343)) (lf 68727060930637) (lf 3342697)) (node (node (lf 11611234443) (lf 1008911876090396736) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697860) (lf 1062963873617641528) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9445818463007429755056) (lf 1080971123556745246)) (node (node (lf 12416606373) (lf 140751649767472) (lf 12416606373) (lf 12416606373)) (lf 6510288981) (lf 140753999085758) (lf 1008918479804039244))))) (node (node (node (node (node (lf 90119) (lf 113262784577614) (lf 90119) (lf 90119)) (node (lf 16443138213) (lf 140751649865788) (lf 16443138213) (lf 16443138213)) (lf 794713) (lf 17248952545)) (node (node (lf 10671480971) (lf 138546787287064) (lf 10671480971) (lf 10671480971)) (node (lf 2072765) (lf 792721504877281294) (lf 2072765) (lf 2072765)) (lf 7315726437) (lf 3350935)) (node (node (lf 15101075617) (lf 1080973873275338824) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 1044942876427747396) (lf 15503843527) (lf 15503843527)) (lf 139104396091627) (lf 3162479)) (node (node (lf 130304007577771) (lf 9298239982621621616704) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1153025970828460092) (lf 1695823) (lf 1695823)) (lf 9224480056519836713138) (lf 105564659515427))) (node (node (node (lf 1105927) (lf 864777994168942616) (lf 1105927) (lf 1105927)) (node (lf 31339772698647) (lf 855771899257929736) (lf 31339772698647) (lf 31339772698647)) (lf 2056403) (lf 3178765)) (node (node (lf 2080579607) (lf 819741999237611550) (lf 2080579607) (lf 2080579607)) (node (lf 1564831) (lf 1098992667818098702) (lf 1564831) (lf 1564831)) (lf 16443547845) (lf 3490121)) (node (node (lf 1417381) (lf 1135039059036438640) (lf 1417381) (lf 1417381)) (node (lf 114912455598217) (lf 936845490522554404) (lf 114912455598217) (lf 114912455598217)) (lf 9298226494919463764140) (lf 3187075)) (node (node (lf 8707709976289488437388) (lf 1080976068271833164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595533) (lf 1153049060707205182) (lf 132505178595533) (lf 132505178595533)) (lf 2023607) (lf 900819991971561526))) (node (node (node (lf 4899151881) (lf 138550008840216) (lf 4899151881) (lf 4899151881)) (node (lf 4362543159) (lf 1153024867827154952) (lf 4362543159) (lf 4362543159)) (lf 1585320401457348696) (lf 3408159)) (node (node (lf 1269787) (lf 7600977379558972555294) (lf 1269787) (lf 1269787)) (node (lf 141300197728417) (lf 855777398426681386) (lf 141300197728417) (lf 141300197728417)) (lf 7584161865) (lf 3391829)) (node (node (lf 11879637157) (lf 8265060179407863906358) (lf 11879637157) (lf 11879637157)) (node (lf 7181295691) (lf 140751448391722) (lf 7181295691) (lf 7181295691)) (lf 1958095) (lf 107214597963800)) (node (node (lf 16040419471) (lf 140751649488910) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 1153052362060709992) (lf 1728707) (lf 1728707)) (lf 2072827) (lf 918841539252813888))) (node (node (node (lf 13624500363) (lf 918844280247222296) (lf 13624500363) (lf 13624500363)) (node (lf 8254890027) (lf 792721504743063564) (lf 8254890027) (lf 8254890027)) (lf 942183) (lf 3244331)) (node (node (lf 1302559) (lf 927841590339813430) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 140749435043890) (lf 46734412161093) (lf 46734412161093)) (lf 15906726091) (lf 3490145)) (node (node (lf 12416589961) (lf 8855337980866691924032) (lf 12416589961) (lf 12416589961)) (node (lf 12249124496039062568972) (lf 140751448440880) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 141303419347177) (lf 878301993499017246)) (node (node (lf 1581233) (lf 950363986388828202) (lf 1581233) (lf 1581233)) (lf 1777863) (lf 1153060609606910140) (lf 109964249694280)))) (node (node (node (node (lf 1138823) (lf 1135020366734786638) (lf 1138823) (lf 1138823)) (node (lf 16443220153) (lf 17181597904) (lf 16443220153) (lf 16443220153)) (lf 729113) (lf 141304224555201)) (node (node (lf 13892837519) (lf 819749700785061918) (lf 13892837519) (lf 13892837519)) (node (lf 4362592287) (lf 140748226936846) (lf 4362592287) (lf 4362592287)) (lf 7315693637) (lf 3473729)) (node (node (lf 352291) (lf 1008918478260535372) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 127557308776552) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091621) (lf 3441009)) (node (node (lf 130303739125901) (lf 9298077857433082495048) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 1071971073140834364) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389566549) (lf 109964250415176))) (node (node (node (lf 9597689991) (lf 86867055984664) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123407855638) (lf 1062937482117349384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056347) (lf 3375377)) (node (node (lf 3691241495) (lf 7379562407478526738462) (lf 3691241495) (lf 3691241495)) (node (lf 35738356228145) (lf 1153051256509267982) (lf 35738356228145) (lf 35738356228145)) (lf 7047274535) (lf 3342667)) (node (node (lf 1368103) (lf 864791189650931766) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 1153024869706203172) (lf 128107668971721) (lf 128107668971721)) (lf 13503521126143666995278) (lf 3416479)) (node (node (lf 16040468651) (lf 9298239990318203011150) (lf 16040468651) (lf 16040468651)) (node (lf 123709085556937) (lf 140751448604740) (lf 123709085556937) (lf 123709085556937)) (lf 7986815033) (lf 918834384642531382))) (node (node (node (lf 1006739467) (lf 927841584031383576) (lf 1006739467) (lf 1006739467)) (node (lf 12953526455) (lf 1153029265873731592) (lf 12953526455) (lf 12953526455)) (lf 193520556818520) (lf 3522847)) (node (node (lf 1302683) (lf 9298077834343338311710) (lf 1302683) (lf 1302683)) (node (lf 7121298999747529801888) (lf 801737501433020464) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16175145189) (lf 3359063)) (node (node (lf 12416589991) (lf 8855364996966898057270) (lf 12416589991) (lf 12416589991)) (node (lf 13758980235) (lf 1153019372953288752) (lf 13758980235) (lf 13758980235)) (lf 62129856913457) (lf 109964249595928)) (node (node (lf 16040583311) (lf 116010289201200) (lf 16040583311) (lf 16040583311)) (lf 12544308438262711230546) (lf 2056427) (lf 107215269298240))) (node (node (node (lf 1207006482449645572) (lf 1080973869248479256) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11585104750432842235930) (lf 6567833600744187363340) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 1990885) (lf 3211569)) (node (node (lf 10551960982613777367054) (lf 1135007173199233078) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115943859833552900) (lf 1062950677867495480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943787) (lf 3195235)) (node (node (lf 828759099600830600) (lf 8265060184905422045248) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082829) (lf 1153055656837546032) (lf 114912724082829) (lf 114912724082829)) (lf 132507057660081) (lf 900827138461597726)) (node (node (lf 16174686381) (lf 1062965521945559082) (lf 16174686381) (lf 16174686381)) (lf 2023635) (lf 17249034479) (lf 1080973874818842696)))) (node (node (node (node (lf 1597579) (lf 138551552344148) (lf 1597579) (lf 1597579)) (node (lf 1548453) (lf 720652915320127496) (lf 1548453) (lf 1548453)) (lf 761883) (lf 3187075)) (node (node (lf 3288457225) (lf 927836091842150430) (lf 3288457225) (lf 3288457225)) (node (lf 106115691372703) (lf 1153018271159943182) (lf 106115691372703) (lf 106115691372703)) (lf 6778560549) (lf 3195205)) (node (node (lf 1400995) (lf 1008919577772163150) (lf 1400995) (lf 1400995)) (node (lf 12101460469257547055112) (lf 17181573280) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 132507057627309) (lf 3252619)) (node (node (lf 130304007577741) (lf 9298086864632337252424) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 1153049060572987452) (lf 131405532684431) (lf 131405532684431)) (lf 138554908754148) (lf 123156846370912))) (node (node (node (lf 10134610055) (lf 100067101294616) (lf 10134610055) (lf 10134610055)) (node (lf 105015642841255) (lf 936839991085285384) (lf 105015642841255) (lf 105015642841255)) (lf 8389402717) (lf 3277079)) (node (node (lf 12282159239) (lf 8265006123018195828766) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047702584) (lf 1062939682751217700) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040927463) (lf 3490125)) (node (node (lf 10847144912192639614982) (lf 7527172402059630149686) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560226109437932765320) (lf 1153024869840420902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194343) (lf 3383707)) (node (node (lf 12819243151) (lf 116009886015530) (lf 12819243151) (lf 12819243151)) (node (lf 8855446076609906966728) (lf 1062977069367787624) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1693418338862694456) (lf 1008913531129298998))) (node (node (node (lf 5033517067) (lf 1135007169977434136) (lf 5033517067) (lf 5033517067)) (node (lf 4228358195) (lf 1098992667415445512) (lf 4228358195) (lf 4228358195)) (lf 141302345375905) (lf 3309861)) (node (node (lf 10805797005) (lf 1080950779504394270) (lf 10805797005) (lf 10805797005)) (node (lf 9445602263833815416992) (lf 882802294725836848) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 7449976939) (lf 3391835)) (node (node (lf 15637880999) (lf 1135007169977679926) (lf 15637880999) (lf 15637880999)) (node (lf 1679437) (lf 936852088397725744) (lf 1679437) (lf 1679437)) (lf 1657386792662138928) (lf 13086916632)) (node (node (lf 1071961176731369614) (lf 17181179987) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 680007) (lf 14020088513050675216444) (lf 1080971125838446656))) (node (node (node (lf 13758734477) (lf 1008918473160097816) (lf 13758734477) (lf 13758734477)) (node (lf 173731159212093) (lf 1153018271025725452) (lf 173731159212093) (lf 173731159212093)) (lf 1990887) (lf 3359031)) (node (node (lf 720663361889681550) (lf 105564659679296) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 125357748953282) (lf 140750106132540) (lf 125357748953282) (lf 125357748953282)) (lf 1941613) (lf 3211625)) (node (node (lf 1044936280432214152) (lf 8265069192104676802624) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724033677) (lf 7010609525898806263864) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464107210014896) (lf 107212987596830)) (node (node (lf 11289920813158002606098) (lf 114361021128752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2023575) (lf 140754267586798) (lf 927853686511222860)))) (node (node (node (node (lf 4630585349) (lf 1135030264486920288) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 936826796945555464) (lf 1499191) (lf 1499191)) (lf 614427) (lf 3350935)) (node (node (lf 149536802717708) (lf 1135001674701570078) (lf 149536802717708) (lf 149536802717708)) (node (lf 12953575583) (lf 1153025967741452302) (lf 12953575583) (lf 12953575583)) (lf 15638241445) (lf 3375433)) (node (node (lf 160535408844834) (lf 131952938975316) (lf 160535408844834) (lf 160535408844834)) (node (lf 128106595147973) (lf 1071986464424575084) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368016167116) (lf 3449251)) (node (node (lf 8707709976289488486564) (lf 9298239987019668127816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 1153055657642852412) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 974903) (lf 131952938975299))) (node (node (node (lf 1122313) (lf 113261241024536) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 1153018270757289992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794719) (lf 3473689)) (node (node (lf 1261056277933662230) (lf 900806792530427934) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 106115691389089) (lf 1098969579281874982) (lf 106115691389089) (lf 106115691389089)) (lf 9076870068535266164902) (lf 3457359)) (node (node (lf 1892519) (lf 8855337975369133785142) (lf 1892519) (lf 1892519)) (node (lf 1663051) (lf 1153019372550635562) (lf 1663051) (lf 1663051)) (lf 1958123) (lf 11544059928)) (node (node (lf 11476983951) (lf 792710505801580556) (lf 11476983951) (lf 11476983951)) (node (lf 1080987069898670280) (lf 140753327751276) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2056315) (lf 1135014320695902262))) (node (node (node (lf 13624254603) (lf 105558753935384) (lf 13624254603) (lf 13624254603)) (node (lf 4094058539) (lf 1153055654153191432) (lf 4094058539) (lf 4094058539)) (lf 140752589553824) (lf 3227943)) (node (node (lf 1319053) (lf 9298239963929923944478) (lf 1319053) (lf 1319053)) (node (lf 1614019) (lf 1071953479075741744) (lf 1614019) (lf 1614019)) (lf 7449960491) (lf 3375457)) (node (node (lf 15637815461) (lf 7527172407557188288576) (lf 15637815461) (lf 15637815461)) (node (lf 51132458639373) (lf 1153029268558086192) (lf 51132458639373) (lf 51132458639373)) (lf 132507192107185) (lf 138551552344088)) (node (node (lf 167133284139057) (lf 950356289807319082) (lf 167133284139057) (lf 167133284139057)) (lf 581655) (lf 139105067245757) (lf 1135014321366990912))) (node (node (node (lf 5301723147) (lf 1080977167783411736) (lf 5301723147) (lf 5301723147)) (node (lf 12953559213) (lf 1153029266142167052) (lf 12953559213) (lf 12953559213)) (lf 1925283) (lf 3359035)) (node (node (lf 855771350710796430) (lf 918844286689706056) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6912860231) (lf 1071961175657136190) (lf 6912860231) (lf 6912860231)) (lf 13429788193594314408036) (lf 3178861)) (node (node (lf 15772000427) (lf 1080969471202066496) (lf 15772000427) (lf 15772000427)) (node (lf 936861435992506508) (lf 140751448506424) (lf 936861435992506508) (lf 936861435992506508)) (lf 7852679219) (lf 1134996726899245086)) (node (node (lf 1515699) (lf 116012436881464) (lf 1515699) (lf 1515699)) (lf 5973385289) (lf 137455464202430) (lf 1080976071694614604))))))
set_option maxRecDepth 524288 in
private def p25248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26ec278411d833629240018a4104d228e40a48a33021628dc115811d143e071c52a84b102c604ca08ec149146628dc0018a4103362924115810b0056058c0984005833629240018a41029228cc085811d14ae12542bf8269147206b40d481af143e28dc52a802b045612c409c865b0cba1c9c39486510ce607dc0028122823b072439486530239072632e81c91486083c10c41c9833629240018a411882072210cca45000629040cd8c30839309a451c419b829228cc085819b146e06f40e581c91472295450f86f90cce1c5c32a811c8337066c10c8a388337000c52081c514aa12c461f8163988a196a001c1491466042c0ff8a43023a1944393865b000628dc0cd8a490bc628e40e18163143d178e0cd8a49000628dc10cc11d0ca21c9c10c419b9872000e0018a49023a19443938663029228cc08581bd039607245298a388007047432887270cc605245198665147a042c0018a19012a287c0e681bf14aa28e426f8c468007199451e81ff14860abc08e86510ca6195c39387290dba198c337869b03be066c51c85e3143e073400145e3823a1944393866314561bcc0718a448337199408c81c117ae002e274805d031e0602001c549147a0524519810b14aa2f5c26f82590a9e05ec5228a5114b2000c0058051097212642f18a1909aa066c186835706f6292c24b82ea8ccb30cc0d58a39029228cc0d881b70cca28da341c6830ca930ce52481ff1486080c522811d0ca21c9c32d82591865311e028817a987328dc61c8203148930e60ff8a43023a1944393865b04b230e451c4c458e4e194408e4c33988228e2529ca55143e1be626f8c42823b0524519810b0239199650f84638056042c231813508c2119408f8c3d1885118e085865b0cba1c9c39486510cca047c2318c42823b047c37c811d0922295c6198a528c470f9c1f486229887014c0bd4c41835206ac51b8c39149130f6613865098771b7434d4c378c3619421b9c3730861185e2a586168ddb152c37646f380a61bca32fc6530cbe077a379c1491466042c0bd84df04b21bcc52a4c338942052451980250042292c17c8a188df3042c24a811e843329642fa8a550962137c10c461789ae13fa30ac0210a83042c08e448980420496085848d0249088638b86f88433043c32d8663026a001c0bd42138562077a103c541090905260a48205148105260a48a3904be081a105c667097a305a0fec6150019052610c8a3d0292290c0fe82b1040f085c52241fd840e292461b8219147a12240868207149205245218219147a07140e18a1f02c6196c30b866d03be07f45eb42078292290c10986170cb6081c61c8a36840f082c1038127044205345288219186628f2110c13b11d9081e0a68a510292290c1108a41040e16c452b4c338382153c52a420b843228f424482130c2e196c10581491486086427484ef14aa15e40a68a37021a089425881328427084c10c8a3d091301740318528842719b410c8a3d03fa082c2778bd703bd082e0938c3a83fb049c61e4163987200ac5248c33026905260a484ef188105260a48a37021a058c5288219147a29542a781270416084c0fe8a4514ae2904244857f188213a452985790ba61e7c3764c41841629140fe8a4104ae29240938219147a044c0c081c300ba14a2341c7170d0530fe0868133026a08ac0158a490386287a619c4b1186530f62748c3b8226060261cc10d044a04cc09884b1005629540e38a1e986f06f451b44f180ba037460c818109e210c217cc2df06f60be261ac371086119c639386708c87030c312c6250c8530ce0e28a548ceb19d438b86668ddb135c25684ff08d21bfc39386ec9863095c524403b80760fe2382c2df05f11bce0e58a488cbf1ca4337461f8c3e1c1230dc7270cb512f630d865e872f11a430f86f286170b8401d8397097a0c2a617c51f185b13942738430984b02dc11f4c1f8cba1ca43324219983e295c61782191492307c52b82571859086660f8a57043229140d58a39040e3092617c219148930b61038a408c4f309c3134c2b85be12a417a4c29821a04ca613c7270cc5307e60f8a4302be16c4528462b8dba18aa612c25f1481308e31486998e2e1a62610c05100dd307e0fe820b1482291412f8257147206ac5244c1d8e02306e38b8654983313cc03381808de3186c37884688a53286404a8a1e8337066c292c52508da14a260bc10f005604d260ac62f18271cdc3224c11805212bc09a4c0f89aa057c24c81a4981b034403384309817160c24d859698130f9403080650861301e15d87218e3a1c7c346462388aa114c2fb842b0731188639087230c42188c3528641063630161ef80c098071c4c3524c01874a0d2c1cd44ed819e03da19ec0ff01a7034c00c4337867a0f9c19b44eb89da13ac2184bff81a200625fec6e117f71cbc363406981a601a25fcc72f0dc10d961a0836497ef0d4c1d046c18c461b025fac30106960e8c1cd4bf387522fc6180839e97df0c041d4839a97db0ebc22c4beb8886103c053824b01de030c5f4c6450e6e18e25f3c4ad09be14ba5f2c49b09a92f8e285851909092f8620782490b6d2f661488bd897bf10fc1fe843308952f7606780f897b710d42264bd9815e03aa5ebca5514a6153451e4bd5887e10242274bd3886a2f4621f84478812111a02dc05b00be10c25e7c10b0241) (q (ReplayFast.packedGroup 6 0x4ec11f4c258282309251cca390b65310e09d81749883163c5f047378186312439b4bdb8b4e31b251cc3dd06291cde371844e8e5f03a4394cc130dbe113a393c5c70bed1c7e1a0838a8e3b13040bb4717817a14a41e64713827608e2385c12b0e091c261a78018806b00d41fc47078606121237ec4f70ba91bbe2208cd48dd310fc5ed46dd887e310236dc43f1471188620686208c8310cc32046b987561ae2090c4970241185e24386168db3043462140ed888603b2098c10d0261113e21f844e83ef04440fb4135821a04d20bdc10f02f50bae16d82ea85db0b6c17642ef85b60bba08fc10b023d0e36220838c87970f141e5444d887e1132078c44301e103a622180e881df110c077439188820e421c5c44107150e3e220838e8da31ba436846338dd218ca353c6e90d4d186638b861888d31ca423446978e521a5a329c7290ca51ad638986b48c631c4c31846ab8e3e1aaa358c71f0e391ab639786ac8d5f1cbc35846878e6e1aba33fc7370cfd1876343861c8daf1a1c38546d58d0e1bf234ec6870d390d2636e834881631c2405841fd8e4e07f2369c7270e0d11a6377846888471b6421146d18db6108a357c6d508451ab636b842287c71b4c1f146ab8da20f8a1a4c6ad069118de35583488c3b1abc1a440b18c6e02c2006c61d0019186630c800c99cb12bc09bc10d026d112621f844899c702bc075c44301d52f862cf8be097b3110c5ec4c998b8e3262619c10118651be608786f885ef0b7c17b45878792161a1aac2e306a90bce16f82f285eb0b7c17a4181822e06020fdc11903f532fe2088cbe852f040414b4c8b8532322a005c1170015306608b8c1897db10445f64ce1819e337e15280b501fd337603d808511ea0a8c1808547074210ac2ff4cdb8f121e3461885f9019a0a2c3794cd98a4a13f45774cd785ce0c5a66ac0e9083e0e32223c409087e111c0614ccf8812333c5ef4cd386960e02668c4330c7b10fc05d84478c7a1c7c3718446999f190c3754ccd8b1e23da665c0a9046513c62d284f09993171c09c4cc79986141c2f34cc58b2614d2283c50718e9330e28785950bd533063408646997f0ebc22d46b78dd21ada65ec6950e651a9638983dd0d4a0c6a225c43f089532ee061811d0b7532e61d2837c8de7110c05380ea856b1c8415a464587aa19122e4c5cb0b921212351c71f0d45193631e871f0d1a0ada159c64d0de60aca65bc6010b8e286265ac5c7054e3262655c53b195532ce2d3852b19630a8c2ff4caf8b3e16ea2dcc4c10b7104e61528138995b01ac1b44cab854e17ea654c2a701f10f361e283cc9907110c641464588860aec344868d0e6e1c7c322871d01d60f842dd4ca789c631d2652c2e71761328e17e831a99432fd447a4c5188863142366c0a7017d0f3e1e283ce8d730c0461f46958dd21b3231ac6950c69031639b86b8817703141ea80ba993f18346394c9d98921a3264dc6eb0d260af264cc6010a7617ea388c7130e211cb6125818c8337110c0cd423b84761cb20c6c28f014e0adc0c6867297e7151c5f94c978d361a2a646c40f191931f663e85b6992b131c18d4c93885a0e0a648c33f0861323e305824f05a5323605f811d0b6d08ee397871a847308e41fb823a98b331642d94c8b8b4e32263028c6c990f0f142c783ce990b09d415b4c8381d632060c682ba98ff152c2ea4c7d97f61c6a115c43f080e10dc11546818e5e1a0233bc7370ced31ee38d85b698f314fc63a4c77853a2c0a367c7370d9e0f8a63ac5a10b4a1212363c2910d8e2f5a639c3b518e3104422c4c6f8a9e16ea363c64504ea1b1a622c6450b121cdc38c85b68d271a5434946e78dce09d462246bf8e261afa636c5c70bf131ae02380c298d30d2c1cc4b93898e13f45c94c678c061172632c40b18c7131c2dd4c618206317a14bc0cf052d317e05a82a117b93176043801898b70a541694c5987ba0c6a62bc3b308b131561ef80bc98a7011c05e4449880a112251cc6890d221cdc37486450dce28e40754c51888e029c37580eb0c9f1a543274c4f885e179233cc71f0cf1313605f8c4b8dc6312638f863c988f13f45e6419b833603aa622c6f3056d310634486910e6e1ba432286e701d6105c2254c3f8a720e6261cc29f01f210bc2fc4c33853e2f724ddc9bb0c8930c62e785cd09092fe632686f305712f5e057867294af2bac1588ad494ab0a1c2f24a538dd21b9a528cbe9017d292e053867294930a9c522c53b0bf9290e18283f894830a9c2fc4a378ce6191439b8689146d28f6295855694730f542254a3784ea0ae2519c53f0909287e29f85450909286629d85f68a6f170413a85d68a6b14d429b848493771cdc36f4297852e02d407c457f88060f142bf47238dce1bce37486908d93144c2f346c78e6e1a2415b469b8e5e1cb2339c443051e033407546658d9a1ba439985d68cc70c7432dc6c70e5e1a8232ac71f0d9119061e283fd079e178e5fe8bde8aff0f3c05f85298d8e1cbc31d44f1896e17da115c5d7089608665fc872c841f17042eb41c98dce1ba4391419b856e063632287370d110486012812082c7092c20780c282930d4c5f741398b4e17e2091c17f0909047639180058dd21902001c19b1492000c5208269147204740df8005024614a451e41338932148a091c19b1492000c52082691472045c12b8a45031a) (ReplayFast.packedGroup 6 0x189468f88e1019a33ac0754a4391e610e41e28341010a110c06680e90c8e1ab42df8a32942701041b688fb10720ebc1d288f111ea011c20682fd098e290a3c5c04106da115c47d88fd0f1623c455788f5074a23cc29284fd142623da557c8390f1623c4023840d11f6131c1b682fd14870c6c34f8c13018a28540818890942b029c377c0850ddd284e17382f317651e2e47e804106da0ebc292810311f601041b683af11e613f422b8a13075223d41a0843d0882114c41c8891014e0214666878b17c223845218a150b7e175439580cd0d0d290e06380e90c8e17043564a1591ea22440428aaf142a10c403280910b4e1e22519c5f90bee0a2c29580ef071e1e3635f864a8f1300dc521436d808220e41b688f1077e011c47c88390812113c3718c490212033c650436d8212033c41c88f908121e243c6844f0dc631241b68a33007e012468f88e118ba337a1b6c8f9008220e4204844f0dc631243708bfb1a2a042406783e511ee171c2198431050e0db466d83bc86db0db4697c5e91a5b16241e74cdb99b62384695c0a91a4f092405f4cdb99be0a942d38cd5872617fa519c8f91072102422786e30d621b845fd86df018a345408480cf0b8e34b4519833911ee10cc6934a3390721e243c684c109a2133465788e1016a0a942d385ff07f20f245194ca1811e347c66f88e098170f842db4a9199ea23f238bc25119a90cf6260833880830cf40208a9111ee302c4798439193e23c41738839008e103c0818891014e1c5a605c33d00822a443068c9f154f144c14386c9198610ac17b837c8b0f168c0fc858695232a9c19e80410c062a425f8c05b00f12a4622c841115212a9e19e88fb107201042078aa711e2011c2638a9911c22f9630185c7175b169c15185f8954f0cf40208aa58c062fb2384c07b010a3282020caa50e120cf40208607152323cc47888f705ce0bcc5d74709954a23c419e81031122010455383e908aa20e4207804711fa23dc2c780c911c209445bf8839081e163c21d83c5014e110c0668bad15222aa407487090c920f2c35886ab061e16ca548c07b15212eb641c8047081e0f742d7831b17761a7c26784cb1826336a553c60718ad2a9619e80411547181c6394a999a3e04746574041808223da3c5c7190e36304c34d80e908421752020c8fd067a040c44888fb008223cc29284fd175a1e2c551808511ea151c5f8404191fa163c41c8891008223c402380031a1a23ec47884c715222a9c550847789362f9423b85969523021447a834b0a8e0e724e2c31d0cb7196c1e5404191fa10445f680410f17163c21d88390806029c3c3c3cf0e1301ec3628c1305e30334074404191fa163c21d883908060f1405387890f1a2fd447a8085138a2a9c020803f00922ffc06488e104a22a64178870909a213340ac8c0b186208e465985f515491c262218aa1066616bc17d86ab0b03192435e86ee85e30bc42cb858101971c2421840c99a3e04745f04041954e20e420180a70f161e1c001804100860f3c362821b18262a4407485410192032c0fe865098130334379433d91f20cf44788c0911e623dc694c43508921b8c62486a30dc22fec41c804708120b9c18e831707960f7c68dc5b10185302668d88f9067a23c468a8109181223da686c02f009530262898839008e033c204843308921b8c37586a3189218d468f88e119be01ec686809b098201ac604831c801f003c0254d1b91ee23ec47c833d11e220e4023843308921b8c3518c491a2f10242638c5598aa0c6a686c4331072102422586eb0c6a028404d81db00d63434604c2e507090cf668a8109067a23dc275c8f311f220e4204844f0dc22fec36f80c5019e1e243c68d171a36134426685c91a5a34a419a83e507d20fac21882a701fe30242ff839589d60e541aa4caf849232ba694c8f91072102422786e3189200fc0b681591a3e238405a82a70b4e08fa68dc8f91072102422786e318921b7c06280cf066e00fc68f88e1016a346c19983e9054e04ec05d8243047d346e6958d1a9a2f23cc21a88390812349a19ec8f711f220e4204844f0dc22fec36f80c51a2a042406787890f1a10cc19e8d2909a213342e48d271a5a0cd41f283e907d610c419f834b11ea345c03d80f5071e14ac2ff4d2d87ea0bec1f68301086223d419f838d1a5701ec68b4d2991f210cc20483371a4f0b941e64d258b8e10c219ec8f91072102422786e318921e243c6803f0092347c4708c5d0679348e1738d0a9a43169c1fc4d1b85f60c0468d4d1f815209240614d1d85fa0e32234c4690ded346e67d88f4975b23cc47882e705e62eb268cc5c10ba931662638c589a2f0a9c07f4d1591ee23e447e8d13907234462048cf4867b02d43c4878d05420cf267bcc1319ed343e05b80189a1b102468588fd0a2618042be4d0b8866163c5fecbdf17fa0f2a684c12f02e51b061e68bfb0dc2112a1c5c38b0aa61b0438a4c9585fa3252683c4fd0aa9341605280a709da2242681c0c7019e2244680c29301d5336647988fb19b223f267fc03f017933f615280f898f7100c2c7843b079e15fc5fd83e118f533ee1a0838c99f3107c1c64cf780f603a267ac43319e7163c2258bfd079d33c632d831699df0d8c27b85ea84c7098c3434ced8b8e17ea675c28b17b7180c5ed4ce9893a0bd2294c5290179339e09d81d899ab))) (q (ReplayFast.packedGroup 6 0x2144868bf5122928f613d891d17aa28f46798d3911d128f60808899014e24745ea86e50e221b8c62486df18260b341628cf311d202fc05e85b1019a03a403d8097027628f40ec42f18082100c12a82f1108e09ec4928bdf0dbe304c67988ef1a0234e614c8d349a03040444f82cd058a029c06680e900f6021409d81d90a8e246a679c2491a710bc621d840305e233cc4214a158a8e076248bc6df182623da47ac0af17be1b7c60980cd1a010bc6020840304aa0bc447a827b122e0a5416881e70081245e020858f0202226c053843b0a520104080889b0b1e0b34162843b079e1b145fd871b018a304c01f85a70f2e1e6462184c1099a13442d98c3102760f742ff8239142a07e41038916800b001406148f597be1b845fd843b0806321a178c43b0082350c0208bdf0dc61ac46a08bdf0dc21a6c36f8c130876029c2c78d3f11ea23946a282f09a8723ac08080a91136163c5f087190e36304c34d8d4311ea01ec042890f17ea245a6a2c07b010a2fd44734d43852603ba6a0cc411a7934fe5ef86e30d62310269ec101111d34ee04280e89a731b8c6248d37815202fa69ac1e705a1100e201884108122472201c40307fa210a699cbcf0a871a7432c42078a86081a698c4a305e934be32783db01d134a639585d49a4f021468e4d178b821a1a68ac6c30c9e03b247cc8f901d1344e32787249a23294c2254d058d6216da681c3010731143e35886a31471141e287850699fb0d043434cf1885a0e02677c4a705ed33ae17e871e99bf10cc1fe82e70d81337607f808b810e022c00c46ef85fa1bba62ecc5d0bd133462898cc9850e13aa62ac391012e155a521c0e900f6025c51e83a091f71afc37248f987be0e3247bc293019a338a47ac4fd1a3123ce1c8838f07be107c07448f189c6148a448c03302e120e63018cc88e131b4c296436d87e60e821a9c5c70c022eb2020c04110720db447d83530e12327c30688f108be011c1d983ad11ee23cc47a843905ce0bf41a08cdf062e162435086af050e33ba384c8f911ee290c209843310720db447d835308961b845fd889114860f94219836d11f60d4c02083cf079a1624172828719ba1c22521c43310720db447d83531486224606380cf1122029c22586df1826326414580ea948710cc1e2883906da23ec020844b0dbe1b843718bfb18920f3c1e6858905ca0a1c0728c5511e2290c1f085ad017d315641c843311f6112c37186e117f60f3c62486a3008e33442d88c54948720e421f836d11f60d4c02084d319ba01e402c8d050d9e02f417d8a4299bb144c1d8837d085617a247dc40f1071238630185e486a723ec1a98cdd11e220e402384c7153223845f2836c8cc70b9c21c866307993376020836d0822319a66dcc7d079d2ece626844a86a70d4c47b47098b8e336a1a9c8f9107223ec219844b0dc63124351835311e20dce0238d1686a723e441c843308961b7c6098353018e033c44880a70de60a4c5d9435386e61c241de830106da0a1c02080e500f20d4c02c89d38a8e0e82384c37306da23e4143843308961b845fd86df1826010438480e506f20f3c2c484eb8b8e17a21b9c83911f210cc22586e117f61b7c609836d0082274c2e3837309d622440538cdb018e340c5d9c0e91766238266dc28717e203921b9c36d050e010438483731a5d1c2641c80c7019e2244053870886e70dcc0724a91997a17521b6c839081e0db447b48fd989216021b6c8fd06da2a4466d88910b1e337266fc3b3075a23cc47a82e705fa33c41e54cdd819e010441c80c9151a238266dca91087620e40538cd98b1e14a25d9c5a719b92a460208839008e23c45098cf511f1284e1da841108b50db647e804110720db42c780c911c2317c5094a8d816a33f2509c83911fa10ec1b6858f1122029c294478785fa021432a85808a5314a41e747098e1203a232ac6a306350db654888f911f623f40208839008e23c465f88f309fa1494208845b075223d42c78b2106da224410a8cd9049223841048ccc86db23f42c788fb11e613f4292843b008220e405380850f0e2a32020c8f71072284c478840d008e0db4020865511f20ecc1d6810311e623d444882e705fa021405383170d46160232ac6551072284c478840d008e0db402084450866112c69481090dbe1b8c37588f3019e03143518c490c6a144c5d94ccd816a169c152823c8cab23f447b843b0b1e195466688f88cab20e450988f1081a0db402083b3075a040c47988f511220b9c17e8085014e0f2c32a8580999b20e450988f1081a33d262ec42b0705284e47b836d00820ed462e88f9107210241d888f3086a112c3708bfb14260f3c2c48ca1850e171c2f245a9828616a425f4c5d91fa23dc1b68041076a344c47c4a13942623da5d9cd1f074e238447a8cdf05fa01ec18b838d01360b9419f806b0705284e1b6860114252abe2d382a50bfd290e01f8338942723f4020883908ae344447c478b80f603fa1b6c8f706da040c50988f31072103c3c5804106da23ec44880a7019a290c47a83a911e2011c17384c7063a1a7c3548c130c4a03ac68f8ceb11c1290e4488a43019a20e4053840f010a03a43248c490b4e349c4704a4386da040c5214a418b8e2902521ca1311e620e4207878b00820db422b88fb1122029c52188f5075223c402382e7098e0c7434f86a91826) (q (ReplayFast.packedGroup 6 0x347e12a8df49a17123408f4caf87fa342a61cc40f195d0d262078d1e84df0b741a44201881e35ba090c10b024104160828c3882f307d41378179034608040d04e1197f203b2224c4490dca1c442ac4e0f83e6383630482d09c17304c22185c10ce603341ed8686872b10c403283949a3b0d0468e4a5784ea359a155ca5705560ab45684e09853a3682703c0770705381627e858f179932e616f82e31971380e2c78bc89c03163c5484bb7976e2d842a68bb89bff131c3a74da79b4e206a680c2df05c634026fec5c71bf70b8c1e380cf086137e616f82e30a260e0a61fc2e305c230fa6fbc1870a4537d609381ed02ed37ce12580be952310ec54883ce99eb101c67a4df18982374a4ddc9bb01d9304639480ee85f3128c17c410d821a30426f7c10d003a12346088c37179d081610280df033937b6019802f03a905160be8144987b1be461e8bce9bd713740bd4cbb814e32ea691c4df1a4537a626b850084c7049c0ce426184c2098a6f3c0291bad37961128c289bc7014c0bd4de189be05ea6c0c48d0a9e12b46c0811e9bbf153c6eec4ad0991376e0158dd69bb300ac09a4dd7896204d26eac5491b6d374e1288d389ba30c341dc4dcf805612bc09a4dcd8daa19826e5c02f0121372661e817a9b8f00745e74dc5895a12346c08dc380422f3a6e0c327185536fe23084650a0136f6028817a9b77021439480ec9b731fec3fc80189b6f138c28f4db5865a127417b4db3880a113a376c4870dd936c620584c70a1d2c7e24e832d05e92c6e27484a50316148a56fcb1f15be154458d4d93880e364c2274daf8e221b926c9cd930dc936b618684d4894f128c25385ea9b570ef41994da98b8e179a6d0c1e71b41369e26387ea9b4b00440098c749b4318141408da09b4707b41684b4384be2d0a6d0c25505a1367e1d28458959b09a456641c9839216ea6c4c1011b1136761f48a489b3717ec2fe85a51861366621a844a9b2f01ec05280f68afb0ee42be83930aed11a623484c89b2b31d424285450bed364e38885549b2310dc22544198c961afc3248443010a0bf43558419071902fe20780be9a83103c6a04d458b3e35126c7c097153904fe09f84be9b1b139c1aa4d8b8c120a7c16a4d89819e0392069c0fd01f602cc0694d8798ea17f26c2cc3118f317e463c85fa9b072d9c04c8a809b03132436a865895832b3c569825f15810dce1b98ce29a1313046844d7f93762f42660ccc104d52ece21983fd1765176e2db823b0bb535f628e85e69af714741c14d7987260ef26bbc341071d35d628a85e69a0b34143244d73885617ea6b8c0b3003135be200840b10d530e63058c389adb07b42924c3988ba0fa41f58c389ad714ac2fb4c7d8b1e31f26b4c6b10b75359e27e85c10bb1359620780471a3d31f663e83ca8807100c07846d18da21cca6b1c0cd052602bc5288ce29ac3167c66d4d5f8302071c6aec5cf0bfd356e60d86289aaf101c6ab4d59814e29443794d578802103c441432f88720f3a190c32f06420fe26aac3a306fd354e08781208d071a0c13b4d51989a2f4a6a7c2e7079935362db81c98392112a6a5c40f0d6231242dd83e1017d35261d6845e9a8f07b40d34cdb8802163c21d8cda9a8b02a46464a878766117a530c41108b928765308a1d01322a1a6a1c239040a05ba69ec705066534d630f85009a47309c0bd4d018a260df266cc58f0b6d33161298d3498871a6c32346f183ce310a33dc6970cf518de37886369913023c1d042f18082041c17847418b4e2912201c78d07210bc617880410e82100a47ac5890d622f823d0c6770c711e7666285f68e830a7414086050b8e179c2fd874104aa157c16847418f3a1e84644457f85c610c2201c04108060bc42bf85a700820a6447a8741124523d62d3829911ea1d0448f48f58b4e0a6467a89270e831824522457f820215fc420884311ea208a2bfc1010afe226c44c889f1a7e34f22bfc0a708061d0448e892511d610ec124858f0afd1d063a0892111d210dc5fac91708951d065fa860904aa029c3a086df1826033413d81f301d60a2c1684bf5924e34fc4764905920e14e448047418866112a1b9c9bb17bd0bc602081070082100c17883730e82210c4828d411a011d061b982f10082322c2018741108220dc21981010896245c4114741947a16243a0890311d2011c064474197ea2f7a1b9c37300820bc448281011136210c49280a7008e247421d840319b11bbe2c780c88cfb0a742a385fc8c3b0fdc07f4373887e0bc4201804102020dcc3a0883b1082211c4118d23098e0f142198bdf0b1e1b7c37086e31826031434d86b10b7a16cc1f0859f0dde03342e0824d01d21754343867d00fa13e430e437380820404178840306e622644818bd5014e011c3718c4901790dce20182f117be1b8c3518c4906e633d44844d41808e131c54c4145828a0062680cc8b11d52fd637186b1147a162468048f591ea20da178c2f117ea010269cc13b02e1329e26684d109092fd65fa87990f2e329a5facbf50e7e1d0c6534bf597ea34e43ca8793194d34e65ef86e30d6234066458be10f061e14653c29d191328f414085c70c0a179c2508c89194e17ea5fac589147b18142e382810bc90bc6020825505e221040808899014e24745ea86e10d361b7c6098921086e100c51e85c1019a175407484fd00f6) (ReplayFast.packedGroup 6 0xd9c20a836a8c232f8468988f685872e04161827b0b1218441548357190e2bbc06f8b5295df0d5c30882c30b12163c643825504f613f45778e8d1cce2472643c25504f615242e8852508f607b4093821d03f6392410284e90a3e12646e9406580ca0d525e6c32519d10b0e5c082c2970710046434b8184f609540838d449403095474442c38586038406f82a914022d4e1788b21824e351a500c61105862c8412a80e109fa152421e85d106ae14940f68b53058a15241ab85d109fa280474685a71aba129424c8d3894030d5c2e8854908f614940708a01024e39a410e84991ba607ea5a9c1ed04aa39ba590c0e101be15242e882a906ae395c10d8d4705e10b0e30884fd0a9210f42e8835705862e04590825504fe07b416782990bea3a345a98b830a9e16d438d869b1a312e0612a85d104f60b5c6b68bcc8587095430884fd0a9217441ab8e5704f63a2414c8e8d17020b0c73a4e8d9d1a17045fb89529d1b09242e08bf711053a2e25184e70a3d3a260f382ce964314945904e8788163162176c025092e34cc1764e8589d2147a730c4750a3d184612a82a9195e041c308827f0c162e160f682d68c2339841548caf020e184413d860b05a60a644768e85170a09244224e858b1e247a730c2a9195e041c13d82151a89184613d82a9195e041c3088e609d0704f40b94e81810a0e3273fc4fd164135163058d449cfb06642924e7b8802103c4424e7983261492737ce6f05a12b2e5808259159539de0c28e5c9ceb13f421e8e6f059d395e23d8e569ce7029c69d4e718b4e17f2737c28b053217042ea872b1826302447b88529a5317047008d289cdb065c292405d983201742188e6b8b9e0602734c5d10a4a147c2e784e709d210c406b826288f711bc23d851e9ccf0a64732c1e3059d398e083861104f60954730c1eb05ad38062218e009333100420589989cbf355c64388829ac709242078d629cbb017403c4e5b984a006272cc58f1561395e25085969cab0c241d04d1f898200fc68f42bf857e2bda729c2fd1c55394604680189c9f15dc29e83b89c9b067c03c4e0d83e23832725c24f1c1b0a647064237846e05c2657ccaf065d142628484849123347c09388910095392614a82ce828b07640a281d69c8f134c722c1271ba5383e01f86f08e830a6430487409b13090c6a2c29d05a532be13d89af853a0954707432f865e26bc4c1840710c6351465789329a8b0cbc4d780cf016a1f5c3ea8bf5854a33724d7c9af1032206c14dc10104f6362414d8bd2935f26bc5fa8407110a32be12480a91aa12fd614b8954935f26bc2c7858917ea28f44468bb3849202a45d94bf5852e28f44ae4bd3819e2fd45ee49af935e2f4a5fac0fb00b235c25e9c297110a25541248d44935f101c21a83cf17f61b846cc4917880e10d45fa432f935e260c45c8863195e261c48b893317a61b7c370897f0b8e169c6098c09051617fc2a28287080e1f5c3ea832f0b12161c2f48e4397c60102197cbfb065d245e4d788631172260c48b8bd2995f26bc45c8caf130539061418040995f32bc4bf4e3b89461c1271cc2e7175d38de34d8bfb087a10042c783cb1c72196a5fec2e717f926be71b883311b626bc207843d08961b8446b8bfb087a321a71bce37111226bc71d824f04f6103c40c881b0532169c2e089b10b1e2a4427b8c251246006409380711a8d38fe2a38e3d8bfe10ac6dbc39d07420c041e04d5d9b6e357428f4e3b911226bc4ac824918f626c271bce37135e101c21e844b0dc21b8c5fd8c49190e221405380bd007e093c14c81e70276350a657c43d080e112c1e28caf0b1e1b8434d86df088610f406685c10d0e38e61ac85d49c6f26bc21e840708961b8c6248cf5110a255412486cc935f38dc46f888d136a2f4c36f8c1311ee257405380cd181203a4145807b010a26bc50ac13b03ce2852378c2530de138de71b883311b610d471c8c8b115538e6207844b11ea1b8a71bcc8b1c6e222421a8889080e2fd442a4e37991638dc4ac88f70c9223d647a8a3c9c6f2f4c6d0828b0dbe38d66098c089c67312c5e84e3184ea0632717c43d04ea295c716cc97057135ae2cc8d6a8c8b033414786451c4938ae1a0808501d21e341c64e239c462daa5aacb5515a138a613a8d671c4f325c15e4d958506180c2e385e714aa142c28c85931b293896066828f1905388e56e845716c52df65be8aee95a72b4c5ac845716ad2d565a8845716a92fa614780a718122fa40b14b7d9702115c5be4e21881e092c2dd4cbb881e32ea70fc13b03c2049c70c83311ba531b63018c6c9c3b132c2678c309a1f14ec15181d88173386c68780b883a3078409d8d0f02fa074270dc0d100e2039270cc251024e05ba70bc2e1078e0fe270ac33b066a384e24e87048cb70f1421c86ac8b7b102c21e82e70b1e196c18a45b58b6a0f4c2de4663898e198a700c0cd1a2d2fde2008e008ecf02245fb47658eca1d9c00c4df78efe1e0400c4a4188ba0fa45204df5868213f426383628d6710441d4845a8a1f10f41738c7c86c7102c21e858f05ce143c3598362997b10f42c782e70a6e32f41e5467987ce116a119c4391a9d0306054859f081e1ac462486791872030411984c1007e04bc09381729acf10f46b34d5f80c6357a064c40f0191318e2028c629533103c54c466387fe198a6b7c4e91bed)))) (q (q (ReplayFast.packedGroup 6 0xf843394363828a219421e838d10c613f442f83c50b1e0d8c6b4885c86c70514432838d10c60d8c42f858f078a13f421e8d290a8e0cfc1a0885d0752340a1b1c14510ca0e3443184fd087a216420584c710be37d4173858f0b7a0d8c42e8db1138a0bec1ef841f067e19243878a42871b05141c688648d770d04693438d954617040668145087a110c42c853910ba0d0404282fd071a1aec3618d2f0d591f66208830107520cd23e4c1e519d11c9609380408e0f09445aa41458e4a092c0538e2503ba029c39286730c921ac432386af17d200fc1258e25031a09cc0668145081e1f242088c9f0132180c2e3845914aa179c1d485890b2a164c27b85b70b6a0d9c2cc83dd09820b942fb8e2b0672138c405880d0e0d1f26392824b014e19cc32486b117d200fc71281db031a09cc0668145081e011c30185c714aa162430885b70b320f742fb8e2b120a3464674893e8f3b0ea418084111a791c960a280a7019a1c9412482870c06171c2f285e70b261e743e4841108b20ea45f2892d0f461e941a080851466169472147c98c06171c2f285890492103c5f28929125e131c02382e7087227123cec2870c06171c2f285930b2a179c3ec87c9068202147298a330f3a169c64f89328f93171c4bc87c90f96330a3ecc53912661f5c3ea85a71b551c960668145014e103c30185c714aa16242ca85930e4a18443ed841108b20ea43ec80851c5603a41ee8d048fb715241ab811d0f861f0449485a704a217dc5bf820707751c9630185c714aa162414385e7014e103c30887250186011c3ce8c9f17ca24ca392c40f0c7218946098725181216dc145859918d91e763e187c10f3a259a3eccbe5125905160a286a184961a1605386730c92312405f45c583ba267a2e1c5a719610e5e2d382a3148909de0428a208293181c5224145814e05143ec87dd019a260421c814912f6021471582ff07ae03a41ee85c50b86192435880410506049c3508591072e1964342811f04ee2cbc559845716591a860f0840f0c2216cc69c89348293103c06689810d4225a4208835707520c0465d83010752104406687db0fbe029c70a8049017a006431c8cf7029132ee01f8e14982b305404f46a1814e394c023897b0a72198c4c34145828a2a8c21e80a7019a17041eb86a10c1e191c074807b17e625e427e8bf68d43029c21e85c1019a0f5c208840f06ae25d41d483010d4219246248cff1c291a8606680a701d201ec5f94145887a029c06685c1008232ec12483d71be205142c7860f0c8e1c6c3508c0901d20a2c03d8e45125225842a3813b03c20762722c40f008e0b9c743831d1c3224ca3e6c1e11c89051606680a7081e1f3c3e6896312fe24bc02384fd098e02f431c863f18261c4460480e90ab2154c145807b03b614ac0a24df1814e10f42e080cd07ae103c29c897512c224b4307804705ce049c0f786a11be20c7265dc041014e103c72485391cae163c4b1897f0d4b011c26380c319761a9431f4e57814e103c3088e570c1e18ec061803f008e24a4730c1e119d1395e4b1811d12fd3926053843d0b8203341eb840f12ea258430780470c76030a29cc6070a720eb46a4862308b138de09d81e91a1d38660f08d389b57081c2fb43d788860f5a6bac1e11c8a2c7c6744d6d8b4e17da1ebc341010a38ac07483d70d5a191a6b4c3411a51357603d8bee994b17bc218411d881e011c26380c3023a16d2641c5a7054617f2332c59f048e16da05cc2050172218465280cd1aba0a0c3328853048e02bc6b4888b1a3222240ee8c829ad3081405c88610cca344e42986c7848e1b1a332cd5d0506081405c8ca501ce0d5c2d382a30cca171c68c85ff0a8e344a332c861111610f413a85c11106397c2c786649abb02e44214d47848e02bc0cd4d3989823912661c28719851e76283879c8b0f17a42c38be299d304ec70c40b999d202e4125838a99d30a3c05c4a518b1e175a1c5c0a7017e38d431c40b9840a0e2c124893104861f4c3e880e702760a8c2d38c25047e042472080b900810e2e67480a7081e0e2c5288c08998f171c661c601198e32da3cec5c7050e1804661879d14a90e2e10282870fa61f4414582931932171c498832f0b4e17fc295854712ee0d0469c838b09ee17a46a2c5950b26287a69cc5c70b4e17fc2a38c99065e0a1c3e987d106ae130426389650276094411f823907d60fd40fc8a1f0b2a17a42518daa99d308144c28ce91812191c307897c99d308144c28c7b19d134662e386011ae9344e08483bd15f1034606884308717154c1c5870f07ba35a2674c28f12f932961478860990f092c7184b8588d639825c0c47108f21352307c443019a170471b420597020812294c255170909c612a81e704e111ee2638ca48847011c51842c38d56108a140c4a705e909c608382810c1e0b5a102c2551c120812087c10f022209c2102c2c3040a078c49242058586222c13d8925040a33a472480df164108161ab82a9195e152423d82c30a5209ec4458589124a321c1028ce99ac6256a102c81d103e152414c85a71aba04b410e820502fa396a643ce49024e07ec10e452985860aa46578d5704f6222c4d980a70c22256c0f385a7053210e42a482a906ae3924178812701be14a4590803f1aba12640bb4b53811a00f206dc0db08612bbe274818086d7044c08b819c86cf) (q (ReplayFast.packedGroup 6 0xe8c6824d5d808e0282682c42b1a09353e21a844b0dbe304c06283411a9b021447c486790ce184449b4d3d8856170a69cc4c708911b262e386010d9134be1518af89a530a4c4974d27865e25c268cc01d1a2b12445e74d1385ce1ff2688c491023d343e123824b10a50ad615a8c649a0b33bc1c14cf7815a20f266cc6d70cc132b636f80c50e3d1a4668886908483046408a8240993b02b44334c6d98ce0fa46364c51962e17d457c4c4383f2329a60ac2891c35302e17e831697b31b0c32780e895f7128c2904887849202b449547dd852619fa36dc42d01c919fe21b8c508a1f0944674423788023362101c58f021d066e205850e8183080c1478237088a066c3ee867f0c92304c62486890576076c05680c1197e2a5c2e2840b0d9a077444640c1929621ec06089128407221c125828f0336080c14786da8407090c15882a302762bcc1018238910f0a3c151825115d51f6e1bb82f28d0b05a457d4237833608dc342824b11151a160cd82370d0a222a11bc2370fb51ca639488f68fb7101c0cd87290cff0a3c0668bd91812215a11bc19b046e092c147867f05621b6e42382a303c22b5233fc67f108d1b1e09d8d0e8cff0a0c4374237880e066c066828f1ab2221c2198bdf0db61b7c37086e3056e0aec6098bfb0d6209cc0ed8673079e211c1f085890b761304128812715d608dc10e4679982a03b233ac28f0b17101c3948c0886870d0c15b426b8d8e09aa0cdc58b033619d46438d128ceb321c13586791939162e643821f0336162c135c4071b221b8434d86df0cfe304c21b80cd051e09d4135458b910610ec2c785370e661a5472f426d85062112135c5c10a6e382c339826d01da09ac2ec858b09b602ac029867503ed0ae60ee82b88cf3167c1238cda88ef10ec1c6c58f0a6d066e0cd8a970336321c65f8c0b0876163c1c686790fb61b1c23b884a8fb70e94066828f04ea1b1c622884e8cf3302c621843b0b1e0e9406682750fb50e3606686790719302e44280cd04ea19e46054c9d8d8e2142640c497179d19e62a386789817302c43e4c4385460a3c57c4b15993a0af223bc4c7162a11dc5874c0b83ba02141478e108fb70e340ee828f19010e3643f8085051e14dc62180ec833728cc1c686070fb6066a522c05b06a91f6e1478cac8337066c123824b10991ace0ee82ba871b28cc3ed824b10f2033414782750b821acc433840b098e21d421d858f07191ace35981dd181621ca3edca33033738c4066828f04ea1f6c0cd868d0d6229142c7887497f32fe40754cc1998219ca674c13b0b4e0a8c11f4cc3880e36425c1c43b170532f61f6843099770ad42da4cb3887614da658c24b1ab132b61518b029903170471685d68cf30e9433c8c68871b0e342eb4c4583ba302e0428e10980f05b45874bf380ee03925c4c6d70cb12dfe21b8b2d880e3532559c53b0b852a5e3038a86948b0f5460543438686066a521c5470b8519d633a817a947302541b44a33888a02b24e2c0a701d1241629e857686871a341ea834290df0a8c57947dd848e092c42b47db851e321235bc0cd051e36ea353c2e70d4d043e21c82e7098e043a353c40108720f2a322c5c71985186653b8a3f01262a5a2edc1891cb9043e205810e88f70a2468c42818b3e176a102c2e7171102e621e8536815b081405c8145015a11ec1408619048e2f943a287471b2a20da30cc6190c06171c5f2864503ba1a9c712807b010a02bc4278bf31095191673d885514aa167c62288f68c33171c64f874f0e9a330a140c0ad08f6051414043d78b1213ca140c30d0c06171c1ab8619048e19145f2885510a20a1c52a82810b2a0f5a32dc5950b26121230cc6190cb61d743ad8d95108919165f286448cb714e414780cd17ca1914057819b1ca609cc68c883e8c8b171c3a28747198518660ee861889e30d04740447b815a05143a587491b2a01021ebc47b09e213521b1c13b02e502b60a2844306c602b41eb888d110e19144408341010a1adc1238857019a0a3c07686470c96196c35f85bf196635da322c645048e215c066828f0fb621c41d485470b8610ac68147db908e1f6c076807b0a8e07841518ce68fb710e4200864717f6353a322c1dd0c8a1a9c263807b17e621c235bc1dd0d4f03341478c8101d9186626386448b7b10441d4845887af0d8c05681450a722a8c4408871019a0a3c0428d150d750d9e0cf819d09ee32b20fec5a705460522087c3cb0d962fec601871b147102b61b18145015a07f42c78aa3021e22120fec363028a0f5c0fe836689e7301c2db4367851e0d9c43f81dd1c5d107e279835487b7077415e43d7954602b20fec0ad06c610f4066828f0a6e1cac60981fd1c150b7638c8c1317b107f619f8d5d01d902b61b18145015a21ac16e83d6810302040fe42dd851e09d4307868b057214e40ee886e815b080405682dd0b1e0d9c43e42dd887a0b7429b40ad840232f405684fd0a7222121ebc86906cf02141a0843d0886033414785c101da0f5c32383db0d590d0e3588c0a85bb02b413a828f019a10f439587330e6a304c70586a70d2619cc076835905720f7c04b8316821f07741478e2e815b170413a828f019a10f42ec872b0e661cd4609867f1c161adc34980eb01da043c13682dd06860d1415c80ab015a02540bd83670cce0ba430c438d8e621ac43958c130b66) (ReplayFast.packedGroup 6 0x291c1898b8a97b3194c090435186a20e825e5c54f0aa22f2a0e4c40703912f4e34d8d6695f710f42ec4a7596ce153c5dd40f1819a02bc14980f094e3171c300813894df037c5e946978916043417586970cb90f561ea83df0635298e203844e94af103c12585b69483033c07d48e18b8e23824fdc0c5182635324dfc441086a33f2406c5a70bfd201602e86df101a20124d7c10708b926860818bdc8037006c243836113330c4c175494d851a32124a1c1dd19361132076c0cd051e03b239bc08d0e6d23e628e82890bd1203e147841680bb0314609805c900b11342278415101d03be0428c13018a03bc14588050bf9105e07786df082d23ce3018a4087b30ff41ec487d880e26621b8c3711d1508ce1ff82328ddf1004377486784a2350a428c43d14ad1ef657d837e86db0db42fe478d8af60dd42bb44f5869a13d2040c07d0101105e04287bd089e105c20a83d101da1e34740480f87aa202a406c4170899202e0428bd9071d201629588f28feb145c1c147bd889a03bc36f47af989a113a3d5c2e305be0e0a3a9ca6301322a52397c6391892304c371872e8e6f0d2c72a472f97a2105c37940ef818a304c04280ef01da0f7c67c46f18812364233dc723089d161e2e385c31a8a15142c34637848e0a4415d45ad8a3a06922bfc3c70afd1676053824b1c49166e0ee8d388a270a2468244fb898e154a254c51307620df21cec34b0739124e28e85e8885b101c3944421814e37ca20ec0e7088a011408443d988660f2a183c3c903f50b361a58cbd07410b1e0ee88ec84a70a1c364424d89a60cca0ebc085018a304c210841d11f1011613d89af00890746023873681130224728412b8a561552094c42d01ae0e0a075c3f30079032e34b86f680bb02144794045880e1114022812b019a017422786df182623dc14e8da10196215c2a385a71c7a17f403d82cb101a03a2065c407089e1b7c60988f7053a11143708129088a101c22786e10dbe304c07580a511ee0334076828b0196074430788510b4e0904127823f0eae00e4044801883a337d442640eb91ee033407580e9051604a603d80cb849a2134307885080bb03340958045080e1114053805d019623dc60480e905162f543718c49014e368403d81d10f7e1ef42a381e703ae38f41f985a107420e7c215835118320f042fd8c75194e0b2c0948cff02ed074603d824c8197304c36f8bd480bb029c066812b008a0aa420384451b2219fc36f828b0526304c074807b00ba32bc50a894880bb033405384071b221b7c60980e900fa01ec3718c49086e1b8434d86e50e221a8c35886af0cfe0a4c14585c102560e1c022844503a201742ea84fd09f213ec12688670f561ebc18080cb0a8e079c1d085b3052a0cfc2a889fb1c0109362d38e3e83a301ec2c781d109fa09342958e3d07e60e8419f8369012602f2126c4fd1a0e154c04b8d1a83a328544a2412b808a0aa42038445019a04ac65789a110f20214053872e82570334203844f0dbe304c47b81d1025609346a7884d191621ea126c84f19162202095c8f7019a029c60480e9051601ec0428da11022203c4a881e70276094c11c81d904a633a405b813b03ce07e450f812b1ba605bc268804a83a3101c22786df18261b8c35886e10d36031406684370b82074412685d509fa21cc04280e907be0f8414a8390849b101c2c7887d1a9e21d20e8c69b11ee03340538c0901d20a2c03d80850b8209342ea84fd12861fd43fb890b04a60742126c58f055209544028807129a0bc40e8c1d119d101760238c58808b0a74203880b089e1b8c62486df1826382422180cd008a029c60480e900f609341a5854707420fcc17082fb07da0c1c2ff85fd085e0b3416381d903ae0454618831500ba02f404b809314e226fc12b86cf14de1b342d6820914e90c5603b851b034e12a41c1424d880e113c36f8c13019a011405380e9010a23dc370869b049a254418a843704f617042ea84f71ad2239a18ac58f129909360228407089e1b7c60980cd014e03a403d86e318920a74372871103ce04ec0ec852b049a130467f86f0849b304c06680a701d2155c04b80bc81970f642ce859b0c6e3802022c407089e1b7c60988f7019a1b8c35186b106ae0aa4065834b0a8e33143a98857109610dc263804501d201ec1d082fb06360c5404b82e51a7213dc06f8382808b0f7c1f0831b062a16cc2dd80450926163c126867b05dd1d4e0658547019a0a74203844f0dbe304c2d385fd05960b346dd40cb880e113c36f8c1311ee033437186b10dc21a6c06280cb109e215c04284370b8203a41ef83e107220a542c78850852b31fc2d940cb819a0a74203844f0dbe304c2d38dab01d201ec04287550ea609ec127813b03ce3094674829503b20fc42f78bff019537d61278ce89be3151c662480b880e113c36f8c1311ee202c3718c490a8e33146f8893f10aa011c05380bc9be3151c14e80cd0b4e17f416582cd0a8e36ee40680e900f6339a662c34b0746340a405c407089e202c6624db19abe074a405c407089e1b7c60980cd101621fc04280e91b57093c406c0a519d1202e06682990dbe304c05380e900f60214406880b04a6079c09d823903b209ec0fc8a1f025605c448c84991ad301dc5904cc58dbe304c06688f710aa39cc4a74295852a3312682c34b0a3a01dc2f385eb0702))) (q (q (ReplayFast.packedGroup 6 0x1894411883712aa180c22280ad107a167c169840b08be0e9441f841911ed1896169830d081a011c44f888f01520d2454c859f0c4a2c743068c5913b2275c4a78896913f0b4c0238e0917d20102423cbe50291188602384c70c4231921f1c0ad12210c3e22b8b5a82930f8c492830f11de169c1518149124e211c6b4889f12061b46083827b191d0f8e18788ef07c6353444f43e387c6010433a884687c70c3c4778299052e227c0668847014e102422786df182603a403d8d3b142a246a1b9c0cd06e50c3e187889f108e02a412488f7052619243688c4918d50c3e4908847061e2ecc492430f8206211c124840f0b3e02a41698c6b1a82011c3128927153222ac48083e305fa246c1d6830e9203181c4eb48ab8c0e2762187c30d05f60c3c5158b0505e63434600483b9202379a368ce350d121b7c3688bd512491b4648482d31076092c368483b820e0102368c2bb03ba2a8c49344698da2359a169c46905a6241c3038a9711fe1114056845d1b3a224a169c469107622ac44982d312070104479c1dd0b3922ae169804108d2077441d824b081e22ac29587bb11c623cc2cf828d121213cc2c78902915711a4169804103ba0a9c455828d18be238a455cad514262bfa234c2d3115611a2140c4010b1e0a02234c4110082319c423846918be20dc123859f19b62102455c8ab08220b4c6338912942706ec0dc8a409227152465f8525008207744898ab71426010461b88ef18be051444f4c3783ba2df61228abd85761a3462480a91be52ade65f89130082111455b80ad113e317c14688ee956f32fc489804103ba15242928a1389fa388c0208a1304962df2509c16902b6053c0b38b19156e2af46f78a2e922701040ee89130182225462f88e5051a167c207824b09e6163c48649af986e0432480cc371b8d22ae1698a13197e104448888451202227462f88ab014124060a28844915701042cf824518ce0104493891f0b23163c11b88ab0e3511a6060882285af16442c6846885a70b4c208860b135d0b4e169810511250b4e3058445015a23fc22f83a512020214547825504f60b4c0db82d688371064355841b1a75314e2068c5297e30a9473848fd810a0bf405388fd18d52f3620680470f0d2c7644e84c711252bc644e8c9f11252abe0088015012237d251cc3310781266600f899892bb0c2c07f4959819a35624aac837015e208a4a7c2fd07c5157e271855f0a4525261bb8bcc8bbf12bc2648dcd182d15ae369852e81bb177c5f8836f01ba10c2099c56b026524fe5928933963a16c457845cb861a012a02dc5250a46172c02d46a5814e103c12586a491db1b84455c69b19652156200858f129a1c8433245438a8604823ddca8d085e2aba3dccd7107f10ace1478247056623da3c5c247129916de21f871f1ad61aaa1b6cd7306d9108613c8e64873b012c00142c7874a0dfa0f3c07b0a8e0e72050c0a107d239444ae84211156079c0818c6683cf02840f3893312b22154125840f0b421694728895d0b8e16643dc87bb050e25545ef86e30d6216dc2c482c70bd110860f3893310aa108433a8958884302842d085a51ca225742e387b90f76180c14385e7058f2f8c47640a19ca225740f3893301420b1c1448cff12b2108445587b90f76171c1538a630bfe1b7c370852b0a8e0314357894f1a8a17a447c84f7129210d46bb8341147102860f3893310aa092c67f8959080e108445580cf1ca2257472a86df0dc21b8c37580c517f63124349863505760a2c4aa84330f1624fc2e385ff0a56357403d80a1007e37cc6a583cd07be13041728391066e0e4c4a74d5d83ce24cc42a824b084222ac06780ff014a02fa3c5c1d11aba02943c54e5599fe25645ef8954884333fc4ac895503ce24cc5ef86e31892108442a4cff9ca2257414387b90f76171c3018cff0bed394e14388e09ca3079c49989550d2b163c659867f8e661a545c142d5819a19fa0f3c29d03ce0b544ac8e511156107412a827b059d0b56083860b04f60b52728c7b90f760a6a62ec51d18b9392636d83828473046408a82389333122c4cc4ba38962137c5d146d98c36309c60b84650db1391620e80ac9c87126428f4e3f854e023c2ff842b085e0e841fa80fe9b6304ec363853b1b6131b644d8c6d111e2f9444d4c6d851a0a2c1788c6c9c7b0a2c0a44c4d851e313257ecafd0a962bfa717c0c1113938b606087629c2b25c405688b894cf299c0498a229847308c0374e11819e1dac3b48bfe9c170a9c5ee406180c2033c0484df5822a045c0ea4de3898e2d826ddc04717d134ce69982ea88070bf4042840287cb171c067810318ce180c1f283e907d617dc1ca84ec843308646cc439d874a0e726d5c10308b933e60538c4c8d2310dc204869119f135a605a89a0995f0a846574d4f880a156438a8a53089d353605a850e9a93040c479461d8c3a17fa6a1c3f119b901d603a8018937f36644df86de8417082c36c4d3989ba378a562cac715e6095c1348ac4958f095c12f8ac69a6f2b84547809514d5346e2488bcf0ca2309c26e86d8975315346f4466b8cc219ac5d1c135000e05ea57fcba315fe115c5d44d07816a2034682c42f01fd33fe6a288e099f309144a64cc5848a34da635c40d18d532f614f8da0995f02d40478c7f819e03fa62cc60d1a9131360668bf8959b2c0c5668ae69833) (ReplayFast.packedGroup 6 0xba41db887d1702011416f8341098e2eac5dc85f50be62e84147828d073a10143b9837d0f6110166cc88fb19d50e76689881286830ba41db8b81008a1fac3f387e117be10cc36f80c50e3e0f743c781e106822d845dc81c90bea0abc5d043418fd61f9c5ef86e50e221e3c0f083410aa22d942fa85f316b60a3c146876f0f520df6209889e868307742aa42e9876e2e045dd84c70f1e07840ee8b6680c3011420c807f022221f40308dfd10261adc3bb40618222106403f804500c209de3f58dfd101e1dba030c11100c210cc6fe8419001a01fc022806110fa0b7c17183bf06fa13dc35b859b0ef90186088807f001a2e046d38dfd0b8e1de42bf8045002601841df808515410446240847100fe00343098597170204446d3881f1c06204a088c07f0832003408882770fe6205c2638bdf0dc61d7c1258d4a84ef1064006807f0c26044443e8b8104ea10dc22586e10d3614dc2c787950fce131c1418b968223206c410881501bb2f7c2c788ec81631704220834108d1020e1228c6a80ff003420c807f0fde1d3c0418dfd11e61dba041c74f081e1fcc3f38c870b1e32cc3b787310206317c35886650f5101fe00684191702004c025807f0206317c6fe82a701061d7c3ae87570e8e09d40ee8dff0b1e091c1468cba8107011c5168a27051a131c050407f8026012c5c080450902005c238809100fe165c0418dbb0f021df43bb8047098e163c52d4083890211c42cb8b810ebe1cf43ae8757010a37fc2c78aaa80ff004c0258b810c0601fc39e875d010a37fc556407f80fe011c13b407f8efa011c2638a5c801b106402280170026003403f80a30122020c2e8847b03cd020e303848108e2165c041875f0eae1cf42c780851561020e24084710b2e004c02586070496020c6438777008e163c52f40a38c0e201a041c01300960b7c40b87cb11fa1e040818a9714520b9c401407f801a1064222807f0ede02b43f086d10fe6321c3a7407f8206317c3d4828d0c0e0a9c581400d8832011400687eb101e1dbc6fe87f304ea1704115858f0fcd00361ce80dd008a0d5c20c83b9080a366436f80c519d614ac68e86eb0d261b8434d843506820bf4006807f0b8209d42eb807f0b1e01ec740878b0f6a1b1c3bb407f8026012c3e58002801b0b7c16c8481080a366436f80c51a3a020c03f82fd06823a04675852b0dd61a4c37184350882171c3008a0d175e17ec6b685b705d20a2c0fd8b750222098405182b7001a091c12580b081bb01141ce8419002e004c06e83b91b661b8434d87f5100637f430087730122021455447f58b8209d421b87f481bb10641ce84050f92037422786eb02921a4c3c587850d930a8c2d381e91b6103763e48df91a020f1c06e86c88feb175c2c787fa873b0e743fe87c90f310e763fa83570772004c1ce47f5808e1d623a5c58f0f9d1b1e1528d0688331b1c3eb84190e96171c30182e3078e10c422287d7008a11e423880131012384403087f5010a1f1c5568bed09a9202617183c70862111426387c317da1f1c3fac013015a38423a5c7df0f9e163c21d85c1008219fc2ea84f709fa1eac3e344198d8e011420c852b0f9e1f4c5ef86df0dc6304c358874b0f221dac6fe82a70fbe184c6208e710f4910663a580450fae1f4c3e78bdf0dc61a8c37287110dbe031420c87c30d62120423888050ed637f43ef86130b2e31042c780410f4a387c5e144198816131c17e84188f930b7c17180770fe9093616f82e104991b1e36387c90fa5093620883b504991f2630380130e9631cc3e1804b008e1f243e383b314b11f26022860718e61f0c17e874b0f921dac403cd9d1b551f2606680a71c551b1e40382df05c21d2c5e886c70dc600fc02386b10f86134c19c83e90f9e32dc3ef8c4100821f243d24807878e10dc21a87df0f8e11ec3648d011bf2037606e8cd08d8f1d2c00b801317a21b8c62483490f4a094467480b503d2024436347f787fa2ff23e5c75f008e1fca3d9caf3158e2b923c8c0cd1ce51dd614e8da28eab0b7c17188510e86381c3a842cf9806302a022c8070eaa01143e5824b0f221dd46fe81031022317c3d9859f059d1e463aa80450f96092c3c88e3110211e463aa80450f96201c30185c70e5a051413987911afa1fda3d5c0770f55201e4558dfd0eaa01143e588090812204421b8d910dc21a6c29b858f100d22ae40487750eaa011433a87ca8da30ecc68042cf8b22201a022ce09102201143d9859f0eaa092466d880684f309e459040458da22024127827b008a0a6445582ce8da30a6436848ab83c61e4244fc0b51c2d011602281010ee9225e21383f88a67135c24884ff183a371a298c53108ca14ca423c0a71799142628885088d4b13746de4625812a2a7220ccc5519450f5e04a8a16817f02a412480bf189611320f3c1491a92106408383d7108e052402086250d4a11140f3884519ee183464f83b3154d079e0208291088a091405681e7193e183429c8cb707d2315c48588fd11fd079e22283e30c062fb4483804711fa2fac0f389188d4b028441b8c9f1b76238a312c041088a02b4312883711ca1a9455288e28c4b010412380af03ba38921ebc8470292223c1eb88230c4a350444e46258ec61d8432243d7904610644238149020e223c124840f0b3e2bc4222804103ba180c2e38c6d07ae295220cc149108e)) (q (ReplayFast.packedGroup 6 0x31f220cc4090d99104e01282ee880b125c69943d395be0f4c2a6854f16310f4e56e854b15b50f3e46a858f11b90ede45d858f11690e762a38e3e85d30a9c2a3808f06da38fc2f6861c852b0e7440f427197762efc2a58bc0849b0fa439341f18b3e02a436741eb84e21f9a0ebc0770a41060621a83d307ba32b42254045812a2d9a006c00d03ae398c0c081eb001a075c0f8860901ce011400b80130122021414e8a9e830307ac20e81d7049a12040fd800d08fa005c3048ae7052a0a2c12b8acd15ee09fc0c0429598ee0032126c1d70e8200320ebc1eb001a011412682e903ae206c3ae860510420f3c66141d7808a0edc0f5840705d203340068a630dbe1b843718c130d361ac4202880503ae34ec4fd860507c210543af82950b1e1d5a202ca63079f1b7c6098790876f093417481eb015a1ff43ac800d008a181440f83b70982369c04287910c9618c41e787b7073a18421e7ce0f05be0b8c04d806b0f32387c1bf43b7849a07ac3ac80450f220934174800d0c0a207c3ac81eb0c961afc32486b10c8e2fec2078045073a16cc1ee8e81082a0f3c409439d8b1e204a174c24d03d6003402282e903d6039c022801700260e7420e8091010a2a3a1cec24d03d6207c07380450902005c2388013012202142cb8e5910250ba617487590f22192451e8c8b0d6216245f087b685d3033453186df182623dc6d0828b0de6322c3a3424d801a093430582e886fb1d5c2c7875e86a720542c7882085d312042388597020e29845c08255127d09c62c787f2849b382400641f185261d043db41eb83d609c4006839d0ec61cf400b801303e21f2413f8773049a1de47258352849b174439e82df090211c4009824d0ede012c3bb859705ce011c2c78a4c83d709c400681eb04f604046c54271801a0ba4082800d05d21204238877d0eee09c43c085970b1e0df43b78b81098e182c5e4437d820e32fc1be4271801a09c4174c00d05d210141db873c880b09fc3b143b785d21de43be8407001a0edc64587810b8210dc22586e10d361d8c0f68127080a0cf42ea440589ee13f40d380770ee50ede1748779001a005c00983538eca167c1248352873b38243c043539c121e045bf833d8b1e1dda174c00d020209de14f811184aa09ec744400d867a0d4c0068419008a044413b80e7076e033414782e90eba0e362078cb085d303341478c4503ba02b413a859d0ebe2a943a8427782220d4c006827708220ba462f8cbf18ce0df63b9877d08fa120423887810b2e147c3bb858f1cfd0ba60068277082204441a9841905be0b84081877d0e7a077412582e908ae0ccc19a816d02d62d52174cbed17ca1dcc3be847d090211c43c085970a3e38143bb427782220cf41a98419090211c440d877903ba02d44098dfd054a207c309859718fe39c42c781bb16dd044619e8353001a1064022827705be0b8404280ed0c92304c35886890222028440d859f048e1e2c20888210eba180c2e3840f17d2295401f85890b720ce2088c08501da304c34480cd051e311405681dd04ea19e431b806b022109de19e8353001a106400b801304ee02843b287b7020632fc3a381dd0f62092c714838c84ef0cf41a9800d0832167c12382e90efa206c0818cbf1002104c21e827710290ba620c800d06a60cf414682470d66077434686b118920ba41be8dfd073a207a1bec2470822040c6d58cbf1bf6040c23e84711bfa17bc2f8851f15d62b5457e868485d30b7c170877908221cf461c82e906910cf61a9841906fa0cf21a0c1dd048e0aea19ec407089e1b7c609833d149623dc3a3433d880e113c3758693067a092c2028341071b005c009838c880b09d421b86911286394219ec7470f160cf21c6c7651bfa1efa1bec38d083201141be84070832113c36f8c130496292c1c68353080a104e3be8dfd104110161c684070832113c3728711080a1e040ee85c70b8614ac3b18e190aad101605a84070832113c3758693088a0d4c1508c7f1bfa184c73881dd0376071c15d82bd04b22cf21c6c41906a610dc13a85c1198608ac370858f0d36176440a84f70eaa092c4a14353808a1064202840706a6113c370869b0eae10cc1c6837d901e0cf21a9c3531a9a0df21a9c419080a19d42228109080a1064006837d080e113c370869b08261dcc21a835288270b7c17187c9095238b21a9c3530f020e343bb4405801a09341be881308321d641258405051e1de4538881f04ea10ec1c687350d260af40ed8e470f311016006824d06fa204c20c875904960edc538881f04ea10ec15b8c9707190ede20c87590496011400b80130ef20424048808504a22a221bec00d08320df412687b71a1e0eda13bc27707190ede16f82e3073a207c25487fd073a207c0568dfd0ef10e762cf878b0d1a1ac411b881286fb106400b8013080e0d043a3844f0dbe1b84609869b14961d946fe87bf086e0e343da4341880e113c36f86e30dd6304c624869311ee1e2c662833d8e7a37f43af42e9807e0cf213bc23b046d044616f82e30f7e1ec46bd878480ff07840f340618ef202b43fe400d80fe003403081110fde206c40a8cdf1001044603f800d00c20edc20c811110fa2e0402285c705d214ac13b82df098e2eac1ce837d1b320b9c37186b10b860d043da437d802e004c6dc8bdf0b861b8c3d886b10683167c1238c6285d3) (ReplayFast.packedGroup 6 0x50c0b84285850a35f2157cb87055e2de21cec3a519a503f615380fd001a19e207ec2a7073a023c1fb80fc8bfb17f435485fe8eab1c9c2858c748ea30a9c0ec474f8bfa17ec1fb8d048e8f151c0068a1e8d2f0a34456464d852202bc5fc4139827210bc54644cb848a1934662413b8276079412887cd0e26132c26781f9090a05fc34b473d8af2115c2bb47258b862fc4354c5c70c251956207804719290c2e15280b50b4e0ebc32a8a8d0f7603f4214842f061604e422883f88cab0a9405a85a7075e115c229813917e210bc4ae88968c87190c35445a387ba195211ec5a304791c8e591819714d51bee2a88b0e8de7169c33e46d1880e1b1a27ac17f09e90b2e1658af28a6b133c70e853510191ade1d0800c8a8714340bf81a284fb0ddc0d340f98d6e26a407c89a504fa23242a1896d19861b7c60988f7128a0a64127890d083a108235bc27d1192150c704896c84fb21d413e896d0ff61fe436889a70d6e09d432289a88da309f44b686d1128a1fec3fc86b704ea26a429b890c8da3092c07c89a5080e0a34363c44f0e461aca13ec7fb0ff20a6a07cc0f912da09f44d482750d6d14a6081845e81f314a408288c881ef03e407b81dd036e2b82294c90d0a8625b413f81070a8625b41f2c60b0a5109f643a83e5020a322c46489450c22162413e88e087cb25b42a183e511911ade2a188c910ea1adc4d286c7135232d44d3824b14c61b360ee8c9a8d8f150c46486b7134a21d43488d4d12891ade2a188c9054e040c6308945051a2bcc141890c8d4f029c0ee8a368a8721d42a188f3134d150e12580a7190e292c4d48649189219d44d28c9f18d6262a209c54308251a5e34181d28d0b0b84171839900191a0e29e800d0a6919e604580d28c6f360c52c461783b6025c3a9424d849a1172158c7b3158a0ac412c8ac28c1331242d94395872a03fa2f7c0b517e9178632d85c914a9173e58a80c2862f10343518c49180a0c5a2bac54b1bd11506247802305d5119e56c8a2b013229a2213c0510bdd0c460068d84860f17342e78a1f1b0d0b26257820a85632b14571423f970e08fc5b84269822a045c0e9423f84d22d0210cc2191acd088e06687dc842f0a345c34211839a2cda106c7bd0a49055e1258247106d04de61d87030df636fc26440cb81961322004c00913b6085c09b815683ef152473e415782ae083400489db04aa05944f689e30012276c10d822282af055c0fb420d82ae277c4f2800913b608444f182b10e49055e00489db043627cc00489db02ae056c4f141578012276c0af85b113d9002600489e302ae059c00489e3041a0c4408d81370339068624684af0991055e0d0815713be00240b489e28343055c4ef8467137227b40d0830d060e27ac4de8093047e270c21383ef13ea15d466a83be834327b44dc801d0a82196436a848d02ae277c188842707de06844f884ad0992152c4f78197137a08fc2ff41a182ae277c233800913c610a41f881a1139a0b2408481b901fd06860ab89df137200742a086510c3617820abc9eb1372055c04b89c282af26e40ed8609034227b40ab8561061a119c1c983be82af26e40ed86090342055c4f646099372182404c89bc8c1326e404b89c308ce18244f686170c6e19c62b08d788c6f27b44dc8157803a1504328861b0012278c4f88de702ae2772304c01d0a82025c4e186590daa194430d848d1bbe27c40e6810d13b90686188811b060e18240d0461786ae0ddc20289e888cf27ac23389f48c130c3418989e906ea34c22f0c1bb036627c46f389dc88cf115c4e643c38cba194c09243118012278c188814f13ba05a44f6846713720f0c24a801d135e2f3a233c3110012059c4f1401f8626007a230c9af02490f0e4f98009042a278a188c9df0622002410689e28623279400489e304aa010415689e713ea0c442fa89f0862311844f6848d13ca00244f182550082047c32c861f13ea153c6c082510622119c1e1431193ca0c441e1c27502910c4620589f5136e109c1e185d10bd2079c2f08845123e028449180a917be333c36f831103e117862b689ea88cf17442f0861713dd11864f289f50012278c23089dd02da09544dc8041003a0ab44f385f513e2379c32e86530a811186004815713c500264e6800913be11844f282b10236037c0ce82f0801311844f2800913ba06c41e48467027607ea233c60913cd118607089cc860f0c3418989e90fb627aa111c5b113e507de4ef89bd013226e2004c009044627841e4821f03f500260fb86510c3600246148131096200ac4f881cf138508fe0498099138606dc4ef41f7860e07da004c0090cba194c11f8307892e12444f489ef05f218544de423f8012197432981f7979e00844de813781be2732004c9e7044a0024338865103ee339409b89ed08c22f3c012801d13d236d44dc41f7800200a45e781251372125c4f68db513d100264f382251852279c1128467047e27840fb8009026108fe1f7824307e204bc11f83068c13095c4f04605975e2efc1b08a808bdf137c6f38c1f02f517b62c786a68baf01ec63f45b98d062f3a2dbc5651af1007e00f869683a310340e84469887611a2202c025080916ce2078d2a883f10d43fb4413892e104a060c5d10181019e033841e8b3730fc0064587997200322bfc1ed112114de1428586895310246a844698802))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec011801b061a2e6c1b085410d3a18b4049806f153a014433c4167948e29ec00d830d165e059c5cd81f19722087c021844503e22e5c0928651184e024c54e85b7035a2e746f08b4083e315bc0218445093235bc5a08093077a2a741c981f082cf2cbc1b084048037059c00d8b5914f6025417dcd0d15390bae5ce83870a610a06597849700462f3a0f9c09916b1059e00d8b590ff229ea013cc2305d5006e140801b008611145c883b91a1a012c0f781f302ce009c020815716f1032e0dd8a9c803729ec140801b173615bc5c8401b8a92010c2228b910ae615945ce801b070e0ee200dc4d7172e12b4523801b171630ac5978d190ad6194200dc4ad090e0c4c065801a857f39e410d8c4f01c9087e028804f043d0a06021844507822e4210fc679153908461b08b91064e2e2a0f8c1b3173a109c59b418d838e2a720bcc2111739056e5238079012e050602c8a9c804f087c01380b702820c2459b803d02d605745cb8b2f19ca19743298d0a829f3274414402d896a00b409a40438086056c0a783970086033c0a78a490a760a9c65582e907d20fdc1f9874f001a30cc043817903d2343c1348b790eb238742bb857b0a22128c1dc8e6b067205540e94179996a32ac29d88610fa224c44c2824903d238744be857709ee0a020a7c043029e056e0818af6829f056c02180b1819e0ba2021c043029e02c40fe86268163189c29c8c7315ee02c40bc872d051e03340568d47109905e615c8887015a257c47e896a816314e429d8a09140a31cc0bc81e9155e0634058824b16f102c61218a09140a31cc29c817903d207c415b868d0d621a2c34d818d001a14ec66380b1143216642d285a1057e1cf428487e6857f130471040b1848614e40068c730b7e38745cb873d09ee08545cf8d31171616ac05888cf0b2203e2058cafb016107c61458e3d051a32642cc88ad0b22229a0c6ca09140a31cc29c8179001a1cec41287b7198e167c41a8591105d05e641388a1116607c4457414f8fea010c0bc82fb0e8202b40a7417990621d0415f88a880ff05ac5234043808605e4313807f06420eec1fc818d048a1f221fcc0a703ba31321ddc04302f20c84313807f15ee23842c48be51c8a184449543218c4e01fc57b82b917ca0c840ee80ad10f10c8672282b310990ae6056885a80ff23842c4807f06422f9415c80a104960a342cf87be85730c842e385e711c212842c481dd16b20eec39385fb0b320a2c39082b88777078447843218ba21dac3b48d9503cd01fe2e888271066077403f8b5885f702b443b42c1836a2cda15fc24904aa2de20bcce0900872bdc0bc8043020e20c446d8639057e1cc43588b91077a103c3ba81e30cfa151c1218b590b3231bc5ce4179808605e457b42bf8a4a0b045cd4179820e05e215ec0ad135908d619789aa82f302b443b815b0de6053e0a7894682b70ef45c8414f8526092415f40b1918a0b9c46c404395ee02c40bc804311be20cc0a7828d0142092c1288b78829f092c15b868b0d3611dc46b40438c4e281c19080430516053c41a828d03ba22b45ac8b910b4e39c40d784530a56151c11f88d304962de415e82350d120fe406282fb0e3d053e27e8b9b0a4a07740f08b5880870c8420a883503ba2d641258b79029e059c0ad8169166e291c5978b9700861182190c627140e20ac46781dd16b21764145828d114a169c738852b0a8e06ec0da81af07762a7459b8b41047e104422c824b16f20af411a868f06421c445cb8555098613e410545d9919e0ae4345869b08ee03e20bcc0ad02f11056428878f0e6905e60bc8879031a0a3c1228b87054602820bcc28f02f221ec0ee8cf882f32e1c06686a703ba1934151884c8163189c5028a0902f222e43fb88b111762e6c21e85c11ace2e443958415018e035c058868714f622cc1ad83a91a622e2a20ac8b90fee2e6c5038c2f09420edc5cf4179815a05e21ddc3bb172105e63138a0712e6216c06685c1014e1fec14582931256169c738852b0a8e25ac02e8791010a202c5c8872b0c8e2a7420a845307761a040dd8789038e17640208091047e13dc02c81788ff7216c0538627170e302432486b118921fec629895e8ff725c42de896b010a2a740db81cf16b20a8c5ce892b0a9e30e23fcc099148d1fde45884fd11751fd60838af68c7323746b388ca85830b040a4462782122bda165c6271bc10b1643b80ad10610b0649184fd121d07c66b282fd03e218e215fc2c505960b0415f42c595d22de41628b76823b18841f0811c85970b2c5c347eb824e07bc0b945bb8b3e091c2dd47e7829208dc44c46839c3a133c34185fe89eb13d432d47dd89be00a4258813519b214b23edc2470da11f2e2cf824709e51f265f280a08f7f0adc390c72114ad14be258852e8aeb121c2ba47bd8386357a29ac2e10a690936301824c824b0074092454186c2150202dc07100b515fe12a857e850310ec14041f1881e07c23ddc11701150f5e50e8a67012e0f5a3dbc2470496209209dc2a102751ed604a8a208eb30a9c183453588e212043ac42418b4e02d415282410a691ece38185008f630b8417186b6860f0c1c63c47a98a8e21fa3c7c69305711de66bb88fb08991dbe14684ca8ebf110467e475d9a5a08723acc68305c63224006475796ba115c5af46a9874a31a2131c1e104c519e60d68b408287) (q (ReplayFast.packedGroup 6 0xa45238b5900360d5c1bb8b8b091e013c5cb8551183204dc4cc404f96b22e6c0278b9d0226127c25b805680b72d6415782d10081015e1b78377140e025c57b8a9d072600340948c310861015626e848f0ca2195c32c861b184e30ec30f81311bd60bbc2818229044e015402b843b0b820b0a027c3771716123c1ab8ba90dfe1c0430d86991bce266459b814d172d00a65238b59003600a4021804d86f22e42014ca4716b200a4021c09914f500a600d835716b22e6c5978491148e007468a86590c3e2ea45ce80431b1e2cbc523801d1a2a194430d81cd166e05bc0148255026201040e78216808701dc00dc0430036013c06a804d00b60574597405b972201340cb80d500f2016454e805f1cee2d042228a070ade05e40a08e6d077a2e5c2538db7171606d40128b37095e0f0c60b404d81aa01340cc8165172e052c59b84a5088a281c2ed80791682016402d8a9d0a92373c33086d7172205945cb84a51b8205445c58b9d09162f9c2ef83871ba1013606a804d1721000624684af03421bd437b861b0ca604d40008bce809b2cbc5ac84f700d611140b38e5d00f22d040268133173a157447883c10a4a129c186815a82cf111427b806b031e2d040998b9d0aba35e41e08a9d061a0c9c029815b9716354c17684050ca210cc5ef8c270dc205ec35784e106d104ce0998b97091a056c18683271bbe2e2c37b86531aa5056e0998b970a9e0ee4698838717162f9c5c48d52826715a451c40d5940e035409984a5172205060cb856f00b601e2099cb91148e2cbc06a819703b613dc222856f07820ef4736830d06020afc5a08133172e12340a0852b0b6e157c54e84a717160ce41fd81b5166e177c00f85551b5e36620a0ce6d032e050425085e5085636dc02c80788283065c50381410a4504ce0cb8a070266050661680d715ed03560a080d482a3157447841418332056c5ac40d59722291c5ac8b2f003a111406a8b97091a05041868bcf091a196436a809708c10506597848d16b20f042ae8b9d1a622e2c60c8ddf17b21bda06acb2f16b225245c58497088a15a41e0830d09ee01ac6e382ed080a19442198bdf0c36309c37080970d5e2a741b48415068a2e746f08de703e22d02027c01b0086013c0b3815d165e2e6c2228b911cee2d0424884dd02f22e5c0a0830d064e2e2c1908121173a196436a80d4828305e45cb83c10aca2e742568e77168205440f78b3700f2082c0a041798ae628e20b3c01b009e010c0b3844517222d645cd8dc11716123c2ed8b4102f20c3419881f3172e2a742a88d390bbe199c6138b37044219b46ef81df02c22e740e582ae82f30f041dc81651209059e5cd8b59165e013c021816717220c34248832706622e2c5cb812105da154432c861f0daa13242328cf509fd059e5c88b9b165e11141e083b9070e24142a48b1f0ac22e2c5ce812109ae1944369852f02b22cda027c01b009e059c5cd815f172e064473b80791682016426e8a9d028e0b2459b41678036013c021844502ce2e445ac8a4702f20c346c781f397362e5c2438b590aa2016403c8189168213740f98b37039a2e742bb8ddf095a0ef437a83870ad507ce25784c90daa19aa0bccb59148e363c2be83c082cf2e6c5c88b59148e363c2228a4700b219c403c8b9d03122d040b3854d0fb9059e0a68b36809f291c5cd801b00862cbc248804f16b2346432c86d502ce0c3404b8a9d03e62e5c2a88ddf034205e20f9cb911a320c3404b8a9d0ca2309c2228a05141225245c5840505da10d41ac8bdf0dbe19c45ce854d0a6607cc5a08de100aa345a0f9cd19012e2a74328861b1bce07c60df8b3682cf291c021801b009e11145c881671c9e0f020b3c043165e2e6c68c8b910ca21b4c22283c1077215242b082ea809f2e6c5978491148e11145c88d19009e194432c89490da61b545cb8e771682059c18680d5173a16dc54e86d90581059e5c8844507820ee42a48565070e2f9c5ce40d58a963772027cb8b1722111452384910242196436a804f07820c340358e7716820bb45ef86eb0c6a04843288c2703b6035459b81b31a722a7206ac6d9013d013e2a485730aca2e5c5ce83131bb9006e00d804f1716059c0278b8b0e1629ec52380d503e62cbc53d81f1148d03560278b8b003603540b3c327172103565cd804f171629ec00d870b148e07cc5978a47061a010c2228b91064a2e5c0498a9d0b6e2e742a58dc4809f006c06a830d009e0fe453d8b5902ce2e6c5c88331172e122c021844504222d040288095153a10545ce8de10cce08846ef421186620c8c252811309d22c6c0c5852707561574006804902c217845ff8b790b5203940ab82f082cf0c34108848f0a8230ec01380950e062e440288a9d02ce2d021fcc04f02ba03520c6cb9d031a2d02027c0d514f6006c1868043088a2cbc24b804f17360fe45ac8b9106622e5c24486590daa0254230cddf153a2e7420ac55d1af10fe653d801b01aa013c5cd821f165e010c2228b910ade0c8c1de82bf16820c845ce84df1b9204821ddcc3d15390c862db81b5153a2cdc36c865102410afe0c381af0ece2bba013c023004d013e011830d0422150461d869d0e0618b40378051009e2d0454e8b9102cf0cc40e38b970aea2e7206aca7b01aa1fe45ac40d5940e059c1908193094a2e442b78523057e03546164321948e) (ReplayFast.packedGroup 6 0x2fb444940f7808a03646d583eb019e040c07b404581b22fb409b80450252259c45c816902c625e20b4c0d9007504a602281370251052e04a8aa8808b036409b83b3150e038c5f68c5707d203641398283008a0102007c08514b22aa40078dca808b14e42cd80450296076c29d857b0bee2abc70e40459126011c5408a59001e372c55481e9008904de081813701b20a0c0c78a3082c70bf4220840f014e021447e88470b0216bc20d403b8a8e00ea0adc3db0c42131c2d1868c828310ec0a040d981b2072a09bc103197e082a094c273050605e206cc445041a0364094828303dd0366094860704e605bc141860303ce05a4071845701b2056c0a88283041a208a094c16f041a180c09b803f04e608440ee824b02520f6c34686b118920d240b180a507c208dc28788a684230774125812907b61a34624834902c60534456420d820604dc105830d05060b4a105c20b0026012a105c04b001e0044017805a800b103c12584770b221ccc1f0800483e7151c69e839883e3021445041cf839e218a0f7ccf71045073e12480a0839709ec72041a1813229f209bc27b026e39020ccc59f1995064664b83da831b163c07c413781c204da0a8c1dd019a313414782b3014a3114287884e826f05bc09b828304e605440b4c1dd02be033c54682d3106e055c0b44151831a033c546816f05060b4c0ab84c702a106360b781370c0e0a0c13981dd031a32fc169814b163a092c0a8418d85061744292818d145e063e02382d2831b13f4060889482df181c14188450c0e0a0c139816f020605e6396889c82df04dc303816f019e2a3405082450506215448f416f826e174430382831c5d056e1a5839d041a138c0ad8c2c82d30a342cf82b482cf0f6c5e9868a82bf0304411415d87c622720adc3ed18d1054e141814882a307740238a25145a05a4511414d814a143a0a5c0a71899051e2ad8684828310f407c41378506079a09ac2b9104d04ce21d8a508253103c12580a70b9d01e62a3800d022e01e2086c861049224c2075ca7901d62d5a07fc1170386366a075c0951535035e283872681ab14643aa40cb87ee03aa03fc5c71af900d618683c0806300c401a402189020b8c3a3802080f30714183405b9ae213b202bcd7101fd0156522801a809b16140fd403b8d520f9c6cf402d812200ec01b80908053309c5d1402185c21ada00fc30d05e9006e06b8430800f00b400d805500360d5c003802900420574523815f172e06d400f8b3680432cbc016800700360d5c02b8a4700b62d040268a7b0042013c3148c1b179e12340b58b9680df013c6ad812080af2e44597802d00360d5c1ba8379171629ec24b805b1682013c6ad8dc6805b001c0148b9b005a015c5cb401f803e2e2a02bc1b5166e12bc0d78b4109ba082c065402d800e00a40168057166d016e00381af0051015e5cd815f165e06bc5a081bb153a1b643288d1900fd00b601481b5000d00a6003801b06ae00a4016815d148e016c5cb806f166e007c02b406f800e051c016405b800e057c016cb2f0052006c1ab805b172e12340168b41009a29ec02fc04f1ab6370a02dcb2f0052001c00d802d16822e740b58153148e2cdc2138de714f619741bd865302422e2a016c00700522cbc00d8357001629ec10f802100de18a40168057971601561ba8b90805b306c64040299736001c0168b97005201540ae8a4680ab00a45ce801b06ae15d437f861b00aa043459b4055828e001a014cb9d00360d5c2ba86ff184e186c003802916821be454e81b317462cda027c021184100a600d83570aea1c0460d8b2f024a291c11086ff0c36152c0148b370342376c18682fa805b001c0af8007173601fc5978491173a001c0278b41005a007424881b30775013e2488029005b20ec59b40298352001e5c8802d000e1294014811300360de453d83751716008c1ab804f173a05945cb8055168201440378629097a052c59b8dcf153a0e4c00681cf060d01560278b9d005a006c1bc8a7b00be2d62027c02d000e00a400d837914f60dd45c5802316b20d5c0218b410316058402d81c30c49010e02882cb00dd001e016801b06f229ec1ba8b8b000e18a460d8280800f001c5ce802d00360de453d83751716008c5ac8357012a01bc54e80510085001e016801b06f229ec1ba8b8b00462d641ab82810ca2195c30d862b012a01bc54e800700a22d040df8dd7166d010e0e38b40805b2e6c0278b97090e2d642a8802d0052006c1ab805714f601545ce814b166e12bc0218b4100bf071c31240559736006c0278b59172e15441ab84d7095a015202bcb9b172e0d5c02b848716b215441ab814b166e12bc0218b4102c206240e2805a80af2e6c5cb8b59173a12b426b855100ab15d438486fe809f00b40b280288087137469a866a805b2e445cd8b2f005a29ec0108b590922006c1ab8d150ca21964613861f0d4a02545d4818c805b2e6c5ac8b2f092200a400d835706ee2e2c012802d172e154468a84130cb2187c28285010876136433f8a50805b2cbc0128b9b16b212445028a090982056459b8d15080a104c328865907fe186c613861f17522e740218b411bd600b40b6800700aa2de2021c03f140a28240e38a9d00563764016813109660c6c34f86cf045a07145c340298052291c5ac8b9100360de40214029948e2d640218b911736))) (q (q (ReplayFast.packedGroup 6 0x223c619829f197a0fdc52081490f7a36442e082b10dc207ec34d8583042e163c565813281e3057c07881050081041e13a819108ed04160f38695042d03c60af81e70b82085c21d81070c16117c1698105045608e44118955106e110c05680cd0526167c41e83a501e220fa11cc15f0c16041c0078d8902be182c083822b08be0b4c0828239111e02b447283a502c6239a11cc15f03ce358410b415f8472093c020828d02be23aa11cc24f00821e5c3cc82390c8a052413a884302be23ac12282b70d161a6c13b415f9a9a057a11cc239124509de23b821684e718243464239849e01040ee884304960aec11c868d0c1223aa0afc89b049e057c020424f849e095615482f0849f210c3cb8799049e0a6c44d424f82a6358c4758299049e169c10b82551916052212ac7970f3231ec12a80e5184a2ffa11cc15f1a9a226a0afc8430f2e1e641478a4b18261a240af81490c8a08e4491425584861e5c3cc80ad121e01cc72d42359c1205220b3c04702ce36ca10bc217123a08d40208107020a182c169889908be210405680f9074a058c48a4235842e24740f3884104ea08d444c810305a6317c206876f11d108d610b891d03ce321c4204217846a0104178821704ee226211ac217113208d4145828d11d202d42d38716846b2104204867b10821e543c9823504e609d40a48cc7123e08e612586b2846b092c15b4217842e08d41478040846b10741138217842e08d40a482d5108108d62038c8b0e5223a210bc0410cea21020f1c1db03c62eda107c0770b5907e653a8bc083db2d8410b8b6283c7153c5de41cb869a0e020a1ce0904aa050c142827f020e399a0a1c1e3028609fc1428299052e08ec40e881f04aa07b41598127041e0a720a1c285052e0a0c0f1841d0286236413f8285052e1dfc0f682990f02049c10788cf04aa337c14e88c48287101c1428297083a09fc22786e117f60a643c0877f04aa01dc46c843303da049c1598279041e072c28d81f9090a329c0a141e3855e0a1414b827f05520a1c0f182350472232c27e85c117ee235211cc25504fe0a1414182af0b4e0a640f18e450ffa08e40f682b883c70aa41428297055e09fc1438283083a09ec21b84071b221b8434d8255053208e42d385c103c60ad427e85d50b1e1ddc15cc1271ba639843898c25041e07e4653804a856b33d407c42af855e0ace13f8285050e0a642d3807704aa09e4612851b009615fc26a81ed0972219a14ec23905390abe13f828500ee095414c823903c6150c6f8800d053b049c3898c431ba50a1e12a8e0c85070a1413f8282850b0a14083827f07c904de30c8099826e025c04c8a64850b0a14143829d12b6254c45480ad128e01dc2e0827909ee2fda14ec29d050e358c124859f01520f3c646429d850e222c4298831058a220c21d80770b1e170447b86470d361bf413c4287850e0a160808284850f355c142841d050e22b441a88d919e62f7a143c285083a355c6c886e30d623124143829d19ea229a14ecc391a3e0d22143c285083a33d4417428584aa0a74210428384aa399a140c7a1033109f621a843301f109ee19788cc81e303c4201426d8e8e17fa131cb4316e508f61ba827c808b0214022423b857a2372116ce330831083e2368475041d08ae0a9824f18b5048e0d381a3025a048a114c8970bfd089e1458110804311c40104221844a2cb210fcba504b22d1a10ec5a50b422f8c2e38153050a124c2f984f484170464089820a842f152c5b2413b83de08e409d421183f208f2107cc31101a13bc271819e821b343c08640d78c02035a0ccc249033108360a982628417054c10e41ef890614d20f4c3c71a85072e0a9875c831f10d43bc4179801e2b4a0b4c08f001a022a0a9c28702a5059e18b86e281e302bc1e280cd07fe0bf435582c30c920e24078415382d2059c0a94169839605a40078283108605e46a688ea82f3103c139876e82d305a40a9416f851a091c15b416999861bac34986e10d36072c23b878b0506353447441678396059c139826b05061704115858f1131059e0b3800f0506226a0b3c00f0506057e643884282bb0f1421d86ac82730a9c2a3808f06d903662a38c82801f05a40af827b0506010406c800f04e604e2094ca7702522daa09cc1e7088a05740818a6102720b4a0aec0ad10460574125816682bf0a0c13d80d904e631cc07082d303ce010409cc0c10272057c0b78898827304e41058157084621040c7883682df011c0024169801e03640b4827b050e0a0c0f48a6102de05e44af416f818205bc4c741e981b20a0c007845d07d6382c44a418f8b3e03da0bcc16f02f220f20b7c9731b7621ea0b4c27b050e05a4073800f088a09cc14181ef02de05e6643804082df25cc396887a82d3003c08182831129056e47b80a082a310343218c0a826f1ed450d412986c22d7a071c40d008e335a022c2fd0816110c057859f08361602007c27b1c820114007816904e6054409480d91b56040c06783eb1951003e143804504da09cc06c80e302d204a41d9800f019a0a3c6a381fd109d04a6141882281c714a418583b301422234442859f048e03da007c08501b22fb422f800f1552038c6c181b3035a06ec59c8b470fba2f02022c0451c8103de2c7843b046e08ec107404581ee01141398047081a092c0ad40f781ee09cc396828301b2) (ReplayFast.packedGroup 6 0x3652069c00d01a504a60068206820300342e440e9801a31d2070c00d1861031e0068bfe817300342424019801a0062039c0ad11a90186039800d1ae22f72025c5150081010e366844e804f038406f802386d6010200dc19f0081005e70d80408027040c07e400d801a008c00b80130b7a012c2388479004e1354021819100c2006c02381c914b9006e00b800d004616f400d81ea80c3006c1be4043801a008c00b80130b7a012c2388479004e135402184810036165c16f8bc914be2ed418987ef03ba01040f08b6e802f008c006801700c20eb40a34061802e11c400d847d00c2147a00bc0230b0e009c05c8017170102e6021801b004e008c2c3800f090211c42cb800d0f3a02e406387ef0fe613f40f582751731031e0118587004e006c05c82df018e205c41084c705ce04045d540c78086008c00782751726008c007848108e2006c2cb82df102a064410240b988e2008c006879d0086003c240801b0b2e200c0c688010fc2131c13a8b948087006c02181430fbd010e011800d018e010c03081430f8d0186011801b08fa11c42c381d70265010e1ab8027002e050c021401788e2006c23e851f0046003c00682df05c6005c3ec83a917de1e7434281bb038e05240b28e4c80871f3c3e182030fad009e074802380360034171814300c2008c01387df0f9e1f1c2c7841f0f861ae400d8143004e1f7c3e7858f00461f1c24084710b2e11f428f8613188e1f5a013c061008602e40f7802704d60cf2013c0610046010c05c81ef004e09ac3b940b98086018400d8143001a184c05c826b02721df205cc1430036184c23884810b2e03c405c81dd16dd02e607881430036184c238802308fa147c021818d09fa07745b540438046006c0a1847105be11f440180430a3e184c41081dd017203c60f08040817304a406f8ae08087006c01188030e72205c030800d05be0b641718017002607bc35c853d1bee1fcc3428e45083e0b9c2c68b0d161615b42b88b090dda2c1a013c06103ce101c22586e10d3602e2011c0f108fa11c400d81d10a4213dc1ab8077034a008c24084710036165c23c84d50286184c5e48a8500c2079c203844b0dc21a6c01387d7104211dc40a402785be2ed424584c70f86009c20281dd00a22ccc5b781831695008e238847909aa050c00d861300c2079c16f819102a6101c0e481eb172e2ec4541802308961124372871109f614ac02187b11692070c5d382ad0e961f7a0f3c01b086610dc40b419582a62e7a030c061032a07463d58040832b006c0a187d303a2206c0ee8295090211c42cb861316de018423e84790a42065c0c38195034a303c6d38bc883a303c4030c06103de1ff400d8295103e050c24084710b2e11f440d851f0c26311a0e4c01b098e07aa0c8c01b06a504065838457176103a600680c7875a30fa010c0cf0206064200dc1010c02171c1e382e30862031c6fe801b1c12010401081c900c100860e8800d0906151c01085c300f6298c36f8c1301d203b405787a483a3003400b80130ed61df43bb8bdf0dd61a4c0888a430ec9040600681010a260102080c101039b11ec0204101803637f40308e09001a005c00981cd0ed61df408086eb0d26044406c8764839b006c6fe8061080e09f42e3800d078e0b8c21880c70906151c0108ced00f60a2c4dd844a8037171c00682e308fa0f1c2418471001e14e430185e7039a148c2a38021049a33b400d81c304190736006848109060b8423887470d51072628e87aa834b003416f82e300ee35520d1c1530291050e0a180408323003c0724157851201020a4c1a3008104ce00682df05c60b1a082c0770081040613e844c81e300341d38c3e81870694020c1530081022e37586930f150106061808b0292040402080f119861bac34981050f1620da082cd4d0209022e10b80f117be1b9438880c3020a1cfc6fe85c70202010406786410b1217942f4860109ee21140ee85591b2616c429586d10516022c30e4101820a040465e8148820303c421b810502020a5c0618c33053e20dc1fb8a410f7a0ac40fd85cd0b0617fc10b81cd0b1e2afc2cf8221160104461468340820b03c40618407104604143948836820b030c4118105008203c420e829902210416078841d0e7e1d0c060828f0292105c2e38645107e21143688a4302ad030e061810500820a641788a00820b03c433a8133018604140e486eb0d2606440ee86c9113907260788bdf042d064612582ba82bf1b9c6c84133851e0a2c06180f1081204142d38133089e1bac37286930e2203c444e81dd0ec61d8415484450bfa092c295853f0a8a0f6c2aa827509ee052432d84ea82671b2406141059a9a030e082804103220a3408281910266010412280f10812030c3b087630d22052466386c71139030e12280a901e2102439786dd01860aec04b8c108267079c0828041032203c40af80cf05d232d4122828d056e0aec1468245015203c4204843f03a207743cf879b1232167c10b8a63078a10cc36f86cf165a072433b82ff05ae04cc11741e7820a01040c880f108121a346248cc48323041402080f1032219d44474191820a03c45ea86e31892064402082a718fe02946f941918f061e14045415f8d220522099c34704c104160828255046a03c411382d4820b09540788409020a085c5ef8d3f0dc623d40a4410581e2)) (q (ReplayFast.packedGroup 6 0x5244368001020e24f41398110820f1fa40c640dd820e022c45f80dd1181022e083808b1a9a24f442586f10dc21a6c23b893a8117022c436840f04ea1dba045c08b1985041e18a824b040222fc08381fd10aa228a083c3150402092c45f8107118508060818c5f04021a5449d42018042092c1008d610fca051c145827509950c56100886b1052163c0818b8317f6317c38d866510950c2e0a189610616264c4348315132e092c18b88bd0206317c49c8d6113210c5e0a18961062a265c6438868862b050c185899310d20c5445e8961015a262400788f313290c560a1830b132621a44b0824b0fc6028c0108147132a0a2c359868d189216cc41c8938861726444348bdf0dc6312418588bd0fc616cc15c89388617050c4b0830b04d6265a185c14312c20a3c22287e30292101c20e83bf0e5234bc49c4307814e35fc69d42ff8c061162041c0a901050bee03882f582fa067202bc0cf00ad0bc60e0801a810f05c40e0819c80d301c4043817d00d10bbe39b801885670acc43d42eb8226045c0ab42cb885e07b20a9c15305950b060a982c0856b054c15a40e582a6039214ec15305390a6e0a9829a80c3054c030401782a6005a120c15304810b8e0a98ac08047054c01142e182a61b6a006c153001908f60a9823c81d7054c075407f82a601fa130c15304c108fe0a9823e8563054c158424f82a6093a16fc1531c91069e0a981a68473054c11c419d82a6067216ec153171d030e0a980c28037054c00d42d982a62e3216bc15316ad0b4e0a98b9084db054c5bc40d1869e0342103c15315e901de0a985c700ee164c2ca820704d9034e08a803901a5035e29d80d703ca2aba09cc4cf02720b0a15fc153057d053e643814e81730fbc05c42bd82a60af2111c97d125e260442f822311690b461898b4883030604596407981d201e2167c2cf178e2f142a68b68859f2f2c5b5854b0aa22db2165c47308fe147c1604175827a37b40ba42c988121eba05cc3ed079202e2163c3f507e232941d042c381d217fa0e8c1a503a101e603c85f68583044c08b801a846b00fc11a42bf8c0636a215ec60d0bd50ae606781d6856f25ac04288b083e307c449642b589de138c00d42b3801e07d2157c1531b510aa62148031018d0a7e0388018811b0c24046839a807b0fc41f6803c81cb031c072429d8ae615a40d3429b80ce363400d420f851e1a5a0abc157041d00e608a803883d310a40f4429985ce0ffc2f6819f8d960b3c36586b50d8a0314173843906ca024c68e405b833e016a007c00f024e0a6201ec03d00310a66082822103ca069a14bcad91516025c5154287850e000a01cc05900720062070c0e10bfd0a5609080290ca10a2656c8a69012a2a2a039c07301f10a1e30b8753012629ca0f6c15301c9078e0f681e30aa22eda05cc4bf01710a162f183d88507054c5014061819e018407241f583ea01c40be820c83eb07d441980cf0eb6069415381d084ff054c57b41f58286218c13f888d050609d4066827f111a0a1405081f50686163c44241f58546169c13f888d0b82033412187170e2602940fa8cc0850b03346a34283851e218a13fc5c702a609fc2ca82170bd109fe3ad827f050600040c88e52850709fc29588050f5109fe704886302a6171c3ad827f0c06000420382850bd216244428bdf0dc61ac43328282850b09fc2e3875b044e03a444285ff0516180c000875b06e60a0e0c680a084ff054c3ad80d51b5109560a98254800f054c0034041982a010203ac075008108f611e8040840f081c020413b8276010203fc07f008109ee3f5804084f335d4020420d841a010213bc7230081035606a804084c3150c020425597e60102127c3670081090662e8040831b06340204239862a010211ace61008108be3e68040826704cc020422b8a1a0102113c50b0081064e0c98040831306240204197832e01020c5c18b0081060e0c18040830f061c0204185830a01020bfc17f008105f60be804080e301c40204127824e01020f2c1e50081088628b8040834f069c020421b8a36010210bc519008107862888040825b04b4020419d833a010203bc4930081015628e8040801b003402040018286085c46d80011306222420780410b8e0a2402a80770a3a23e42c482150412086c66681a70142076c11587ca80ab085c46d80010082033c2e3828910320ba4153818d01fa0ef4050822b141610c409381e100ce067400d850b00a9085e10b85891306088405080cd1362100416e86648443000402088190319085e00085c700820a242498216800322240a989b50082260c1108227014202a41158275024e2534344868d0cee1ac46248c6b0c26066461c8001165d08ae1468982844f26d4110898304ea38c446d82a5044e054c3098b868443260c12280a10442089e4c1828f044d08860a98983048a028413a8221044f353446d422181ce0424437421d82d2016a10bc0ad1355083e10780408247050c45c40298c3600a2006c00d02450226006808880eb003403a4207801a087207fc00d01fd035e00680d6840b00343dc405b801a016a02bc00d00ad07be006868283d700343ac41e7801a090206ac00d01a9075e00685ee83a3003466e41c9801a0c1a0d2c00d1ae1067e00687ba832300346a2418d801a14da0a4c00d0c89051e0068a6e8273003470e4133801a) (ReplayFast.packedGroup 6 0x3a195c4d3001d0c16266800e8607134400742c1865a003a157c32b001d0a86182800e83230c0c007400d8582003209dc2a10275048e0fa88d70246092c03f8c7b11bd01fe03f836f02660abc03f81f50212064436f8c130702041402a83c104aa0b7c678879119de0e8c1a0419197aa000203fc07f0c0607d41578675000101fe6508589055e01fc1e78191015a1ffa0c8c19101a90f3e2e3807f080e09f422586e30d6219945d680a0855f235c1e780a10246091c14682af000207d45ef8abd01521b7c37181db199e19dc358803f033230e40938d08879f1dec0c642af8ef604ca06ac0d5055d0f1e2a4830a84df09bc3d943b5876a003a1e2c5891ca50f0e09381a68783015466443af875e003a1ddce3b0e0a165466443b9814209240fa437586ea38ea1d4c54705fe188c126417f8752003a004c17f00110ad60608880853f09d4445428192b6222c1408cc4852b0c245a9403986162c5a004c29f0036139c272819d01be0ad406d800905f200e44e889d513920a544e5429f833a11fc15a81d5027a0a7a1dbcb111626153456c43b388661b0219cc339001d0ec61d8800e875b16f400743a7838606721cdccc906150a0e0048a0b04b20a0a1ccc1a71d0a0672024c049001d0d8e093836286030c04007438f8822003a095c2bf09ee394c2c4860309e60aec2cc868f0e4e1c44095438d98e2003a111c1c7037606720a1c14304450ade0a182b683e3050c0f84389828638521c0c1431a4d073e0a181ce826b050c09a410d828604321bec1430fed0de60a183b686ef050c3924373828634a20a2c14302890dbe0a187d486db050c3b4436b82861f42084c14302110da60a1874886cf050c49a436582861e8a1a9c14312d50d360a188b08693050c4954347828625ba1a2c1430f890d0e0a189748683050c4bc433d8286217219bc14311650cc60a1892c865f050c4bb43238286217a18ac143125d0c3e0a1897c8617050c30942e9828625ea14dc143130d09760a1898484a7050c4c04239828625ca108c14310b508060a1886483cf050c43041d1828621220e4c143116d06860a188a0831f050c45a4177828622ea0a7c143104d05260a1897e81bb050c49840d7866e003a045ce53057e180c25081c880ef0c3c56a405d9a06003a01dc2a5016a0794128812702ee08440f3400f80ee01740078cb50076017400780a3011621c42048bd50dbe1b8c33b86b11892035c4a0828d069206642dd803f025e130413d40d79a9a003e02e800f0eda01dc0a488c480ef003c11c405d80ba07d401d805d00ee0284123828d001e230c06787ed157a076c09382a705f6074203bc14300ba003c46180cf151a3384081808b00ee34342d382a50bfa14ac03d82e903760c2c1df818f16b6000c4c68105034101de0a185a700ba00ec00788c3019e2a3408182a50bfa14ac04581f519c201ec1748bd506160efc06e86df04a6267c06282ad0b8e0e3c1418c90801f003c02e8077133e00ec64381f480ef017400787ed0266003c02e81f50076022c02e800f1496304c36f8bdf1335003e0e6800f011600ec135800f0076022c33a8870801f003c22280e7007601dc0a7803b019a0a3c1c6887080ef14e407380d7057d017603b805d0116040c07e807700ba022c6a4803b0fe208043a6410785f60a6a02ec03b00ba0a343ed40778076017414680770fb6022a03bc03b020e077402e828d1052103c08887cb0d16162434d8e53118a11dc45f405d80760c54045805d020e228c06787a70a92077415382e910960c2c1df8409064609d44a080f100ee2d6c4fb893704b609744df432380ba0c5401d81071146152406782e9077e077407882d6862b017408388a30f4e004a083c03b03ba041c05782471c49041e083805d1095041e479803a80bb00ec02e810704ea07740a68c4c8473037401d41078076037402ec1071a9a01743b6818c80bb041c5f2808b080e171c2278a430b861b7c185852b00b9041e18a8239118a041c62f42398a92039c11c431590e200ec0458d4d0cea2312129c1bb038e2cec12c82d6847300ec43888c50b8a16720f4c27505a5041e08188c48077041c06782e9028600ec04581e912d210dc083825310b22f5436f80c5019e1f0418583bf054e184c0f58a0d141e0b4c5d283150b7e10ac12d80f10ebe08e44af43158bf617e4218852b07ee0cfc2eb838e83d3050c129810700760c5418585c7011621645ea86df018a033c3e0832312520a94670872500f614ac1c7833f03d210c2191c1430076022c42c832197aa182437143158162041a129c1430076022c083885904a62f443718c491a9a16cc4944253828600ec0458437086a25a4129895e820f050c08389690076022c67a8962820f050c457803b0116171c20387291252170c521852b100a0c2a01dc1430076257c08388af028a216201dc143020e22bc42c803b12d20c5449483210c210c5618a85470d520fd4287403b862a180c01d431582860c8c18a89688647180c03f43158286041c457885906161e44323869b0b82041409383210646175427b83148647050c21d89628643050c2c78962820f050c081896310b2317c49482491ac235244b4408b8116041c4ce431b820a015418bc127062b03c40d3408b8286022c4608965190e21b2045c14312ca041c4ce80e70115041e0a189650fd2)))) (q (q (ReplayFast.packedGroup 6 0x9a400a801f060a038200ac015022a02e40e9817d03b209a40938009034a031c18f80fb01a6049c0d38e3b18d2024401b80e90451069606380fb05ed034e17b8328802b045405c801503b102e608a8127018e03ec00480b9034a041438240b9824e056408b80c701f636d417b870501720abc06941a981d200c400c40d383c603ec06980e9055217c461a41a5818e049c0d3819d0016070c1434183833a06fc1434115824e0bec08a813d0031038607480e081f7128c24e81e2818f03ec19280c7076a00041ba818308ae069407883d2834b03c40938375034a03ec192832702e5014e0dc8052834b06d4178418386ea03ec06383b500020c94193812701e20b3c0c1801a82d303c40ce40b7816e3482049ca93146a024c53640cb84ee28c40498a8e818f049c063816902fa045c07d8325064e3a0c00c40c782d206bc0d681ab035206140be811701f60c9c02b818b085e031c06585fe831704240f64183838205ca0b4c0f1024e05620a3ca83155a024c52e40fb81e2049c11e82f281a71e340fc800081a303c409b40b3865a0002046c31907a20c72034c055061501961da8000802b023c00a404d816200560788061009a01941f880cf00d2037c0a380d303a614ec23f801506aa34940a9406980c2019e093819c80c3045c026806700ca0fdc1fa83f107d601a4102404d80ca02cc05a83f100c2046400c804d01a101860308065016606cc046801881e72e9412b8b7480c30234067806101f603cc01381a500c903ce067806101f6040c03283f707ea0fc41f5808d03ca0814175830a80c301940798061022e0ac2089c2d705b2153c16e406597ba31fc0c581df17ba037c63f8065030631fc0d682071342030c2ee830a80cb077c5ee80df134231fc0fa806502d2044c08b80c282d305a463f406580ca081e089816880cb06b4047816906160bac1de80cf02ae089c1418065086107d65ee818318fd077e63f81690367046408b823f0366096412b8b3e8367046408b8263047d062e0f28183804e05a20bdc2f7071d04e622b89f8801b11ac237821b001904c629c800080eb01d417a4053838a006a028c37319c60c52027c2cf0aee000201cc3bd003900ae13f849909360a4a00ec01d162d00a6319809e803b00ac564820704b200e456c8af9003a06e4589401d824e2ad400e8b05005604843288ac9005206c455d4039807200040278b0f0a9e2c4c0158ac9040e0964628404f809e049c01581db033a006c01c8ab5003a2c1424b8025040e041402885d10b71014624c830b170a36b414d404f807207740004039824e2ad400e8b0500562b242a481e50036048432886d300722c3c58b855b1626137c256852c8073049c01581e50036159c58b401d824e00ac00e803900360dec0ce4039803a041401c86690c5600741ab8127156a00ac564804f14d100e600e802b1592081c01c837b14d201440bd84df04b204c4589403980a62c4200ec0390056049c55a8b1f1456007409c801b162212445e78651184e014e0158ac9040e37ac0298259151606dc57c413980722c7c515802b159204e40cb8a6901262a2c0d98abb084e06ec58941398056049c09c40398056049c01c8159803604e617c819c8073049c0158139018638ec093802b161e079400084c702ae07d401c4155854200c4007413983ca065c5888001161e152c589802b1592081c0dc825915f104c60dc8af8805700ac0aa8139000207941448467038e04c20aac0f100562ad4534820715b20a2423383a7044606fc57c861516262aec15686510ca612c430d866f1bca077c576854f180d04e6015818303162b642338b1102ca1bea098c18b02ca078a015c1310016062401581170012071c0e183b703c604e40004131835a00ae0c28a8b15b20a5c0c4800b156a2c4468886510ca6186c3378155157600ac6ed8dcf02622c4c587816d15da08940e28af882ab081c0aa815915da1bec109429f8656000214dc38f08b50a4e59185d31649078e0f18579000107f60fe80008523181c1da838c84830eec1994235875e0e320f9c30102fe07ca0fac38f075e116a0e6c1cd051604ac00041cf8a8e03520adc53d000105260e68000803f041400f40fd8d1a312405d40a186020cca03fc1e50001004e180839e800301fc15380010b4e01fc05a87168003004c05080fd03ea000412280a90591048e0078e13066903f603f810301fa01fc08c8117054e0ac2009c07f06de004c1c0807f019e095408281030292000432082bd0b120b941208cf5053502361a7806880ff048c03f808d0002073c14d8cc30dbe304c0ad808d00fe073c185823501b20d0211ac123019a0234000807f039e0a6c21b830703e9073e091808d000219d40fa408d8246073c04680a1052207d41dc838a839f01fc14d808d0142048c0e7829303ea167c60486490d6208dc0a441cf839e023603f82350536048c046834103ea1e443238bfb17060522046c235088a0e241a583a5046a01fc14d85c1011a0dbc14d8075073a13dc5fb8148846b07d4091823517d1060621a8180833f0ffc0cf41e7853e079a09dc251027501060208018857b0ff41d9404b80960af2186c30d077d0bde18682f685e70c34179400f8676003a199c333001d0cd619a800e87470e8c007432d8756003a192c325001d0c9e193800e86530ca4007431f863e) (q (ReplayFast.packedGroup 6 0x12c41a4045800200440a48005021202641628045009620ac41a86e904ea1bac349822f02de2092025c149051e105c15a80b31b661b7c6098bd701da01ec13581490236215a022c001000a0b140a782110dd21b7c60988f7045e0742008c0fb000b000422280a3000a004409a80cb05a609d405184450022052441a80ad056500460228011010a00140e580cb008e296402a8aa88023000400280a300220d340a480cb03d2233a008c0050096103c00880cb08b1004602280a300220e3a025c001000a028c0a481cb01960b4c1798e3904ea2362022c001000a028c0988045118e072c06588d105e638e2022c001008a04c422280ad039636ec1a940458002028c0988445105a02b44394005814604c4222804500c20014056882c800b01140258065014604c402380670292234c00288d080cf111405680618002011402580a3026221cc4638149190e268a022c00100960194051804500c220ac0238149119e001407c4061808a01940518061029220d414c882e80c307f403280450146052403088ad0532229a030c065008e012c0228083048a02a462481510d1a0b9c0a480a3129a2362022c06505fa012c042804509e21b0c32780ec808b00040328061008a07f4426406182c60192025c00100ca028c098804b069a0d4c0b182108097028c0988445009602b419b404b80ca028c02586bb029e1034008404b8002028c22286c30c9e012c3c8813480971af4351806505fa028c0a780e3031d005612d875e802300041a6818f08720b9c0cf83cb0b12012c1bc40078392000405683468003049c0728117000200dc0d780670002004405c8007020a039401b81af0786086c0bd8117034a03a400a814b02a90046000810501ca00dc0d783c304360bda000c16901ca001c05c81a5020a00541c281ad06fe086c0c382e10002088c0e280eb00c2172c043801108aa07fc0794061800e041405c816901ca0e140c3821b035a045c0d2838f0022019a000c0b9020a001c0b480e5070a086c0d6817d022e0694000838f0351000600a8007000203940828385030e044c0b480550b9604f40ec828b00c207746f14061800e01a408281690b9600540728385030e04f40b8824306fe0d2c02a803f0002018420680bb12b218fc19b8c030ca901860348001063601840a7808500e905a60728105002a001c0b48037070a061c0c1817282d304140038223035e0a1a0a5c3c90e8d03960828168817301a408280070296042407282e106fe049c0d582231a6e06bc05c41ab806e049c08281b9038a06720a5c00106360f1a072c03700d20414003810905c20dfa03ac015000e131c550406780ea006200ac0f1002a019c0728007046a041402a863681cb019c00a8007020a008c31b802f01ca023607a810880cf0054003810515022d9c003814a802b0414033808d000e04140f2837f002a071c143408d800e04140f2837f05ca06ac27b8001098200fc160808d0d461c3c2a9852b00290796000831b035612640828023000e06940748425069e0d2c17081e5035211541e341e5820a0c6c003828701ea0f1c22a802c800301fc082800081eb03d402641e3835e00da0d5c1050785001e0828006800306ac000401f8a92007a0f0c5491af100d62a4803483bf15241de40398a9200e20e9c5491b59072e1488000838315241cc41b78a920e6a01dc03b0001012e025800082a715240a941a3853a0002051c0a30001064e13d8000827704ec000418b83de00020abc54906ed051e2a48e42825b0e5c000411b9c6e000208acab3000103fe2a48b8481a315241b840cb8c0e000204cc571000102562b680008127158c00040798ab60002037c53b0001017e0f08000806307ac15381b2802300440748030801b00442e54007800e003406380f10046098402f845708a2095416f821b01d20aa202fc007075e003407882610046015402f8d3708a601e40d1821b00dd01e600383af001a03c41d280551a6e114c02f802300f2069c0b2812d022a013c0e284bb062101e600383af001a03c402a805f04c2008c10d8093085e01e2049c3af04aa114c037c0e90229015601785ca801b049c02a80d1044603c4106800d01fd01560038021074a031c22b845104aa0b7c00b8429043608ac02a80911b4a00b202ac00708ae0152030c88104ea0cf202ac0f107ad001e093806f000e0ec4030805506162ae2037c0690211018608d805500d204240374055800e0e8c063805502ae324c0c582a700c101be00383b1018e0d5c202830b161901a6153804c80bf27044e3809513f9001e00381cb061a0d2c2e58309005e274a003c0c703960c341a5838309ee001c02f806901960f5a034c1cb00be001c00b830d072601a40d982ee80d306dc09383a680bf072c063830d069601a41c1400783960c3408480cf009a03d400385f10bea0b32003c109009a03d406381cb061a0d2c1c1805509ee00041ab8007013204dc0c981870126017c2608d4f028e286c51d806f149d051e02381e680bf0d5c0a381c1098a017c53f83131435072e0f281aa83832d141688a3a835b10941bf41ab84420f0a0d2c1050456072a08ac0310b9503ee084801c81a72cc459c8aa908c62d1a05cc21f000d00de0788014803f0eec1cc4015822a02e40e9801504d205f40ec812702e600bc00c4015824e002406380fb0172) (ReplayFast.packedGroup 6 0x2d4084801d1486045205ac5c7016a033c0608ce1054a03240e3811f0505007e0068044800b09c40024001800a000400f411f80020784002411d8002384a08dcde3000900d6000803500090456002800103bd00e600280010071044e00082f282230004120410f83a60012083c00102450416000810681ff001400081c081f306dc00240f78fb60012075c0050002054a074c001056d0396088800481c7000416240e180020502068c6210009032e000837d000903260008394818b000413c40c182ae001205ec219000902ee35980048173080c00240b3800238ea054c001028e0012051c9430009027e002800101fd026e087800481330474002409781a2001204ac005000207da049c663000902364288004810f00140008dd4810b359c002408383ba001203fc54b000901f627e800480f3000443b407580020d4a039c00101f101c6000834c80df00043b8406780022132032c00106910186000834680bf00041a240578aaa001202ac4c7000901461e38004809f000411c404b80020842022c00110f5010e000882a8077155c00240218ab20012008c001119d0036002824b001a07740088103019e0084026806b05161acc346868f189218c46f98d97013d00460028001001a07740088be50b3a233a008c005000207742ce88a4801b0004006803b128e004433a88a480770014207824b0066042401d86d100860a2c0788251055500ee002800103ba167446540338002001465781de801b0074006810900220004002810919c20a940ab824b081e00cc4d683c70086071c10f4033800a00040848157054a02d406785c7072a09444ff4011800200144a3824b0da20a2c026400d800200140ee801112961eb4045824b081e0032008c001000a103c125801d03ba040c35088cf17b60036145812a800b00ec0308005006600342c48641031d00160198011081200146c886df1826018416a80cd0f22170414589c500f601f402280510686056c03f8ce6808b00342c48033000a10dc00884091b221b8434d85d5087e0a140ae848f09b60d641374005800a00ec0848033001a162403080450dd21b7c00e8c130292094c20f80b300e901160008061029208e201dc033001a16243208011006600342c4806117aa1b8c3588be102760c52019c061000a001c6a68033007e00342c480610022001406480dc80670184002830f0002018400283470292097401980dd021a00342c4801117c21c6433b859f033602a414f8193025e0664118825701ed00ce03080050076001a006c061000a0034003812700c20014006830f06d6052412e80111a9a037408686ef0b3e011c23482a7053e0b94033805f09550036093800d0292012c0328011008e0184204804508961b8c62486a30066090c05e83d500fe1c72019c0010022011c030806e801b049c03980050096013c00e81090066003402a807900e20a9c02b407980fe069c03c875080ab0154025407380c2013c03f8b67024e2f0c59884950cbe047a027c0010292012c032801100fe00cc0238061008a013c09381a302e2090c037c44702ce02a41a482e70629013e0008005009637440ad806f009600440198149008e0184204804508961b8c62486a3009e13041ea8c52809f00442048061008a112c375863500d6026c03d807f009e002c0ea406f80960524008807f0066011c0308045012602642e5806f00e605c4121863c80e701fc0b0818902e901be03f8095078500ce01985ca80cb0044025804700c210240a4804508961bac31a81150236001403d809b00d60234165404b802210240308149008a112c370869b00ca020c03f806f054e09a40258367010a00dc2e0829f0baa049c27b8072809701fc037804b010502160a4806106ce163c18a408380ca004420480610292011422586df18260014084801d0166020c09681a10f220cc2041c00502120074059806500c2020c03d811b03e1020e0088065081201840a4804508961b7c6098083019a2712041c0050212007404c8061045e068203ac061002205dc3c882e880cb01a403240738956019e037807f00120b0c07480e10b9a062c0c8813e80cb004420480610292011422586df182623dc008840900c20524022844b0dc61ac40bb8c41031d01860a48065002201840398067008e0a7c03f836280e70004030801104960014039823b04fa08b4467814d095101ce6a6806180020194008824b081e00140398075009a0a2c04189ad1366256c1408cc5025e18ec5fd823300c1020e000801104960194207827d0c7a112c05f80470dbe1b84375894b12ae03145fd8693053e12a41e682bb07be0b9404b8cfb01ae02cc4a8407580020044002823b04fa02fc11688ac80e70004008824b000a31ec03a810900e6030434888a680eb00441258c7b081e0014026828b04ea057c265895280cb00441258005007e02ec0328c490d1a01d40418c7b0f16254a041c001002200fc1258065000a01a411d40758002004401f824b00ca00140338d4d0475019e008824b017631243468067009a0a2c642406780020044002806518f601ca032c001002209f431e4061853e064a008c011054e0134008404b854e09a415c4045800210dc21a8238802305240028109008a00440f3827e80230004022812d0022053c108891703a10046022801102920014084827f04ea))) (q (q (ReplayFast.packedGroup 6 0x1a1c317870d007600fc0d8809d1a362ce201dc1db01ae13040d8803b17462ce2037c001005e0454033c05116cd001e0338006803f007c0034015802a083c003406d81ee001a006c181001901ae3db800680cb181400640638176001a030c24f0019017e051800680bb03b40034059815a003202ac673000d014e1b0800c809f01b4006404b85ce0032023c359001901161ad800c80870d7c0064039886a003201bc24b000d00c61228006805f020c003402d851e001a015c28d000d008e1ae800c8027005441a400b8576001a001c01511b10006000817f01e202c402880070106042457040018002000c05880fb01be0a6a001c0070006002c0418b670002008c00981b90099008e04780028017000c000800b0026017407a82e08017000c2fa804c8007000407d838f0602000c08380010091000e003800101f60e3c18080830006010c005833502d60c14181816513f2008c0ce8101181a0062005c00301f6000408e80428007000400e8109071e0c04083801d000204241c780030142011418b400382d6059418180fe800302c400a800b000220d400380470006020c078824b023605b45a8400b81620ea407d4001824e00ac059801d0002037c06140018002078c0154001800e00ac0418001051e2d6c02980368003128c0ac800b000100ae003801d010603c45ae802b005a037c0ce402d800e020c016828f16b500b6003800d0106002c539835f164e009408582db074e048454a8651010202ac3398c130dbe1134056402b81e2007406f81a6802b001c13a8007002a020c0788178802b005400640078056039c0168039005e0afc003402f806200bc0154039806200ac01c802f883a11140174039805a00ac0738039000e012c016802b01ce085c00386031ca600e4078802701aa164c094404b8a8e0932018c04b005a00c42e3802b080e00e4521872903a1012e006802d0062111402584071b321b7c609802b083a00e418080cd0b162714145807b009e03e402a805909de0d4202cc1170b8e151c2ca82c280ab0824158404f805a00ac018841d0072162c14585c7042e089c02a82b10232013a02ac117009f151c161404b807203640168031080e00ac394802d00720d940e740318056039c01c80070c060eb2016c00d005602b4006802d0056111400a842d06cd00b6006802b146600e402880d880570034015802d029e001c21a801502ee00c405f81a0805b02c401c402b801a00ac0a7804b071e00b405c809b078a05da015c0391a92040c630802b001a013c10080b90645013e006804701260c54124859f01a1012e0068039029e012c72982ff0b1205fc04d802c8097053c0bb80cb0b822fdc0164039809601a401c81770196063c2e08bf6807300345198038809700e46a4800d007204cc1b6814506d100e60348033821200e2018c36d0319004601a8010801f003c0638338805f00d400e402d801a05140c7402b82fe0a6a006c02b001a00b40278d49001a00ac016804f016a0034032800d00960c84030402b801a012c016804f00e200bc030810917aa007436f81150b8e304c521802a805f003402f802d0266013a006c00d005b01cc34a802d006600c40178070806331840398d6100c900be018804b0132039c308806504a2049c0178b2b080a03145bd402f805a00c40258099005d00ce016803300aa012c124806518c201c406681f301d227143238bfb00b10156025824900ca318403880a70486103c02f8055008e1e1c03a8a4319d210ac2178089058d00ce016804b081e00cc124806518c201c4053806300aa011c3c380d900e9018e016804b006609240328c6100e2169c1c7845902fe01d407786c500b32e0c0394033805a00c40258099071e36ac22c802f82fe00ba018c58f00e500be03880cd0b82012c0748075138a191c324864b0d361ac435f807301c2163c11b85d50b6a0f7403f8390805b018467a8072805723dc03240158ba20054016802b00a209d4136402b805a092c2e88051005604340f4803301c500b6015830f0802163c03e85c1152100ae2e0802d002a1744028843d00fa113436f86e10d36183c2ea8e45087a01f42e8801d1646275c49980c7013e38040158b0d06b6043c53582ed012a2ae2016c02d087a1134370869b002a174403e85c1010a17542c48051019e082c0eb802e805b10f422686e10d3601f42e885c1011a0de42ea40158ba200b410a8051002a163c2e8802d061e101c05e803104a2050a00ac5c1087a01f40ca85d50e561ccc529844d002900c61288051005f02c401882a7022a11bc0fd80f2802b304c12880dd002a23dc0e4401581620a9c08a832f174a283400a402d8106090c13a8e27011900a62518087006d0086594817f071e00840318dab012206fc0e3802f166a2db451f8de70cba194c0928b69064a04845af402180f6006c0ce84f700d600b401080290e2900b61c7817f033a01bc063805913fa130419c83f31b5600b2037c059005e36ac048406781062b3c5a68457169d01162518097010e0172021c38f02fe0c04088401186020452006c00d0022007e14680f680230044006808300f20a345be4011803e00340418247008a004403780430116103c0e64045801a3524022827301c9007e0068247015e020c712400d801a007c064806717ca01e2064c00d00ce007c22280c18b8e) (ReplayFast.packedGroup 4 0x14ac0068bad00d50016000800300d21cec0e74003801e039c084800100b2003c53186df18260154052805d00f600bc01685c7003e007401a8011022a1b8435780390a8e290c1d08745024e0cfc078806100822b540de804905290006000811301e2002401780050002000c02587568013000c00e80c7005e000402580f115ad000e0348005088a01640014005800200d401780f100cd00060028001020603c400b80eb04390006000803f005e002401b8013002a03f400540138012001401b802f01e21c1a007c44500b100060788000801300142228059002500060938005071e03ac00482fb0046003c054801b0002040c02d40018032049c0048005071e008c00780a90036069c0108001020a0bec075802f002a01dc0e181bd0be200f406d4019800a0e3c0118021005e006405b8139139d008e1508019824e0bec07580188043049c002838f08b21174017802101be04da002c051004a008c0378001024e0454014811d036a0012014c11503c6047400281bb01a50096014802380020454037812716620b4c5088a0d03b62ebc01184f7032e061c5408b47009e010c022826704ca1a1c090870d0ca2348c02b402380020454037812716622ebc01282d3142228340ed8bbf00ca014c0238023030a2d1c09086510c36309c10f826704ca)) (q (ReplayFast.packedGroup 3 0x8247294005800600bc0bc8005000e097c00180010c0603540e28b3c800b000400180050366022a002c0030c060002001c003000a2f543758693007200bc0348109006e018c02f825701e22b440ff8ace800b0024026800b000a0164454400580560012005c0c100010026151828b000a016415388a8800b000c017803100161a3462480031aae34aa001c001000a000c034860310620024006806d10490036151800100d2000c2e3880d001a151c416400d800200143018069070e00ca004c00100d2000c39d802b031a2092002c0050002000c034882d0e7600240998830801300042e38a550b12000c034873b01aa) (ReplayFast.packedGroup 0 0x78802f0002046408b802705c500060008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25248 : (runProg 6 (evenMask 217) (s25248,get4 s25248 0) p25248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h60 h64 h74 h78 h84 h87 h90 h110 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u78 (R u74 Z491 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4636,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1338 90),Z6562,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u60 (R u43 Z2245 43) 60),(R u127 Z3292 127)⟩,⟨⟨(R u8 Z305 8),(R Z5040 u76 76),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u78 Z1561 78),(R (R Z7026 u40 40) u64 64),(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u113 Z2518 113),Z3591⟩,⟨⟨(R u78 Z806 78),(R Z5474 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1815 107),(R Z7375 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2757 u22 22),Z3813⟩,⟨⟨(R Z1093 u93 93),(R Z5777 u106 106),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1993 u110 110),(R Z7765 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u113 Z2924 113),Z4248⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1361,(R Z6747 u64 64),Z1361,Z1361⟩,(R u45 Z2311 45),Z3335⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z5248,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u87 Z1615 87),(R Z7158 u40 40),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2553 113),Z3653⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5497 u22 22) u106 106),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1869,(R Z7393 u16 16),Z1869,Z1869⟩,Z2782,Z3862⟩,⟨⟨Z1144,Z5819,Z1144,Z1144⟩,⟨(R Z2048 u111 111),(R Z7803 u40 40),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 (R u107 Z3037 107) 127),(R Z4356 u22 22)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R (R Z4960 u22 22) u76 76) u106 106),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1412,(R Z6833 u40 40),Z1412,Z1412⟩,(R u45 (R u43 Z2393 43) 45),Z3437⟩,⟨⟨(R Z589 u10 10),Z5280,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1658,(R Z7320 u16 16),Z1658,Z1658⟩,Z2628,Z3686⟩,⟨⟨(R u84 Z970 84),Z5678,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u45 Z1892 45),(R Z7604 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2829 87),(R (R Z4063 u22 22) u76 76)⟩,⟨⟨(R u87 Z1187 87),(R Z6098 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2101 u72 72),(R (R Z7841 u40 40) u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u45 (R u29 Z3115 29) 45),Z4554⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5016 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u29 Z1472 29),(R Z6885 u16 16),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2490 49),Z3506⟩,⟨⟨(R u78 (R u74 Z709 74) 78),(R Z5444 u22 22),(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7342 u16 16) u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2700 49),Z3759⟩,⟨⟨(R u84 Z1029 84),Z5754,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1962,(R Z7673 u40 40),Z1962,Z1962⟩,Z2872,(R Z4194 u22 22)⟩,⟨⟨(R u87 (R u84 Z1228 84) 87),Z6406,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R u43 Z2224 43),Z3195,Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u74 Z1343 74) 90),(R Z6599 u64 64),(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,(R u43 Z2249 43),(R u127 Z3299 127)⟩,⟨⟨(R u87 Z342 87),(R Z5047 u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u78 Z1565 78),(R Z7058 u16 16),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u49 Z2524 49),Z3614⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z5479 u22 22),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u107 Z1828 107),(R Z7379 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2764,Z3823⟩,⟨⟨Z1127,Z5789,Z1127,Z1127⟩,⟨Z2012,Z7780,Z2012,Z2012⟩,Z2946,(R Z4330 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4928 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,(R Z6772 u16 16),Z1369,Z1369⟩,(R u109 Z2324 109),Z3375⟩,⟨⟨(R u43 Z522 43),Z5253,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1625,(R (R Z7162 u40 40) u64 64),Z1625,Z1625⟩,(R u113 Z2558 113),Z3660⟩,⟨⟨(R u84 Z922 84),Z5663,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1877,(R Z7433 u64 64),Z1877,Z1877⟩,Z2786,Z3868⟩,⟨⟨(R u87 Z1175 87),(R Z5826 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2080,(R Z7816 u64 64),Z2080,Z2080⟩,(R u107 Z3045 107),Z4480⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4992 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u60 Z1423 60),(R Z6857 u40 40),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R (R Z2457 u16 16) u40 40),Z3463⟩,⟨⟨(R u45 Z631 45),(R Z5286 u106 106),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1668,(R (R Z7326 u16 16) u40 40),Z1668,Z1668⟩,(R Z2651 u20 20),Z3710⟩,⟨⟨(R u84 Z1017 84),Z5683,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1913,(R Z7626 u64 64),Z1913,Z1913⟩,Z2840,(R Z4082 u76 76)⟩,⟨⟨(R u87 Z1191 87),(R Z6234 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7848 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3137 109),Z4562⟩⟩,⟨⟨⟨Z244,(R Z5022 u76 76),Z244,Z244⟩,⟨(R u29 Z1477 29),(R (R Z6926 u16 16) u40 40),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z3524⟩,⟨⟨(R Z746 u16 16),(R (R Z5448 u22 22) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1744,(R Z7353 u16 16),Z1744,Z1744⟩,(R u113 Z2714 113),Z3763⟩,⟨⟨(R u84 Z1033 84),Z5759,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1967 u40 40),(R Z7681 u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2878,Z4214⟩,⟨⟨(R u87 (R u84 Z1234 84) 87),Z6422,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,(R u107 Z2229 107),(R Z3209 u110 110),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u74 Z1347 74) 90),(R (R Z6671 u40 40) u64 64),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,(R u107 Z2273 107),Z3310⟩,⟨⟨(R Z348 u72 72),(R Z5212 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1578,(R Z7076 u40 40),Z1578,Z1578⟩,(R u49 Z2529 49),Z3618⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5484 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R (R Z7384 u16 16) u40 40),Z1847,Z1847⟩,Z2773,Z3829⟩,⟨⟨Z1133,(R Z5796 u106 106),Z1133,Z1133⟩,⟨(R Z2021 u40 40),(R (R Z7786 u40 40) u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u60 Z2960 60),(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4932 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1384,(R (R Z6778 u16 16) u64 64),Z1384,Z1384⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3395⟩,⟨⟨Z533,Z5269,Z533,Z533⟩,⟨Z1636,(R Z7172 u64 64),Z1636,Z1636⟩,(R u49 Z2588 49),Z3672⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z5667,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1882,(R (R Z7478 u40 40) u64 64),Z1882,Z1882⟩,(R (R Z2811 u23 23) u63 63),Z3876⟩,⟨⟨(R u87 Z1179 87),(R Z5853 u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2087,(R Z7826 u64 64),Z2087,Z2087⟩,(R u60 Z3067 60),Z4484⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4996 u76 76) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z6869 u40 40),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,Z2478,Z3488⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5292 u106 106),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1673,(R Z7333 u16 16),Z1673,Z1673⟩,(R u84 Z2670 84),Z3719⟩,⟨⟨(R u84 Z1021 84),Z5691,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u109 Z1930 109),(R Z7646 u40 40),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2853,(R Z4092 u76 76)⟩,⟨⟨(R u87 Z1195 87),(R Z6266 u16 16),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u43 Z2212 43),Z3158,Z4570⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z5027 u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1492 29),Z6973,(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u113 Z2509 113),Z3553⟩,⟨⟨Z750,(R Z5464 u22 22),Z750,Z750⟩,⟨Z1769,(R (R Z7361 u16 16) u64 64),Z1769,Z1769⟩,(R u113 Z2725 113),Z3769⟩,⟨⟨(R u84 Z1037 84),Z5764,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1975,(R Z7704 u64 64),Z1975,Z1975⟩,Z2883,Z4222⟩,⟨⟨Z1242,Z6438,Z1242,Z1242⟩,(R u107 Z2234 107),(R u127 Z3241 127),Z4614⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4694,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 Z1351 90),(R Z6725 u40 40),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u45 Z2306 45),Z3321⟩,⟨⟨(R u8 Z365 8),(R (R Z5216 u22 22) u106 106),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u127 Z1605 127),(R Z7131 u40 40),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 Z2549 113),Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5490 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1860 u40 40),(R Z7388 u16 16),(R Z1860 u40 40),(R Z1860 u40 40)⟩,Z2778,Z3858⟩,⟨⟨Z1140,(R Z5802 u106 106),Z1140,Z1140⟩,⟨(R Z2043 u111 111),Z7792,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2999,(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4956 u22 22) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,(R Z6812 u40 40),Z1407,Z1407⟩,(R u45 Z2334 45),Z3432⟩,⟨⟨(R (R Z559 u73 73) u76 76),Z5273,(R (R Z559 u73 73) u76 76),(R (R Z559 u73 73) u76 76)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2605 113),Z3680⟩,⟨⟨(R Z962 u23 23),Z5673,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1887,(R (R Z7556 u40 40) u64 64),Z1887,Z1887⟩,(R u127 Z2821 127),Z3966⟩,⟨⟨(R u87 Z1183 87),Z5978,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2097 u72 72),(R Z7834 u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u60 Z3076 60),Z4498⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5012 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1468 29),(R (R Z6873 u40 40) u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2482 u110 110) u111 111),Z3496⟩,⟨⟨(R u78 Z700 78),(R Z5301 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1678,(R (R Z7337 u16 16) u40 40),Z1678,Z1678⟩,(R u49 Z2686 49),Z3737⟩,⟨⟨(R u84 Z1025 84),Z5698,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1949,(R Z7659 u64 64),Z1949,Z1949⟩,(R (R Z2866 u40 40) u64 64),(R Z4104 u76 76)⟩,⟨⟨(R u87 Z1199 87),(R (R Z6291 u16 16) u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2217 43),(R Z3182 u64 64),Z4581⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z5032 u76 76),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u90 Z1556 90),(R Z7003 u40 40),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u113 Z2513 113),Z3575⟩,⟨⟨(R Z773 u111 111),(R Z5468 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R Z1782 u66 66) u106 106),(R (R Z7371 u16 16) u40 40),(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,Z2736,Z3795⟩,⟨⟨Z1042,Z5770,Z1042,Z1042⟩,⟨Z1985,(R Z7740 u64 64),Z1985,Z1985⟩,Z2889,Z4236⟩,⟨⟨(R u90 Z1284 90),(R Z6470 u40 40),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R (R u107 Z2241 107) u111 111),(R u127 (R Z3260 u111 111) 127),(R Z4626 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u74 Z1339 74) 90),(R Z6578 u40 40),(R u90 (R u74 Z1339 74) 90),(R u90 (R u74 Z1339 74) 90)⟩,(R u43 Z2246 43),(R u127 Z3293 127)⟩,⟨⟨(R u8 Z307 8),(R (R Z5042 u76 76) u106 106),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z7030 u64 64),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u113 Z2520 113),Z3601⟩,⟨⟨(R u78 Z807 78),(R (R Z5475 u22 22) u106 106),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1818 107),(R (R Z7376 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2759 u22 22),Z3816⟩,⟨⟨Z1122,Z5779,Z1122,Z1122⟩,⟨(R Z1994 u110 110),Z7766,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u113 Z2928 113),(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4922 u22 22) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1362,(R Z6767 u16 16),Z1362,Z1362⟩,(R u45 Z2312 45),Z3337⟩,⟨⟨(R u1 Z420 1),Z5249,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z7159 u40 40),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u113 Z2554 113),Z3654⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5499 u22 22),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1870,(R (R Z7394 u16 16) u64 64),Z1870,Z1870⟩,Z2783,Z3863⟩,⟨⟨Z1145,Z5821,Z1145,Z1145⟩,⟨Z2076,(R Z7805 u40 40),Z2076,Z2076⟩,(R u107 Z3041 107),Z4474⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4961 u22 22) u76 76),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1413,(R Z6842 u40 40),Z1413,Z1413⟩,(R u45 (R u43 Z2395 43) 45),Z3439⟩,⟨⟨(R Z590 u16 16),Z5281,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1660,(R Z7321 u16 16),Z1660,Z1660⟩,(R u60 Z2633 60),Z3688⟩,⟨⟨(R u84 Z971 84),Z5680,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u45 Z1898 45),(R Z7611 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u127 Z2830 127),(R (R Z4064 u22 22) u76 76)⟩,⟨⟨(R u87 Z1188 87),Z6118,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2102,(R (R Z7842 u40 40) u64 64),Z2102,Z2102⟩,(R u45 (R u29 Z3124 29) 45),Z4556⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5017 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1473 29),(R Z6895 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2491 49),Z3517⟩,⟨⟨(R u78 Z711 78),(R Z5445 u22 22),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7344 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2708 113),Z3760⟩,⟨⟨(R u84 Z1030 84),(R Z5755 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1964 u40 40),(R Z7674 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2874,(R Z4196 u22 22)⟩,⟨⟨(R u87 Z1229 87),Z6410,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u43 Z2225 43),Z3199,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4658,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z1344 90),(R Z6606 u40 40),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u60 (R u43 Z2250 43) 60),(R u127 Z3300 127)⟩,⟨⟨(R u87 Z343 87),(R Z5049 u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1572,(R (R Z7062 u16 16) u40 40),Z1572,Z1572⟩,(R u49 Z2525 49),Z3615⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5481 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z7380 u16 16),Z1833,Z1833⟩,Z2769,Z3825⟩,⟨⟨Z1128,(R Z5790 u106 106),Z1128,Z1128⟩,⟨(R Z2017 u40 40),(R Z7781 u64 64),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u60 Z2947 60),(R Z4331 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4929 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1371,(R (R Z6773 u16 16) u40 40),Z1371,Z1371⟩,(R u109 Z2325 109),Z3378⟩,⟨⟨(R u43 Z525 43),Z5254,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1626,Z7165,Z1626,Z1626⟩,Z2574,Z3665⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z5664,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1878,(R Z7447 u40 40),Z1878,Z1878⟩,Z2787,Z3873⟩,⟨⟨(R u87 Z1176 87),Z5828,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2081,(R Z7818 u40 40),Z2081,Z2081⟩,(R u60 Z3054 60),Z4481⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z4993 u76 76),(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R u60 Z1432 60),(R Z6863 u40 40),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R Z2458 u16 16) u64 64),Z3464⟩,⟨⟨(R u45 Z633 45),Z5287,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1670,(R Z7330 u16 16),Z1670,Z1670⟩,(R u84 Z2661 84),Z3712⟩,⟨⟨(R u84 Z1018 84),Z5685,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1918 109),(R Z7632 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2841,(R Z4084 u76 76)⟩,⟨⟨(R u87 Z1192 87),(R Z6238 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2176,(R Z7850 u64 64),Z2176,Z2176⟩,(R u109 Z3139 109),Z4564⟩⟩,⟨⟨⟨Z247,(R (R Z5023 u76 76) u106 106),Z247,Z247⟩,⟨(R u29 Z1489 29),(R (R Z6931 u16 16) u64 64),(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u113 Z2506 113),Z3525⟩,⟨⟨(R Z747 u16 16),(R Z5449 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R Z7354 u16 16),Z1754,Z1754⟩,(R u113 Z2718 113),Z3764⟩,⟨⟨(R u84 Z1034 84),Z5761,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1969 u40 40),(R Z7684 u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2879,Z4216⟩,⟨⟨(R u87 Z1236 87),(R Z6426 u40 40),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u107 Z2230 107),(R Z3210 u110 110),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4676 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1348 90),(R Z6697 u64 64),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z3316 u124 124)⟩,⟨⟨(R u8 Z354 8),(R Z5213 u22 22),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1584 29),(R Z7081 u64 64),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u49 Z2530 49),Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5486 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R (R Z7385 u16 16) u40 40),Z1853,Z1853⟩,Z2774,Z3830⟩,⟨⟨Z1134,Z5797,Z1134,Z1134⟩,⟨Z2032,Z7787,Z2032,Z2032⟩,(R u90 Z2979 90),(R (R Z4346 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4933 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1385,(R Z6787 u40 40),Z1385,Z1385⟩,(R u45 Z2330 45),Z3397⟩,⟨⟨(R u107 Z556 107),Z5270,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1646 u16 16),(R Z7298 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2590 49),Z3674⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5668,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1884,(R Z7488 u64 64),Z1884,Z1884⟩,(R (R Z2812 u23 23) u63 63),Z3878⟩,⟨⟨(R u87 Z1180 87),(R Z5855 u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2089,(R Z7829 u64 64),Z2089,Z2089⟩,(R (R u60 Z3073 60) u64 64),Z4488⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4997 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1444 84),(R Z6870 u40 40),(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2479,Z3489⟩,⟨⟨(R u109 Z659 109),Z5296,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1674,(R Z7334 u16 16),Z1674,Z1674⟩,(R u84 Z2673 84),Z3724⟩,⟨⟨(R u84 Z1022 84),(R Z5693 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 Z1931 109),Z7650,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2861 u40 40) u64 64),(R Z4094 u76 76)⟩,⟨⟨(R u87 Z1196 87),(R (R Z6270 u16 16) u40 40),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2213 43),Z3176,Z4572⟩⟩,⟨⟨⟨(R u78 Z282 78),(R Z5029 u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1519,(R Z6976 u40 40),Z1519,Z1519⟩,(R u113 Z2510 113),Z3555⟩,⟨⟨Z755,(R Z5465 u22 22),Z755,Z755⟩,⟨(R (R Z1779 u66 66) u106 106),(R Z7362 u16 16),(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,(R u113 Z2726 113),Z3774⟩,⟨⟨(R u84 Z1038 84),Z5766,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1979,(R Z7711 u64 64),Z1979,Z1979⟩,Z2885,Z4224⟩,⟨⟨(R u84 Z1245 84),Z6442,(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u107 Z2238 107),(R u127 Z3242 127),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u74 Z1353 74) 90),(R Z6730 u64 64),(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,(R u45 Z2308 45),Z3322⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5217 u22 22),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u87 Z1606 87),(R Z7139 u40 40),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2550 113),Z3639⟩,⟨⟨Z883,(R Z5492 u22 22),Z883,Z883⟩,⟨(R Z1862 u40 40),(R Z7389 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2779,Z3859⟩,⟨⟨Z1141,(R Z5803 u106 106),Z1141,Z1141⟩,⟨(R Z2044 u111 111),(R Z7793 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u60 (R u43 Z3002 43) 60),(R Z4353 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4957 u22 22) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1408,(R Z6817 u64 64),Z1408,Z1408⟩,(R u45 Z2335 45),Z3433⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5275,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7314 u16 16) u40 40),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2612 113),Z3682⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z5674 u106 106),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1888,(R Z7572 u40 40),Z1888,Z1888⟩,(R u127 (R u87 Z2822 87) 127),(R Z4054 u76 76)⟩,⟨⟨(R u87 Z1184 87),(R Z6006 u40 40),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2098 u72 72),(R (R Z7836 u40 40) u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R (R u60 Z3077 60) u64 64),Z4500⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5013 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1469 29),Z6876,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2483 u110 110) u111 111),Z3498⟩,⟨⟨(R u78 (R u74 Z702 74) 78),Z5303,(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7338 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2687 49),Z3739⟩,⟨⟨(R u84 Z1026 84),Z5700,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1950,(R Z7661 u40 40),Z1950,Z1950⟩,Z2868,(R Z4106 u76 76)⟩,⟨⟨Z1201,Z6298,Z1201,Z1201⟩,(R u43 Z2218 43),(R Z3184 u64 64),Z4582⟩⟩,⟨⟨⟨Z300,(R Z5034 u76 76),Z300,Z300⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z7008 u64 64),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u113 Z2515 113),Z3582⟩,⟨⟨(R Z774 u111 111),(R Z5469 u22 22),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1784,(R Z7372 u16 16),Z1784,Z1784⟩,Z2745,Z3799⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5772,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1988,(R Z7748 u40 40),Z1988,Z1988⟩,Z2891,Z4238⟩,⟨⟨(R (R Z1306 u73 73) u93 93),Z6481,(R (R Z1306 u73 73) u93 93),(R (R Z1306 u73 73) u93 93)⟩,Z2242,(R u127 (R Z3261 u111 111) 127),(R Z4628 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4650 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u74 Z1341 74) 90),(R Z6597 u64 64),(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,(R u43 Z2247 43),(R u127 Z3294 127)⟩,⟨⟨(R u8 Z309 8),(R (R Z5043 u76 76) u106 106),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1563 90),(R Z7036 u64 64),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u113 Z2521 113),Z3604⟩,⟨⟨Z813,(R Z5476 u22 22),Z813,Z813⟩,⟨(R u107 Z1819 107),(R (R Z7377 u16 16) u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2760 u22 22),Z3817⟩,⟨⟨Z1124,Z5781,Z1124,Z1124⟩,⟨(R Z1995 u110 110),(R Z7768 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u113 Z2937 113),(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4925 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1365,(R Z6769 u16 16),Z1365,Z1365⟩,(R u109 Z2322 109),Z3339⟩,⟨⟨Z512,Z5250,Z512,Z512⟩,⟨(R u127 Z1617 127),(R Z7160 u40 40),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2555 113),Z3656⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5501 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1875,(R (R Z7397 u16 16) u64 64),Z1875,Z1875⟩,Z2784,Z3864⟩,⟨⟨Z1146,(R Z5823 u106 106),Z1146,Z1146⟩,⟨Z2077,(R (R Z7807 u40 40) u64 64),Z2077,Z2077⟩,(R u127 (R u107 Z3042 107) 127),Z4476⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z4962 u22 22) u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1419,(R Z6850 u40 40),Z1419,Z1419⟩,Z2435,Z3460⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5283,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1661,(R Z7323 u16 16),Z1661,Z1661⟩,Z2640,Z3707⟩,⟨⟨(R u87 Z979 87),(R Z5681 u106 106),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u45 Z1899 45),(R Z7617 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u127 (R u87 Z2831 87) 127),(R Z4074 u76 76)⟩,⟨⟨(R u87 Z1189 87),(R Z6146 u40 40),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7845 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 (R u29 Z3125 29) 45),Z4558⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5019 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1474 29),(R Z6900 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2495 49),Z3519⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R Z5446 u22 22),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1731,(R Z7345 u16 16),Z1731,Z1731⟩,(R u113 Z2712 113),Z3761⟩,⟨⟨(R u84 Z1031 84),Z5756,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1965 u40 40),(R Z7675 u40 40),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2876,Z4206⟩,⟨⟨(R u87 Z1231 87),Z6414,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u107 Z2226 107),(R Z3207 u110 110),(R Z4598 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4660,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u74 Z1345 74) 90),(R (R Z6669 u40 40) u64 64),(R u90 (R u74 Z1345 74) 90),(R u90 (R u74 Z1345 74) 90)⟩,(R u43 Z2251 43),Z3304⟩,⟨⟨(R u87 Z345 87),(R Z5052 u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u29 Z1573 29),(R Z7064 u16 16),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u49 Z2526 49),Z3616⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5482 u22 22) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R Z7382 u16 16) u64 64),Z1837,Z1837⟩,Z2770,Z3826⟩,⟨⟨Z1129,Z5792,Z1129,Z1129⟩,⟨(R Z2018 u40 40),(R Z7782 u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u60 Z2949 60),(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4930 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1377,(R Z6774 u16 16),Z1377,Z1377⟩,(R u109 Z2326 109),Z3380⟩,⟨⟨(R u43 Z530 43),Z5256,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1627,(R Z7166 u64 64),Z1627,Z1627⟩,(R u49 Z2576 49),Z3668⟩,⟨⟨(R u90 Z927 90),Z5665,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1879,(R Z7455 u40 40),Z1879,Z1879⟩,(R (R Z2809 u23 23) u63 63),Z3874⟩,⟨⟨(R u87 Z1177 87),Z5830,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,(R Z7819 u40 40),Z2083,Z2083⟩,(R u60 Z3056 60),Z4482⟩⟩,⟨⟨⟨Z194,(R Z4994 u76 76),Z194,Z194⟩,⟨(R (R Z1434 u20 20) u26 26),Z6867,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5288,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1671,(R (R Z7331 u16 16) u64 64),Z1671,Z1671⟩,(R u84 Z2664 84),Z3713⟩,⟨⟨(R u84 Z1019 84),(R Z5687 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1924 109),(R Z7637 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2844,(R Z4086 u76 76)⟩,⟨⟨(R u87 Z1193 87),(R Z6242 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2177 u10 10),(R Z7851 u64 64),(R Z2177 u10 10),(R Z2177 u10 10)⟩,(R u127 (R u109 Z3143 109) 127),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z5024 u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 Z1490 29),(R Z6945 u64 64),(R u29 Z1490 29),(R u29 Z1490 29)⟩,(R u113 Z2507 113),Z3545⟩,⟨⟨(R Z748 u16 16),(R Z5450 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R (R Z7356 u16 16) u40 40),Z1755,Z1755⟩,(R u113 Z2719 113),Z3765⟩,⟨⟨(R u84 Z1035 84),(R Z5762 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1972,(R Z7686 u64 64),Z1972,Z1972⟩,Z2880,Z4218⟩,⟨⟨(R u84 Z1238 84),Z6430,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u107 Z2232 107),(R u127 Z3238 127),Z4606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4680 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u74 Z1349 74) 90),(R Z6698 u64 64),(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,(R u45 Z2299 45),Z3317⟩,⟨⟨(R u8 Z356 8),(R Z5214 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1603 87),(R Z7112 u40 40),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2531 49),Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5488 u22 22) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1858 u40 40),(R (R Z7386 u16 16) u40 40),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2775,Z3831⟩,⟨⟨Z1136,Z5798,Z1136,Z1136⟩,⟨Z2038,Z7789,Z2038,Z2038⟩,(R u90 Z2990 90),(R (R Z4348 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4935 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1389,(R Z6792 u64 64),Z1389,Z1389⟩,(R u45 Z2331 45),Z3399⟩,⟨⟨(R u107 Z557 107),(R Z5271 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1647 u64 64),(R (R Z7301 u16 16) u40 40),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u49 Z2591 49),Z3675⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5670,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1885,(R Z7511 u64 64),Z1885,Z1885⟩,(R u127 Z2815 127),Z3879⟩,⟨⟨(R u87 Z1181 87),Z5864,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2092,(R Z7832 u64 64),Z2092,Z2092⟩,(R (R u60 Z3074 60) u64 64),(R Z4492 u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4998 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z6871 u40 40),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,Z2480,Z3491⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R Z5298 u106 106),(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1675,(R Z7335 u16 16),Z1675,Z1675⟩,(R Z2675 u124 124),Z3733⟩,⟨⟨(R u84 Z1023 84),(R Z5694 u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1939,(R Z7651 u64 64),Z1939,Z1939⟩,(R (R Z2864 u40 40) u64 64),(R Z4096 u76 76)⟩,⟨⟨(R u87 Z1197 87),(R Z6282 u16 16),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u43 Z2214 43),(R Z3179 u64 64),Z4574⟩⟩,⟨⟨⟨Z283,(R (R Z5030 u76 76) u106 106),Z283,Z283⟩,⟨(R u29 Z1523 29),Z6980,(R u29 Z1523 29),(R u29 Z1523 29)⟩,(R u113 Z2511 113),Z3557⟩,⟨⟨Z758,(R Z5466 u22 22),Z758,Z758⟩,⟨(R Z1780 u66 66),(R (R Z7364 u16 16) u40 40),(R Z1780 u66 66),(R Z1780 u66 66)⟩,Z2731,Z3793⟩,⟨⟨(R u84 Z1040 84),(R Z5768 u106 106),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1981,(R (R Z7722 u40 40) u64 64),Z1981,Z1981⟩,Z2886,Z4228⟩,⟨⟨Z1254,(R Z6446 u64 64),Z1254,Z1254⟩,(R u107 Z2239 107),(R u127 Z3246 127),Z4622⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4702,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1355 90),(R Z6732 u16 16),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u45 Z2309 45),Z3323⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z5218 u22 22),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z7144 u64 64),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u113 Z2551 113),Z3641⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z5494 u22 22) u106 106),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R Z1863 u40 40),(R (R Z7391 u16 16) u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2780,Z3860⟩,⟨⟨Z1142,Z5809,Z1142,Z1142⟩,⟨(R Z2046 u111 111),(R Z7795 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u60 (R u43 Z3007 43) 60),(R Z4354 u22 22)⟩⟩,⟨⟨⟨Z139,(R (R Z4958 u22 22) u76 76),Z139,Z139⟩,⟨Z1409,(R Z6823 u40 40),Z1409,Z1409⟩,(R u45 Z2337 45),Z3434⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z5278,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7316 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2613 113),Z3683⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5675,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1889,(R Z7577 u64 64),Z1889,Z1889⟩,(R u87 Z2823 87),(R Z4056 u76 76)⟩,⟨⟨(R u87 Z1185 87),Z6050,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2099 u72 72),(R Z7837 u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R (R u60 Z3078 60) u64 64),Z4506⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5014 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1470 29),(R Z6877 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2484 u110 110) u111 111),Z3500⟩,⟨⟨(R u78 Z705 78),Z5305,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7339 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2688 49),Z3756⟩,⟨⟨(R u84 Z1027 84),Z5703,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1960,(R Z7667 u40 40),Z1960,Z1960⟩,Z2869,(R Z4108 u76 76)⟩,⟨⟨(R u8 Z1221 8),Z6350,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u43 Z2222 43),Z3186,Z4583⟩⟩,⟨⟨⟨(R u8 Z302 8),(R (R Z5036 u76 76) u106 106),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1558 90),(R Z7010 u40 40),(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u113 Z2516 113),Z3587⟩,⟨⟨(R Z775 u111 111),(R Z5471 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u43 Z1789 43),(R Z7373 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2748,Z3800⟩,⟨⟨(R u87 Z1071 87),(R Z5774 u106 106),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1990 u110 110),(R Z7755 u40 40),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2892,Z4240⟩,⟨⟨(R u90 Z1335 90),(R Z6490 u64 64),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u43 Z2243 43),(R u127 (R Z3262 u111 111) 127),Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4652 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1342 90),(R Z6598 u64 64),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u60 (R u43 Z2248 43) 60),(R u127 Z3298 127)⟩,⟨⟨(R u87 Z340 87),(R (R Z5045 u76 76) u106 106),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z7056 u16 16),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u49 Z2523 49),Z3613⟩,⟨⟨(R u78 Z819 78),(R Z5477 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1827 107),(R Z7378 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2762,Z3818⟩,⟨⟨Z1125,Z5784,Z1125,Z1125⟩,⟨Z1996,(R Z7775 u64 64),Z1996,Z1996⟩,Z2942,(R Z4329 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z4927 u76 76),Z88,Z88⟩,⟨Z1368,(R Z6771 u16 16),Z1368,Z1368⟩,(R u109 Z2323 109),Z3372⟩,⟨⟨(R u43 Z519 43),(R Z5252 u106 106),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z7161 u40 40),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u113 Z2556 113),Z3658⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5504 u22 22),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1876,(R Z7428 u40 40),Z1876,Z1876⟩,Z2785,Z3866⟩,⟨⟨Z1147,(R Z5824 u106 106),Z1147,Z1147⟩,⟨Z2078,(R Z7811 u64 64),Z2078,Z2078⟩,(R u127 (R u107 Z3044 107) 127),Z4478⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4964 u22 22) u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u60 Z1420 60),(R Z6855 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R Z2456 u40 40) u64 64),Z3462⟩,⟨⟨Z618,Z5285,Z618,Z618⟩,⟨Z1667,(R Z7324 u16 16),Z1667,Z1667⟩,(R u60 Z2645 60),Z3708⟩,⟨⟨(R u84 Z1016 84),Z5682,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u45 Z1904 45),(R (R Z7622 u40 40) u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u127 (R u87 Z2833 87) 127),(R Z4076 u76 76)⟩,⟨⟨(R u87 Z1190 87),(R Z6166 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7847 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u127 (R u109 Z3134 109) 127),Z4560⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5021 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1475 29),(R Z6920 u16 16),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2496 49),Z3521⟩,⟨⟨Z724,(R Z5447 u22 22),Z724,Z724⟩,⟨Z1742,(R (R Z7352 u16 16) u64 64),Z1742,Z1742⟩,(R u113 Z2713 113),Z3762⟩,⟨⟨(R u84 Z1032 84),Z5757,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1966 u40 40),(R (R Z7677 u40 40) u64 64),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2877,Z4208⟩,⟨⟨(R u87 (R u84 Z1232 84) 87),Z6418,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,(R u107 Z2228 107),(R Z3208 u110 110),(R Z4600 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4666,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1346 90),(R (R Z6670 u40 40) u64 64),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u60 (R u43 Z2252 43) 60),Z3306⟩,⟨⟨(R u87 Z346 87),(R Z5210 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u29 Z1575 29),(R (R Z7067 u16 16) u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u49 Z2528 49),Z3617⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5483 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,(R (R Z7383 u16 16) u40 40),Z1840,Z1840⟩,Z2771,Z3828⟩,⟨⟨Z1131,Z5794,Z1131,Z1131⟩,⟨(R Z2020 u40 40),(R Z7784 u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u60 Z2958 60),(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4931 u76 76) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1383,(R Z6775 u16 16),Z1383,Z1383⟩,(R u109 Z2327 109),Z3392⟩,⟨⟨(R u43 Z531 43),Z5268,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1630,(R Z7169 u64 64),Z1630,Z1630⟩,(R u49 Z2579 49),Z3670⟩,⟨⟨Z936,(R Z5666 u106 106),Z936,Z936⟩,⟨Z1880,(R Z7460 u64 64),Z1880,Z1880⟩,(R Z2810 u23 23),Z3875⟩,⟨⟨(R u87 Z1178 87),Z5848,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2086,(R (R Z7822 u40 40) u64 64),Z2086,Z2086⟩,(R u60 Z3061 60),Z4483⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4995 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1440 90),(R Z6868 u64 64),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3467⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5290,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1672,(R Z7332 u16 16),Z1672,Z1672⟩,(R u84 Z2667 84),Z3716⟩,⟨⟨(R u84 Z1020 84),Z5689,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u109 Z1925 109),(R Z7642 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2847,(R Z4088 u76 76)⟩,⟨⟨(R u87 Z1194 87),(R Z6246 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R Z2178 u10 10),(R u127 (R u109 Z3145 109) 127),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z5025 u76 76),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u29 Z1491 29),Z6971,(R u29 Z1491 29),(R u29 Z1491 29)⟩,(R u113 Z2508 113),Z3546⟩,⟨⟨(R Z749 u16 16),(R Z5452 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R Z7358 u16 16),Z1756,Z1756⟩,(R u113 Z2720 113),Z3767⟩,⟨⟨(R u84 Z1036 84),Z5763,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1973,(R Z7687 u64 64),Z1973,Z1973⟩,Z2882,Z4220⟩,⟨⟨(R u84 Z1240 84),Z6434,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u107 Z2233 107),(R u127 Z3239 127),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4688 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u74 Z1350 74) 90),(R Z6715 u16 16),(R u90 (R u74 Z1350 74) 90),(R u90 (R u74 Z1350 74) 90)⟩,(R u45 Z2301 45),Z3318⟩,⟨⟨(R u8 Z359 8),(R Z5215 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1604,(R Z7117 u64 64),Z1604,Z1604⟩,(R u49 Z2532 49),Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5489 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1859 u40 40),(R (R (R Z7387 u16 16) u40 40) u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2776,Z3854⟩,⟨⟨Z1137,Z5800,Z1137,Z1137⟩,⟨Z2041,(R Z7790 u64 64),Z2041,Z2041⟩,(R (R Z2993 u106 106) u124 124),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4954 u22 22) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1397,(R Z6800 u40 40),Z1397,Z1397⟩,(R u45 Z2332 45),Z3427⟩,⟨⟨(R u107 Z558 107),Z5272,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7303 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2602 113),Z3677⟩,⟨⟨(R Z960 u20 20),Z5672,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1886,(R Z7538 u64 64),Z1886,Z1886⟩,(R u127 Z2818 127),Z3881⟩,⟨⟨(R u87 Z1182 87),Z5903,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2096,(R Z7833 u40 40),Z2096,Z2096⟩,(R (R u60 Z3075 60) u64 64),Z4496⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5000 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1467 29),(R Z6872 u40 40),(R u29 Z1467 29),(R u29 Z1467 29)⟩,Z2481,Z3495⟩,⟨⟨(R u78 Z699 78),(R Z5299 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1677,(R Z7336 u16 16),Z1677,Z1677⟩,(R u49 Z2682 49),Z3735⟩,⟨⟨(R u84 Z1024 84),(R Z5696 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1943,(R Z7654 u40 40),Z1943,Z1943⟩,(R (R Z2865 u40 40) u64 64),(R (R Z4100 u76 76) u106 106)⟩,⟨⟨(R u87 Z1198 87),(R (R Z6289 u16 16) u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2216 43),(R Z3181 u64 64),Z4576⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5031 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z6981 u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u113 Z2512 113),Z3572⟩,⟨⟨(R Z772 u111 111),(R (R Z5467 u22 22) u106 106),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1781 u66 66) u106 106),(R (R Z7369 u16 16) u64 64),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,Z2734,Z3794⟩,⟨⟨(R u84 Z1041 84),Z5769,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1982,Z7733,Z1982,Z1982⟩,Z2888,(R Z4232 u106 106)⟩,⟨⟨(R Z1278 u26 26),(R Z6469 u40 40),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2240 107),(R u127 (R Z3258 u111 111) 127),Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4704,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z6742 u40 40),Z1360,Z1360⟩,(R u45 Z2310 45),Z3328⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z5220 u22 22),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u127 Z1608 127),(R Z7151 u64 64),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u113 Z2552 113),Z3652⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (R Z5495 u22 22) u106 106),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1866,(R Z7392 u16 16),Z1866,Z1866⟩,Z2781,Z3861⟩,⟨⟨Z1143,Z5812,Z1143,Z1143⟩,⟨(R Z2047 u111 111),(R Z7796 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u60 (R u43 Z3009 43) 60),(R Z4355 u22 22)⟩⟩,⟨⟨⟨Z141,(R (R Z4959 u22 22) u76 76),Z141,Z141⟩,⟨Z1411,(R Z6828 u64 64),Z1411,Z1411⟩,(R u45 (R u43 Z2383 43) 45),Z3436⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z5279 u106 106),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1657,(R Z7318 u16 16),Z1657,Z1657⟩,Z2626,Z3684⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z5676,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1890,(R Z7587 u64 64),Z1890,Z1890⟩,(R u127 (R u87 Z2828 87) 127),(R (R Z4062 u22 22) u76 76)⟩,⟨⟨(R u87 Z1186 87),Z6053,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2100 u72 72),(R (R Z7839 u40 40) u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z3105,Z4508⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5015 u76 76) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1471 29),(R Z6883 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2485 u110 110) u111 111),Z3501⟩,⟨⟨(R u78 (R u74 Z708 74) 78),Z5308,(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7340 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2694 49),Z3758⟩,⟨⟨(R u84 Z1028 84),Z5753,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1961,(R Z7672 u64 64),Z1961,Z1961⟩,Z2870,(R Z4116 u76 76)⟩,⟨⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z6402,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R u43 Z2223 43),Z3191,Z4584⟩⟩,⟨⟨⟨(R u8 Z304 8),(R Z5038 u76 76),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u78 Z1559 78),(R Z7021 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2517 113),Z3589⟩,⟨⟨(R Z776 u111 111),(R Z5473 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z1801 43),(R Z7374 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2756 u22 22),Z3810⟩,⟨⟨(R u87 Z1072 87),(R Z5775 u106 106),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1991 u110 110),(R (R Z7758 u40 40) u64 64),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u49 Z2902 49),Z4246⟩,⟨⟨(R u90 (R u74 Z1336 74) 90),(R Z6546 u40 40),(R u90 (R u74 Z1336 74) 90),(R u90 (R u74 Z1336 74) 90)⟩,(R u43 Z2244 43),(R u127 (R Z3263 u111 111) 127),Z4634⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25248 ok25248)
