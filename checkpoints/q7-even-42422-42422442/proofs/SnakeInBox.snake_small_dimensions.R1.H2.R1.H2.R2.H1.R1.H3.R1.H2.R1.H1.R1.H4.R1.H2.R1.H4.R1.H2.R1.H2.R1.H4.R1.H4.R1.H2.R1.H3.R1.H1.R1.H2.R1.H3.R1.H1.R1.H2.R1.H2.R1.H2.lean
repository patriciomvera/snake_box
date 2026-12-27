import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s14606 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123152819290188) (lf 90117) (lf 90117)) (node (lf 1458346) (lf 1153018273038991402) (lf 1458346) (lf 1458346)) (lf 7584210991) (lf 864777999537930270)) (node (node (lf 11879456911) (lf 1071979317867429924) (lf 11879456911) (lf 11879456911)) (lf 8560262142083443769480) (lf 210014909153390) (lf 136349106503764)) (node (node (lf 26940786663433) (lf 639585917903945736) (lf 26940786663433) (lf 26940786663433)) (lf 2023635) (lf 3408201) (lf 864777994169073694)) (node (node (lf 1450033) (lf 17181311024) (lf 1450033) (lf 1450033)) (lf 7047258181) (lf 92369916657704) (lf 900814488574951468))) (node (node (node (lf 2617368583) (lf 1099000913752653832) (lf 2617368583) (lf 2617368583)) (node (lf 106115691372703) (lf 828759092486406192) (lf 106115691372703) (lf 106115691372703)) (lf 62129722695761) (lf 1116985076229275688)) (node (node (lf 12282159239) (lf 1004407181917274154) (lf 12282159239) (lf 12282159239)) (lf 12322920481182758551566) (lf 3227913) (lf 94563100622872)) (node (node (lf 128104984289447) (lf 882780298319200264) (lf 128104984289447) (lf 128104984289447)) (lf 5973286937) (lf 3424599) (lf 1116979577060458526)) (node (node (lf 864788446778294416) (lf 127556100358206) (lf 864788446778294416) (lf 864788446778294416)) (lf 16443547813) (lf 89620801781790) (lf 900825483422728238))) (node (node (node (lf 109962438246537) (lf 14161313828) (lf 109962438246537) (lf 109962438246537)) (node (lf 1614019) (lf 8707908139066776682552) (lf 1614019) (lf 1614019)) (lf 2040053) (lf 136349106503726)) (node (node (lf 999903581552427150) (lf 1062965522348212272) (lf 999903581552427150) (lf 999903581552427150)) (lf 62128917192783) (lf 3260709) (lf 105558217064472)) (node (node (lf 33538393350187) (lf 93469494558756) (lf 33538393350187) (lf 33538393350187)) (lf 6241820749) (lf 3457387) (lf 864783493069537320)) (node (node (lf 134152768077988) (lf 8707628904894762926116) (lf 134152768077988) (lf 134152768077988)) (lf 108807751488355205353373736) (lf 13087146030) (lf 900819986669961270))) (node (node (node (lf 43432789794823) (lf 15571083368) (lf 43432789794823) (lf 43432789794823)) (lf 1646665) (lf 13872496543863466164312) (lf 927851484065415240)) (node (node (lf 1026915284316102818) (lf 17181696060) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1728707) (lf 3178813) (lf 123152819290136)) (node (node (lf 130304007577765) (lf 101166478721066) (lf 130304007577765) (lf 130304007577765)) (lf 942181) (lf 3408249) (lf 94565516558380)) (node (node (lf 66524279136281) (lf 140748494700580) (lf 66524279136281) (lf 66524279136281)) (lf 15906726091) (lf 92368640737304) (lf 105560633081920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015860944175200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564735) (lf 936842186350624810) (lf 1564735) (lf 1564735)) (lf 7449927759) (lf 86871082958878)) (node (node (lf 11879456905) (lf 1004399485067329574) (lf 11879456905) (lf 11879456905)) (lf 15772278987) (lf 17249018081) (lf 774706000279355416)) (node (node (lf 31339370061861) (lf 6272631650169745866760) (lf 31339370061861) (lf 31339370061861)) (lf 1826967) (lf 3457357) (lf 7379517371482252951582)) (node (node (lf 62126769446959) (lf 104465953177656) (lf 62126769446959) (lf 62126769446959)) (lf 7315693605) (lf 105564056191040) (lf 1116987273641558060))) (node (node (node (lf 13355786375) (lf 1004393985898496014) (lf 13355786375) (lf 13355786375)) (node (lf 35738356260921) (lf 9002839867066505691184) (lf 35738356260921) (lf 35738356260921)) (lf 13577312605488510992464) (lf 94567664287788)) (node (node (lf 10330573028832560988168) (lf 1071979318270083114) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 113813078204559) (lf 3293455) (lf 94565516541976)) (node (node (lf 128104447385737) (lf 1071931485487333384) (lf 128104447385737) (lf 128104447385737)) (lf 16711885001) (lf 3440993) (lf 7379472340983537303592)) (node (node (lf 1378164161560985618) (lf 17181474884) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 7449927719) (lf 819749694678155308) (lf 105560632983598))) (node (node (node (lf 1400971) (lf 14966669354) (lf 1400971) (lf 1400971)) (node (lf 46734412161093) (lf 1044942872669356092) (lf 46734412161093) (lf 46734412161093)) (lf 8121147447) (lf 100065222492214)) (node (node (lf 417827) (lf 1004410480989077554) (lf 417827) (lf 417827)) (lf 62128917192777) (lf 3211559) (lf 105560632983576)) (node (node (lf 59927477723179) (lf 11006345252) (lf 59927477723179) (lf 59927477723179)) (lf 1843297) (lf 3408241) (lf 1116985074618302504)) (node (node (lf 93696104730989123407855638) (lf 7010555471708161441828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 128108474212521) (lf 107214598438966) (lf 100063074943030))) (node (node (node (lf 113809185431691) (lf 2097363) (lf 113809185431691) (lf 113809185431691)) (lf 57729796874309) (lf 141303956283625) (lf 1117002668415320136)) (node (node (lf 100616656707719) (lf 1062972121565462608) (lf 100616656707719) (lf 100616656707719)) (lf 12544308436063486623812) (lf 3350935) (lf 756691606333358110)) (node (node (lf 26941189349391) (lf 127554758180906) (lf 26941189349391) (lf 26941189349391)) (lf 1990885) (lf 3539321) (lf 7600878308063751618604)) (node (node (lf 66524279021593) (lf 8707745998485074772004) (lf 66524279021593) (lf 66524279021593)) (lf 15772246187) (lf 105562780467224) (lf 1116998268758130752)))) (node (node (node (node (lf 1597579) (lf 1004393985495842824) (lf 1597579) (lf 1597579)) (node (lf 35738356146207) (lf 140748897353770) (lf 35738356146207) (lf 35738356146207)) (lf 16040935654) (lf 774711504548495400)) (node (node (lf 936845489248256136) (lf 950373881725190182) (lf 936845489248256136) (lf 936845489248256136)) (lf 100344827939109294114947140) (lf 141303889002688) (lf 900812289282998296)) (node (node (lf 57728185999397) (lf 8707601867903835865096) (lf 57728185999397) (lf 57728185999397)) (lf 9076798002143725928598) (lf 3490127) (lf 7600959365160463040542)) (node (node (lf 11216124826914795126824) (lf 12751192124) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 15906709733) (lf 10939924592) (lf 1116987273641623596))) (node (node (node (lf 1122313) (lf 122605076447246) (lf 1122313) (lf 1122313)) (node (lf 106115691389105) (lf 1062946276330930224) (lf 106115691389105) (lf 106115691389105)) (lf 13577312604388730732592) (lf 94567664582700)) (node (node (lf 1302559) (lf 1004403883784994864) (lf 1302559) (lf 1302559)) (lf 8781650092566125265038) (lf 3490073) (lf 7516569624)) (node (node (lf 10994736874783114616866) (lf 8707908112678497615880) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1007699) (lf 3539297) (lf 8264916056523206393896)) (node (node (lf 1515699) (lf 17181769832) (lf 1515699) (lf 1515699)) (lf 66528037642341) (lf 878307491996762156) (lf 1117005965339246638))) (node (node (node (lf 13624500363) (lf 14966784056) (lf 13624500363) (lf 13624500363)) (node (lf 125357748953282) (lf 1071986461069115452) (lf 125357748953282) (lf 125357748953282)) (lf 16712130803) (lf 900825488254632000)) (node (node (lf 1466531) (lf 1062965522885083192) (lf 1466531) (lf 1466531)) (lf 123709085573265) (lf 3244331) (lf 1008916274136809496)) (node (node (lf 59927477723173) (lf 134151425392676) (lf 59927477723173) (lf 59927477723173)) (lf 193520556802128) (lf 3506545) (lf 1116985074618597416)) (node (node (lf 9076626847213796245654) (lf 1153018272636338212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1117020816129196200) (lf 105564055928896) (lf 1008906379606097974))) (node (node (node (lf 113810124955787) (lf 950356289404665892) (lf 113810124955787) (lf 113810124955787)) (lf 99135754527527676485877828) (lf 9187586568371679461560) (lf 9664593996)) (node (node (lf 1035927981128999074) (lf 1071984268823871592) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 581655) (lf 3522881) (lf 7379472335485979164702)) (node (node (lf 61027123601455) (lf 97868346441776) (lf 61027123601455) (lf 61027123601455)) (lf 1892547) (lf 3359103) (lf 9150404810258172526636)) (node (node (lf 12953526441) (lf 8781695104366632828964) (lf 12953526441) (lf 12953526441)) (lf 15906726061) (lf 9664364568) (lf 8265069196502723313736)))) (node (node (node (node (lf 4630814725) (lf 1004417075240370184) (lf 4630814725) (lf 4630814725)) (node (lf 4228309023) (lf 8560226092389193351210) (lf 4228309023) (lf 4228309023)) (lf 62129856946257) (lf 900812294115098664)) (node (node (lf 3691192343) (lf 140752454991910) (lf 3691192343) (lf 3691192343)) (lf 12249124504285802504260) (lf 3293443) (lf 94561087356952)) (node (node (lf 57728185999369) (lf 7674611221371986198536) (lf 57728185999369) (lf 57728185999369)) (lf 5973385241) (lf 3424597) (lf 86868935409694)) (node (node (lf 106114751733905) (lf 15838576700) (lf 106114751733905) (lf 106114751733905)) (lf 16443613413) (lf 123156241842200) (lf 864791188308672558))) (node (node (node (lf 110510650499207) (lf 1044957718626762766) (lf 110510650499207) (lf 110510650499207)) (node (lf 106115624272048) (lf 1153025970560024632) (lf 106115624272048) (lf 106115624272048)) (lf 66528306159701) (lf 109960827043886)) (node (node (lf 10551816850382935736334) (lf 950373882396278832) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 53331750412365) (lf 3490079) (lf 1008906378532012056)) (node (node (lf 15771984011) (lf 9529950222) (lf 15771984011) (lf 15771984011)) (lf 1728715) (lf 3211625) (lf 8264961092519480180776)) (node (node (lf 1515685) (lf 765702100633337892) (lf 1515685) (lf 1515685)) (lf 66527500509225) (lf 1008913530458210348) (lf 864791189650931766))) (node (node (node (lf 1417361) (lf 14161576004) (lf 1417361) (lf 1417361)) (node (lf 5302181895) (lf 1153052359644790852) (lf 5302181895) (lf 5302181895)) (lf 1117028513516142774) (lf 1008911879311720512)) (node (node (lf 88255274378863047984037892) (lf 140752455139384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 123159329751184) (lf 3227955) (lf 1008919572671741976)) (node (node (lf 11611234469) (lf 11140562982) (lf 11611234469) (lf 11611234469)) (lf 140752589668568) (lf 3277173) (lf 94563100639276)) (node (node (lf 35737953558553) (lf 936838887815741476) (lf 35737953558553) (lf 35737953558553)) (lf 7315742763) (lf 123156241973344) (lf 900825484228100160))) (node (node (node (lf 927828394321764490) (lf 122606552842276) (lf 927828394321764490) (lf 927828394321764490)) (lf 8560262142083443769540) (lf 2097396) (lf 113259362254926)) (node (node (lf 26940786663461) (lf 1071986467847127148) (lf 26940786663461) (lf 26940786663461)) (lf 1827033) (lf 3260741) (lf 8264916051025648255006)) (node (node (lf 61026049810447) (lf 127555160834096) (lf 61026049810447) (lf 61026049810447)) (lf 8929278100447367282850) (lf 3473791) (lf 864785692092792876)) (node (node (lf 12819259563) (lf 792726996932493354) (lf 12819259563) (lf 12819259563)) (lf 7584211051) (lf 756691608480841758) (lf 9150593976835685220424))))) (node (node (node (node (node (lf 155653) (lf 136347495825484) (lf 155653) (lf 155653)) (node (lf 173727132655660) (lf 828755793951522858) (lf 173727132655660) (lf 173727132655660)) (lf 62129856700463) (lf 900806796556959774)) (node (node (lf 14026940559) (lf 140752454975524) (lf 14026940559) (lf 14026940559)) (lf 8560262142083443753096) (lf 210014909153342) (lf 123154966904928)) (node (node (lf 57727649128487) (lf 93467615510536) (lf 57727649128487) (lf 57727649128487)) (lf 1728663) (lf 3375437) (lf 927828389891784734)) (node (node (lf 62125695688749) (lf 101167015591986) (lf 62125695688749) (lf 62125695688749)) (lf 7047258149) (lf 107213659177000) (lf 900814490990870572))) (node (node (node (lf 9597689991) (lf 140752454746120) (lf 9597689991) (lf 9597689991)) (node (lf 12819292319) (lf 7674674293757002055728) (lf 12819292319) (lf 12819292319)) (lf 62129722695729) (lf 94567664042028)) (node (node (lf 31337759301641) (lf 1004410480452206634) (lf 31337759301641) (lf 31337759301641)) (lf 12322920481182758518798) (lf 3293449) (lf 927836086473162776)) (node (node (lf 101716705222821) (lf 936823494652952584) (lf 101716705222821) (lf 101716705222821)) (lf 8120901657) (lf 3318163) (lf 774711497971826728)) (node (node (lf 1466419) (lf 134153170223166) (lf 1466419) (lf 1466419)) (lf 15369543845) (lf 774711505823563816) (lf 927847081589604398))) (node (node (node (lf 1138699) (lf 14966620196) (lf 1138699) (lf 1138699)) (node (lf 1630403) (lf 1153049060304551992) (lf 1630403) (lf 1630403)) (lf 2007269) (lf 864791193677463606)) (node (node (lf 303139) (lf 1071972721602969648) (lf 303139) (lf 303139)) (lf 53331750395977) (lf 3309861) (lf 927847081589604376)) (node (node (lf 59926672416811) (lf 96768029491236) (lf 59926672416811) (lf 59926672416811)) (lf 1843423) (lf 3285391) (lf 864783494948585512)) (node (node (lf 1499191) (lf 1153014974101405732) (lf 1499191) (lf 1499191)) (lf 136904835915945) (lf 900819985864507427) (lf 8265042165009354391606))) (node (node (node (lf 43433863667727) (lf 15839420524) (lf 43433863667727) (lf 43433863667727)) (lf 57729259987013) (lf 13872496543863466033208) (lf 109960827142216)) (node (node (lf 30239724216359) (lf 1071979319612260414) (lf 30239724216359) (lf 30239724216359)) (lf 1990867) (lf 3195197) (lf 136347495825432)) (node (node (lf 15906250925) (lf 11408998442) (lf 15906250925) (lf 15906250925)) (lf 106994141370981130044981282) (lf 3424633) (lf 1116987273641312300)) (node (node (lf 35737953443865) (lf 8707718976887310499876) (lf 35737953443865) (lf 35737953443865)) (lf 15906726059) (lf 94567664025624) (lf 1008911876090396736)))) (node (node (node (node (lf 1138823) (lf 1004380791356112904) (lf 1138823) (lf 1138823)) (node (lf 35738356211759) (lf 1044928579018129450) (lf 35738356211759) (lf 35738356211759)) (lf 7449731119) (lf 1008893187614048286)) (node (node (lf 14026940553) (lf 1004403883113906214) (lf 14026940553) (lf 14026940553)) (lf 13893197963) (lf 17249018049) (lf 900806791724777496)) (node (node (lf 26940786647049) (lf 738665109706276872) (lf 26940786647049) (lf 26940786647049)) (lf 2023623) (lf 3359055) (lf 819742001116659742)) (node (node (lf 62126769446957) (lf 114361557975096) (lf 62126769446957) (lf 62126769446957)) (lf 7852564549) (lf 113262785069134) (lf 927836088755142700))) (node (node (node (lf 11208351879) (lf 1004396184921784334) (lf 11208351879) (lf 11208351879)) (node (lf 35738222010417) (lf 855780690384879664) (lf 35738222010417) (lf 35738222010417)) (lf 13577312605488510992432) (lf 927836090902626348)) (node (node (lf 10330573028832560988168) (lf 140752455024682) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8781650092566125297862) (lf 3375385) (lf 1116987273641295896)) (node (node (lf 101716705222793) (lf 8707745983091911983112) (lf 101716705222793) (lf 101716705222793)) (lf 136354476007624) (lf 3473761) (lf 774711499985092648)) (node (node (lf 1499315) (lf 127557308317776) (lf 1499315) (lf 1499315)) (lf 15638257831) (lf 864785690750451747) (lf 1008916274136809518))) (node (node (node (lf 1663115) (lf 14161412144) (lf 1663115) (lf 1663115)) (node (lf 97926681079912863791333380) (lf 1044949469739221052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 974963) (lf 1008906381753581622)) (node (node (lf 1351843) (lf 950363987328352312) (lf 1351843) (lf 1351843)) (lf 12396716465226540220488) (lf 3309863) (lf 109956263641112)) (node (node (lf 33538393350181) (lf 114360215797796) (lf 33538393350181) (lf 33538393350181)) (lf 1585320401323098192) (lf 3441009) (lf 1116985074618368040)) (node (node (lf 93696104730989123407757334) (lf 7674638258362913259556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 136904835670185) (lf 900825489529700416) (lf 927841586313281590))) (node (node (node (lf 87420906365063) (lf 2097375) (lf 87420906365063) (lf 87420906365063)) (lf 44535120437257) (lf 136905641238713) (lf 113259361976396)) (node (node (lf 127005875314855) (lf 1071972723750453328) (lf 127005875314855) (lf 127005875314855)) (lf 974937) (lf 3375425) (lf 774706000413687838)) (node (node (lf 61026184060971) (lf 129753781469226) (lf 61026184060971) (lf 61026184060971)) (lf 1876163) (lf 3187075) (lf 819749695819005996)) (node (node (lf 12953526455) (lf 8560226089090658467876) (lf 12953526455) (lf 12953526455)) (lf 1941613) (lf 109960827043864) (lf 927851479636213832)))) (node (node (node (node (lf 106663500660870) (lf 1004396184519131144) (lf 106663500660870) (lf 106663500660870)) (node (lf 4362592303) (lf 7674728333653995716650) (lf 4362592303) (lf 4362592303)) (lf 16040935630) (lf 92368640786472)) (node (node (lf 1237015) (lf 1004417077253636134) (lf 1237015) (lf 1237015)) (lf 12249052440094493458500) (lf 3187075) (lf 92364077334552)) (node (node (lf 31339370061833) (lf 747672308961034248) (lf 31339370061833) (lf 31339370061833)) (lf 6510288981) (lf 3244369) (lf 8265042151815214858270)) (node (node (lf 11216124835161333661736) (lf 13153894460) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16443580645) (lf 13087408240) (lf 1008900882047959084))) (node (node (node (lf 40134926082057) (lf 1004407180038225934) (lf 40134926082057) (lf 40134926082057)) (node (lf 141300197744825) (lf 140749300006960) (lf 141300197744825) (lf 141300197744825)) (lf 7852679219) (lf 1116987275252531244)) (node (node (lf 1288063580369010710) (lf 116010288382000) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 8781650092016033906830) (lf 3522841) (lf 900819985864507416)) (node (node (lf 90068884478223274941366282) (lf 1153052355618258952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1007691) (lf 3162467) (lf 774711502401011752)) (node (node (lf 16443187379) (lf 17181818990) (lf 16443187379) (lf 16443187379)) (lf 66528037642313) (lf 900814494413422636) (lf 123151745450030))) (node (node (node (lf 1187979) (lf 1728572) (lf 1187979) (lf 1187979)) (node (lf 15302435010) (lf 8707800059272789360708) (lf 15302435010) (lf 15302435010)) (lf 16712130791) (lf 105562780565568)) (node (node (lf 1351717) (lf 1071972722139840568) (lf 1351717) (lf 1351717)) (lf 123709085524113) (lf 3178801) (lf 109958679560216)) (node (node (lf 97318390292645) (lf 17181212708) (lf 97318390292645) (lf 97318390292645)) (lf 193520556769360) (lf 3178869) (lf 819749693805674540)) (node (node (lf 9076653869361651826838) (lf 828752495416639524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1117020815994978472) (lf 107215269527616) (lf 1116992771199991862))) (node (node (node (lf 113810124955783) (lf 1004399484933111844) (lf 113810124955783) (lf 113810124955783)) (lf 99135754527527676485877768) (lf 9445854497302006923448) (lf 136349106503756)) (node (node (lf 1035920284480454790) (lf 1071984269629177960) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 974871) (lf 3547567) (lf 774706002426953758)) (node (node (lf 61026184060943) (lf 101166881374256) (lf 61026184060943) (lf 61026184060943)) (lf 1990891) (lf 3383707) (lf 7379562415175108132908)) (node (node (lf 16711688377) (lf 8781713118765142343716) (lf 16711688377) (lf 16711688377)) (lf 15906676909) (lf 123154966773784) (lf 927851481917931592)))) (node (node (node (node (lf 1006706695) (lf 1044957718224109576) (lf 1006706695) (lf 1006706695)) (node (lf 4228243487) (lf 8707800044979138199594) (lf 4228243487) (lf 4228243487)) (lf 62129856946225) (lf 92368641032232)) (node (node (lf 3691241495) (lf 1004399485335765034) (lf 3691241495) (lf 3691241495)) (lf 61028331806735) (lf 3514795) (lf 819749693805658136)) (node (node (lf 97318121824421) (lf 8560054936911655288840) (lf 97318121824421) (lf 97318121824421)) (lf 8120967257) (lf 3473749) (lf 927828392173748254)) (node (node (lf 105564995944616) (lf 15972810812) (lf 105564995944616) (lf 105564995944616)) (lf 15906676933) (lf 123158389325848) (lf 927841584031383598))) (node (node (node (lf 110512261177481) (lf 1062972117136277518) (lf 110512261177481) (lf 110512261177481)) (node (lf 140750441922744) (lf 9002893914660080746552) (lf 140750441922744) (lf 140750441922744)) (lf 66528306045013) (lf 9664299054)) (node (node (lf 122056462221454) (lf 1004417077924724784) (lf 122056462221454) (lf 122056462221454)) (lf 62127843434573) (lf 3522847) (lf 100063074762776)) (node (node (lf 1053936882281627786) (lf 8560027918612425900046) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14899888330) (lf 3260777) (lf 819747498674798632)) (node (node (lf 16443187365) (lf 7231889378995314442276) (lf 16443187365) (lf 16443187365)) (lf 108807456308923179341512744) (lf 94568939651116) (lf 8265006136212335362102))) (node (node (node (lf 11543904394) (lf 14161674320) (lf 11543904394) (lf 11543904394)) (node (lf 13893181639) (lf 8707908152260916215888) (lf 13893181639) (lf 13893181639)) (lf 2039929) (lf 105562780860480)) (node (node (lf 11611218085) (lf 129756532932668) (lf 11611218085) (lf 11611218085)) (lf 1008921229322158224) (lf 3359031) (lf 113257214492696)) (node (node (lf 130303739125925) (lf 114360350015526) (lf 130303739125925) (lf 130303739125925)) (lf 140752589668560) (lf 3309941) (lf 927836086473179180)) (node (node (lf 66524816023607) (lf 1044925280483246116) (lf 66524816023607) (lf 66524816023607)) (lf 7449960491) (lf 123158389456992) (lf 8265042170506912530496))) (node (node (node (lf 927828394321764486) (lf 1004407181514620964) (lf 927828394321764486) (lf 927828394321764486)) (lf 7969930299079227113608) (lf 2097388) (lf 1117005966950203470)) (node (node (lf 31338833174565) (lf 1071986468652433516) (lf 31338833174565) (lf 31338833174565)) (lf 1777863) (lf 3293509) (lf 774706004842872862)) (node (node (lf 61027123585063) (lf 129754184122416) (lf 61027123585063) (lf 61027123585063)) (lf 1876069) (lf 3506559) (lf 8265006130714777223212)) (node (node (lf 12752142506) (lf 7674638261661448142890) (lf 12752142506) (lf 12752142506)) (lf 62129856929871) (lf 774706006990356510) (lf 1117002666804641864))))) (node (node (node (node (node (lf 90119) (lf 1008919573745631310) (lf 90119) (lf 90119)) (node (lf 21206900780) (lf 9002839863767970807850) (lf 21206900780) (lf 21206900780)) (lf 7449960527) (lf 86871082893342)) (node (node (lf 114908697059465) (lf 1004396186532397094) (lf 114908697059465) (lf 114908697059465)) (lf 1663051) (lf 210014909087806) (lf 1117015862554853472)) (node (node (lf 57728185999399) (lf 9127297032) (lf 57728185999399) (lf 57728185999399)) (lf 1827015) (lf 3391821) (lf 86868935163934)) (node (node (lf 35737416622121) (lf 11945869362) (lf 35737416622121) (lf 35737416622121)) (lf 7852630117) (lf 94567664025635) (lf 9150485875051465343020))) (node (node (node (lf 10134560903) (lf 14966439950) (lf 10134560903) (lf 10134560903)) (node (lf 105565935550622) (lf 8560118009296671146032) (lf 105565935550622) (lf 105565935550622)) (lf 62129722499121) (lf 819749699845537836)) (node (node (lf 1261056275853262856) (lf 1004417077522071594) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 131405666967755) (lf 3326217) (lf 94563637493784)) (node (node (lf 97318121808009) (lf 1044909887320457224) (lf 97318121808009) (lf 97318121808009)) (lf 15101272265) (lf 3375457) (lf 6715389554328785485864)) (node (node (lf 1378164161762451490) (lf 17181425726) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 7449944167) (lf 878296496611885096) (lf 105558753935406))) (node (node (node (lf 2885804043) (lf 14966636582) (lf 2885804043) (lf 2885804043)) (node (lf 1663171) (lf 1062953972912341052) (lf 1663171) (lf 1663171)) (lf 2023543) (lf 900819990696493110)) (node (node (lf 319523) (lf 1071979318672736304) (lf 319523) (lf 319523)) (lf 62127843418185) (lf 3326245) (lf 105558753935384)) (node (node (lf 33538124898341) (lf 97867541135396) (lf 33538124898341) (lf 33538124898341)) (lf 1827023) (lf 3342703) (lf 9150485872852442087464)) (node (node (lf 34638441930803) (lf 6789194542823244169252) (lf 34638441930803) (lf 34638441930803)) (lf 128108608430249) (lf 900819985864613942) (lf 900819988549009462))) (node (node (node (lf 9961448981879698046982) (lf 15839518828) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 40136939708425) (lf 113643491687329514818043960) (lf 1008916277358231624)) (node (node (lf 88859811084653856798556166) (lf 1062972120760156228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12544200349672429731908) (lf 3244349) (lf 6346436652957855711262)) (node (node (lf 15906218149) (lf 107763548586026) (lf 15906218149) (lf 15906218149)) (lf 1892581) (lf 3449251) (lf 7084369473998944649260)) (node (node (lf 66524816023593) (lf 7674728330355460833316) (lf 66524816023593) (lf 66524816023593)) (lf 16040943819) (lf 9664053272) (lf 105560633147456)))) (node (node (node (node (lf 1597575) (lf 14966390792) (lf 1597575) (lf 1597575)) (node (lf 35738356211743) (lf 1062942977796046890) (lf 35738356211743) (lf 35738356211743)) (lf 110620845065368920025317422) (lf 86871083188254)) (node (node (lf 14027202705) (lf 1004407181648838694) (lf 14027202705) (lf 14027202705)) (lf 1053955576127045770) (lf 17248821441) (lf 86868935032856)) (node (node (lf 57727649128485) (lf 7231862342004387381256) (lf 57727649128485) (lf 57727649128485)) (lf 1630359) (lf 3440975) (lf 7379562407478526738462)) (node (node (lf 62126769446953) (lf 127555697705016) (lf 62126769446953) (lf 62126769446953)) (lf 7852564517) (lf 10939924564) (lf 9150512896649229615148))) (node (node (node (lf 13355835527) (lf 1004399483456716814) (lf 13355835527) (lf 13355835527)) (node (lf 1441187619047702584) (lf 936845484885508144) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13577312605488510795824) (lf 94567664353324)) (node (node (lf 2080595987) (lf 950357389721616432) (lf 2080595987) (lf 2080595987)) (lf 8191291231262545068174) (lf 3408153) (lf 105557411610648)) (node (node (lf 6789194545579406164104) (lf 1153029265873731592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1007709) (lf 3490145) (lf 7600833269868454576168)) (node (node (lf 1990835) (lf 129756331606096) (lf 1990835) (lf 1990835)) (lf 1908841) (lf 864785697394393132) (lf 109958679560238))) (node (node (node (lf 11476787339) (lf 14966718512) (lf 11476787339) (lf 11476787339)) (node (lf 13423386818) (lf 1062963868517138492) (lf 13423386818) (lf 13423386818)) (lf 974951) (lf 100065222721590)) (node (node (lf 1368227) (lf 1004407182856798264) (lf 1368227) (lf 1368227)) (lf 123709085573321) (lf 3326247) (lf 927851479636181016)) (node (node (lf 59926672416805) (lf 127554355527716) (lf 59926672416805) (lf 59926672416805)) (lf 1585320401323098192) (lf 3457393) (lf 1008898683024703528)) (node (node (lf 105015777091751) (lf 8560081973902582349860) (lf 105015777091751) (lf 105015777091751)) (lf 1117020816129425608) (lf 105564055633984) (lf 1008906378532257846))) (node (node (node (lf 113809185431687) (lf 1004393987374891044) (lf 113809185431687) (lf 113809185431687)) (lf 57729259970569) (lf 141303956185273) (lf 9664364620)) (node (node (lf 127005875298439) (lf 1062977069569114216) (lf 127005875298439) (lf 127005875298439)) (lf 729111) (lf 3440961) (lf 6715389548831227346974)) (node (node (lf 26941189316623) (lf 134151828045866) (lf 26941189316623) (lf 26941189316623)) (lf 1876131) (lf 3219847) (lf 8264961094718503436332)) (node (node (lf 12416639145) (lf 8707800041680603316260) (lf 12416639145) (lf 12416639145)) (lf 62129722712141) (lf 9664299032) (lf 1008916274136842312)))) (node (node (node (node (lf 2483101701) (lf 1004399483054063624) (lf 2483101701) (lf 2483101701)) (node (lf 4362592287) (lf 8560172049193664806954) (lf 4362592287) (lf 4362592287)) (lf 16040902862) (lf 819747500822282280)) (node (node (lf 2080579607) (lf 1044957720237375526) (lf 2080579607) (lf 2080579607)) (lf 12249124504285802504266) (lf 3227907) (lf 1008898681950502936)) (node (node (lf 57728186064937) (lf 765686707470549000) (lf 57728186064937) (lf 57728186064937)) (lf 5973385289) (lf 3375445) (lf 900806794409476126)) (node (node (lf 106114751766697) (lf 13959299132) (lf 106114751766697) (lf 106114751766697)) (lf 15638241477) (lf 136350381768824) (lf 9150593961442522431532))) (node (node (node (lf 9740205152082650513412) (lf 1004410478573158414) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 141300197744817) (lf 8707718983484380266544) (lf 141300197744817) (lf 141300197744817)) (lf 1108019665060905138) (lf 100065222246446)) (node (node (lf 1288063580369010702) (lf 122607358148656) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1712209) (lf 3359007) (lf 100060658843672)) (node (node (lf 11611234443) (lf 93468018163726) (lf 11611234443) (lf 11611234443)) (lf 614427) (lf 3195235) (lf 9150359772062875484200)) (node (node (lf 1466533) (lf 6494019616045590200356) (lf 1466533) (lf 1466533)) (lf 66528037642281) (lf 900827139401121836) (lf 7379562420672666271798))) (node (node (node (lf 11611021451) (lf 1826876) (lf 11611021451) (lf 11611021451)) (node (lf 5302198343) (lf 8707908145663846449220) (lf 5302198343) (lf 5302198343)) (lf 16712130743) (lf 927847086018904128)) (node (node (lf 10773096719422698307588) (lf 1071979319209607224) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 123159329751240) (lf 3244337) (lf 1117002666804314136)) (node (node (lf 11879686315) (lf 93469628776486) (lf 11879686315) (lf 11879686315)) (lf 141302345441489) (lf 3195253) (lf 864785690750468140)) (node (node (lf 9076653868811560468630) (lf 9002839860469435924516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 927851485340483656) (lf 900825483691229248))) (node (node (node (lf 7600770206283894702214) (lf 1004403882979688484) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 128106595131529) (lf 1007731) (lf 113259362025550)) (node (node (lf 8486322021408760414342) (lf 1099005867393450088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12618104419557378146326) (lf 3195205) (lf 7600833264370896437278)) (node (node (lf 25841409253391) (lf 11811651632) (lf 25841409253391) (lf 25841409253391)) (lf 1925315) (lf 3408255) (lf 864785691555921964)) (node (node (lf 16711622825) (lf 882796790993616934) (lf 16711622825) (lf 16711622825)) (lf 130307833233580) (lf 9664593944) (lf 9150512912042392404040)))) (node (node (node (node (lf 2617319431) (lf 1062972116733624328) (lf 2617319431) (lf 2617319431)) (node (lf 12953575607) (lf 8707908131370195288106) (lf 12953575607) (lf 12953575607)) (lf 62129856913457) (lf 1008898685172187176)) (node (node (lf 10671546503) (lf 1004403883382341674) (lf 10671546503) (lf 10671546503)) (lf 12322920481182758551622) (lf 3547567) (lf 864785690750451736)) (node (node (lf 128104447402149) (lf 8707628889501600137224) (lf 128104447402149) (lf 128104447402149)) (lf 6510288921) (lf 3539285) (lf 86868935475230)) (node (node (lf 105564995944592) (lf 16375513148) (lf 105564995944592) (lf 105564995944592)) (lf 15906676901) (lf 10939662360) (lf 1008906378532012078))) (node (node (node (lf 92368641532038) (lf 1071979316391034894) (lf 92368641532038) (lf 92368641532038)) (node (lf 140750441873584) (lf 8560226100085774745656) (lf 140750441873584) (lf 140750441873584)) (lf 1675405039932162148) (lf 9664364590)) (node (node (lf 122058542669974) (lf 1044951123838697520) (lf 122058542669974) (lf 122058542669974)) (lf 53331750412361) (lf 3178789) (lf 1116992771199516696)) (node (node (lf 1417261) (lf 765690006005432334) (lf 1417261) (lf 1417261)) (lf 6510321749) (lf 3309929) (lf 7379562412976084877352)) (node (node (lf 2007225) (lf 7674611236765148987428) (lf 2007225) (lf 2007225)) (lf 108807751456828358694338600) (lf 107213927350316) (lf 864791191529979958))) (node (node (node (lf 1171471) (lf 14966980688) (lf 1171471) (lf 1171471)) (node (lf 13490512007) (lf 1153052362060709992) (lf 13490512007) (lf 13490512007)) (lf 66528440393785) (lf 1116998270368809024)) (node (node (lf 15369314469) (lf 130856849883196) (lf 15369314469) (lf 15369314469)) (lf 123159329702032) (lf 3424567) (lf 123151745450008)) (node (node (lf 15906218155) (lf 96768432144426) (lf 15906218155) (lf 15906218155)) (lf 843877) (lf 3252619) (lf 94563637510188)) (node (node (lf 31339772715033) (lf 1062939679261163556) (lf 31339772715033) (lf 31339772715033)) (lf 109412288176133265261412394) (lf 136350381572208) (lf 900825486107148352))) (node (node (node (lf 927828394254614662) (lf 950373881590972452) (lf 927828394254614662) (lf 927828394254614662)) (lf 8560226109437932765320) (lf 1999084) (lf 123154966773844)) (node (node (lf 57727112241189) (lf 140753327874156) (lf 57727112241189) (lf 57727112241189)) (lf 1777815) (lf 3342661) (lf 9150359766565317345310)) (node (node (lf 61026049777679) (lf 130853695766576) (lf 61026049777679) (lf 61026049777679)) (lf 7315726437) (lf 3539327) (lf 864785693971841068)) (node (node (lf 1556658) (lf 8560081977201117233194) (lf 1556658) (lf 1556658)) (lf 7584211047) (lf 86871082647582) (lf 1008919572671742028))))) (node (node (node (node (node (lf 155655) (lf 136347495825492) (lf 155655) (lf 155655)) (node (lf 173727132655660) (lf 882798990016872490) (lf 173727132655660) (lf 173727132655660)) (lf 7449960495) (lf 927828394321231902)) (node (node (lf 114910844559503) (lf 950356289538883622) (lf 114910844559503) (lf 114910844559503)) (lf 5302231115) (lf 210014640652350) (lf 136349106503792)) (node (node (lf 57727112241161) (lf 114358336749576) (lf 57727112241161) (lf 57727112241161)) (lf 2023647) (lf 3440973) (lf 7084369466302363254814)) (node (node (lf 62125695688745) (lf 12348522552) (lf 62125695688745) (lf 62125695688745)) (lf 7315693637) (lf 94567664214060) (lf 1008900880974053420))) (node (node (node (lf 11208302727) (lf 1004392886386851854) (lf 11208302727) (lf 11208302727)) (node (lf 1581121) (lf 8707691961886615994416) (lf 1581121) (lf 1581121)) (lf 62129454063665) (lf 864785696119324716)) (node (node (lf 1261056277933662230) (lf 1044957720505810986) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 131405666967695) (lf 3244303) (lf 1008900880973791256)) (node (node (lf 128104984289445) (lf 1062924286098374664) (lf 128104984289445) (lf 128104984289445)) (lf 16711950553) (lf 3408225) (lf 7084324435803647606824)) (node (node (lf 11289920813158002606098) (lf 114362363281476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7047274535) (lf 819749693805658147) (lf 1008911876090232878))) (node (node (node (lf 1171595) (lf 14161362986) (lf 1171595) (lf 1171595)) (node (lf 1613893) (lf 936856480001851452) (lf 1613893) (lf 1613893)) (lf 991351) (lf 100065222426678)) (node (node (lf 352291) (lf 140752455073840) (lf 352291) (lf 352291)) (lf 62128917192781) (lf 3162407) (lf 1008911876090232856)) (node (node (lf 59926403964965) (lf 101166076067876) (lf 59926403964965) (lf 59926403964965)) (lf 1826975) (lf 3375473) (lf 1008898681950797864)) (node (node (lf 31339772796967) (lf 792723698397610020) (lf 31339772796967) (lf 31339772796967)) (lf 136904835899561) (lf 100066497790006) (lf 9150485880549023481910))) (node (node (node (lf 9961593105863866925062) (lf 15973736558) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 57729259986953) (lf 13872496543862660726840) (lf 109960827371592)) (node (node (lf 88859811120682653817520134) (lf 1099000917779185732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12544308438262711230546) (lf 3277117) (lf 8264898036627138740254)) (node (node (lf 1062946280693907620) (lf 114360618450986) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1925349) (lf 3506553) (lf 819749695282135084)) (node (node (lf 66524816023577) (lf 8560172045895129923620) (lf 66524816023577) (lf 66524816023577)) (lf 16040943787) (lf 100065222246424) (lf 1008911877164236864)))) (node (node (node (node (lf 1335435) (lf 1004392885984198664) (lf 1335435) (lf 1335435)) (node (lf 4362592311) (lf 1071950177185005610) (lf 4362592311) (lf 4362592311)) (lf 131407344877774) (lf 1116979578671136798)) (node (node (lf 114910844559497) (lf 1004410480183771174) (lf 114910844559497) (lf 114910844559497)) (lf 59928820162629) (lf 141303956119745) (lf 774711497837576216)) (node (node (lf 31338833158153) (lf 8560027915313891016712) (lf 31338833158153) (lf 31338833158153)) (lf 2023575) (lf 3457359) (lf 864777997390446622)) (node (node (lf 91882494649641645491191848) (lf 17181376568) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 6778560549) (lf 13087408212) (lf 1008900880974118956))) (node (node (node (lf 7305658333200028598407) (lf 1004403881503293454) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1441187619047669808) (lf 1044931877553012784) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 13577312605488242360368) (lf 1008900884195442732)) (node (node (lf 2080595979) (lf 950360688256548912) (lf 2080595979) (lf 2080595979)) (lf 8781650092566125297806) (lf 3424537) (lf 123151745138712)) (node (node (lf 8560118009301034107016) (lf 8707800026287440527368) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 761883) (lf 3514795) (lf 774711500521963560)) (node (node (lf 12416606373) (lf 130855843250256) (lf 12416606373) (lf 12416606373)) (lf 66528037642343) (lf 864785690951942188) (lf 1008919572671741998))) (node (node (node (lf 13624270987) (lf 14161477688) (lf 13624270987) (lf 13624270987)) (node (lf 125357748953282) (lf 1062977062656868412) (lf 125357748953282) (lf 125357748953282)) (lf 974903) (lf 1116992772810670134)) (node (node (lf 1400995) (lf 1044957721445335096) (lf 1400995) (lf 1400995)) (lf 114912858284177) (lf 3162411) (lf 109956800512024)) (node (node (lf 59927477755949) (lf 129753378816036) (lf 59927477755949) (lf 59927477755949)) (lf 193520556802136) (lf 3482023) (lf 9150593959243499175976)) (node (node (lf 135802505322675) (lf 8707655926492527198244) (lf 135802505322675) (lf 135802505322675)) (lf 1117020816129425576) (lf 107215269232704) (lf 100063075008566))) (node (node (node (lf 113810124972175) (lf 1004396186398179364) (lf 113810124972175) (lf 113810124972175)) (lf 57729796874249) (lf 9445854497302812229816) (lf 123154966773836)) (node (node (lf 819747502366670982) (lf 1062977070374420584) (lf 819747502366670982) (lf 819747502366670982)) (lf 974919) (lf 3506497) (lf 7084324430306089467934)) (node (node (lf 61026184060967) (lf 17181261866) (lf 61026184060967) (lf 61026184060967)) (lf 1925351) (lf 3416479) (lf 819749697698054188)) (node (node (lf 16711622839) (lf 8707908128071660404772) (lf 16711622839) (lf 16711622839)) (lf 62129722466349) (lf 113259361976344) (lf 109958679593032)))) (node (node (node (node (lf 4630585349) (lf 1004403881100640264) (lf 4630585349) (lf 4630585349)) (node (lf 4228309039) (lf 8707746001783609655338) (lf 4228309039) (lf 4228309039)) (lf 62129856946281) (lf 864783497096069160)) (node (node (lf 1677910023) (lf 1071979318001647654) (lf 1677910023) (lf 1677910023)) (lf 12249124504285601153092) (lf 3285391) (lf 92366493253656)) (node (node (lf 57727649128457) (lf 7231889363602151653384) (lf 57727649128457) (lf 57727649128457)) (lf 8120901717) (lf 3391829) (lf 9150485867354883948574)) (node (node (lf 106114751766673) (lf 15570108476) (lf 106114751766673) (lf 106114751766673)) (lf 15638241445) (lf 109964249595928) (lf 1116987273641852972))) (node (node (node (lf 92918464454791) (lf 1004417075643023374) (lf 92918464454791) (lf 92918464454791)) (node (lf 141300197695665) (lf 1098979471933276216) (lf 141300197695665) (lf 141300197695665)) (lf 2007157) (lf 105562780467246)) (node (node (lf 1288063580368977934) (lf 1004407182319927344) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 44535523156041) (lf 3440927) (lf 100061195714584)) (node (node (lf 15772000427) (lf 96766553096206) (lf 15772000427) (lf 15772000427)) (lf 1007643) (lf 3309923) (lf 7379517376979811090472)) (node (node (lf 2007219) (lf 6789167521225479897124) (lf 2007219) (lf 2007219)) (lf 62129453998121) (lf 1008900885470511148) (lf 864791189114060854))) (node (node (node (lf 1417355) (lf 14966833214) (lf 1417355) (lf 1417355)) (node (lf 6912860231) (lf 1153049061109858372) (lf 6912860231) (lf 6912860231)) (lf 16577781943) (lf 105562780631104)) (node (node (lf 10773348923201055662114) (lf 140751649833016) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 114912791167120) (lf 3162419) (lf 7516815384)) (node (node (lf 130304007577771) (lf 97867675353126) (lf 130304007577771) (lf 130304007577771)) (lf 123709958062288) (lf 3228021) (lf 900814488306303020)) (node (node (lf 1515577) (lf 855774093315112996) (lf 1515577) (lf 1515577)) (lf 7449976939) (lf 1008916278633300040) (lf 7600959383852160712768))) (node (node (node (lf 927820697673220230) (lf 116009483075620) (lf 927820697673220230) (lf 927820697673220230)) (lf 128107132035209) (lf 17248985325) (lf 1008919575893114958)) (node (node (lf 1384489) (lf 140753059438696) (lf 1384489) (lf 1384489)) (lf 1777875) (lf 3227973) (lf 774706002963824670)) (node (node (lf 61026049810471) (lf 114361021104176) (lf 61026049810471) (lf 61026049810471)) (lf 1925283) (lf 3441023) (lf 7600923344060025405484)) (node (node (lf 1116998273120780456) (lf 6789194546121779052586) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1957999) (lf 136349106503704) (lf 1008916275210747976)))) (node (node (node (node (lf 4764803079) (lf 1071979315988381704) (lf 4764803079) (lf 4764803079)) (node (lf 12953575583) (lf 8781713122063677227050) (lf 12953575583) (lf 12953575583)) (lf 62129856716849) (lf 92368641327144)) (node (node (lf 12282224791) (lf 122606955495466) (lf 12282224791) (lf 12282224791)) (lf 12322785372643846045710) (lf 3178761) (lf 900814488306286616)) (node (node (lf 101716705222823) (lf 1153022668803866632) (lf 101716705222823) (lf 101716705222823)) (lf 8120901705) (lf 3359063) (lf 1008893185466564638)) (node (node (lf 105564995911824) (lf 2097212) (lf 105564995911824) (lf 105564995911824)) (lf 16443547845) (lf 13087146008) (lf 100063074762798))) (node (node (node (lf 900812294115631238) (lf 140752454795278) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 565315) (lf 8707800052675719594040) (lf 565315) (lf 565315)) (lf 2007283) (lf 9664593966)) (node (node (lf 122058542669966) (lf 1044957720908464176) (lf 122058542669966) (lf 122058542669966)) (lf 62127843434569) (lf 3227941) (lf 900825483422728216)) (node (node (lf 26941055131685) (lf 882783596854083598) (lf 26941055131685) (lf 26941055131685)) (lf 6510321741) (lf 3342697) (lf 864783492532666408)) (node (node (lf 2007205) (lf 8560054952304818077732) (lf 2007205) (lf 2007205)) (lf 108807751488355205487591464) (lf 10939662382) (lf 7600959378354602573878))) (node (node (node (lf 43432789794827) (lf 15570985064) (lf 43432789794827) (lf 43432789794827)) (lf 13893165191) (lf 66528306077753) (lf 109960827076680)) (node (node (lf 15369347237) (lf 17181597756) (lf 15369347237) (lf 15369347237)) (lf 696403) (lf 3506487) (lf 7516880920)) (node (node (lf 11879686309) (lf 97867943788586) (lf 11879686309) (lf 11879686309)) (lf 876645) (lf 3375481) (lf 1008900880973807660)) (node (node (lf 66524279136297) (lf 1071946878650122276) (lf 66524279136297) (lf 66524279136297)) (lf 16040960235) (lf 86871082516504) (lf 9150485886046581620800))) (node (node (node (lf 9731956873) (lf 1044957720103157796) (lf 9731956873) (lf 9731956873)) (lf 8560262138234951729288) (lf 17181868268) (lf 9664594004)) (node (node (lf 31339370061863) (lf 140753462091886) (lf 31339370061863) (lf 31339370061863)) (lf 1728711) (lf 3375433) (lf 819741997224280094)) (node (node (lf 61027123585039) (lf 134152230699056) (lf 61027123585039) (lf 61027123585039)) (lf 7852597349) (lf 10939924504) (lf 9150449846254446313516)) (node (node (lf 1556650) (lf 8707655929791062081578) (lf 1556650) (lf 1556650)) (lf 7584211023) (lf 819742003264143390) (lf 113257214492748))))))
set_option maxRecDepth 524288 in
private def p14606 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x152e21885630aca152a39ac0cb03811cc616387748e5f03840e044998012148c24c472b812a029a394c21914bd1c9e1ce80e085cf0b7c173472587a226c2285c5730a151b9622386e48507033c14140e3842e038a372c401085e121c347ca9b0a8d15362a7854c8c2313ac11740e381c6072a28bc3230a2d1696392846281830d1c04f80c08b470a1419d44b5896a15c405983370905145e05384af8ab2118a187ca6b016507de18781f7095b0874553430f895e169439783250e52168c372868f012a1c9c187873503ce0c8c05384ab0ae612d4256832f042a02ca256c30f0e6a0c8c05384ad0ade145c16f8a8b05c9169625785a30dca1cac30845a3895e0d0c0fb85a30b4a027c05d8611008e2a82257c73115021b9434780950e4e0c3c39a81e7063612ba540c1f70e670d1c549472d81662a04117472b86861c9c1ab8733042a0c3c39a8447056a0f4c16887290e561cb412a8511850e0ffc2888486955f111c2314725877e1582391c57309b507de0fb87250e6212343914989814e26242554aad837a11e2392c30f0e6a0c6c392868f01320784257c0a7095e15942948aac8e471c941878735068607dc1ac868f03c20c94394835b08921c8c3084a959536157a28fc5730a3e0bd24c4c573096a15c452f84f3866e2a520fbc725061e1cd439381db03ee13cc18787350e6618441e9872907a20ecc4c644f38e621c9439384f30dca0c3c39a81db0d1e0c8c106809b153e15cc05384b5095e297c2b2832f0a520d3a279c725061e1cd439381db15721cc4187872703ee1a3c392830f0e6a076c19180990892083c4c48a9f0ae6136c2b88483065a0d3c2988aaf09e313cc2784abb8af2143e2a7850e957318441a3830f0e6a1c9422483d30e520c7c39183570e5e0bf416f80bb0d1e01bc04c872d04aa0bd428f85730abe119c1d987328e470c3c39a831f056a0b44399872d0e560ecc12a828708ce157c2b9850b053a100c3914ab5834602640e44359891a0d62552c31f066b0ecc233430f866a1cc4244830e866b0c3c245833494fb086c552437f843a08e219ac72714fa1b9410a868f012a0dfc194872f0e520cf453085250a4e15cc2b784b50a0a02cc19a84410e6611f416483eb052a1caa1bfc72714fa1b9410a837e94ff104c433437f94fe1c9422a837f088211c423e839107ea0f8c559c1ab040129f61a38a930e4e0dfc392820f0d1e076455a8988861f29f41bf830f0e4a087411d430f861e1b9453e848f15661cc2187c61114fa0dfc220830f08de0bf454e430f94fa0d1c1bf830f0176020411e4ab78492269a54ec347043e02f225dca8f012a14c405984f309750d2e54e834a9567086453f437f83e60dfa558c1c909bb159426e4a8d8a52114e2b284ae88a3114c228837894ff29fc54a85710ae6149455649a1834607f21bfc72706fe1b944d189a103ae1a3c5468ab695230cbc1a74a8d842a2ac453fc33714be2a4455649a3888211e21bfca7d06fe268624487308aaf083c5468a9888eb29fc2b8437f94fa11b41a3872703ae110422d868f157202f404f8725041e2ac455989a3134211d4116837f040a10f4272855d0aad2ae60eb8ab4956f07bc3924ab584121c8c559822f03121cca559c4ef0a5e14b45564ab1863a026454c85710ae62a7a53eca7d0e4d2abe1048223045e1c94391844f0132121c0b781ca95232a4425a4aad94c21cba555c52f0a5929f6399822714fa1c8a554c189045d2a9e0d581fc954b10042424a918ae61492110c34704422a42551c34f0a4a2a1e2b984b50ae22a1a550c01300d702740354a9f8956029a247c343064e123a54ec525153715cc2b84a99889e083c2414a978a4a298254ac44f0432120a549c2231523027c05e4a8f863a0d3a546c5710ae613ac1164a8b84921caa542c34315092a261a18358891f123c1ac45018a2e15bc28045198aca14621e0c2df06260b9c1e08a60950f29bc0594a85864e2a1225cc52f09712a162448358950714b42978566950312d453fc57309d529f60cd81891301036600c80d8944f012451345598ace12c629784b080cb0e441e74045808a0192273c39107e912fe27384be89f70f6c0bc80450265138629184fa899f09740094493899e124c270820689cf157427244d78aaa15b429c44b38ad6135a24ec49d0965094e1208252892f125c27382068a87150c2ac44c78ad6131a53dc3e1067529e608d80cb01c20d941b38a7885070f8c09d425184820e8c12841058ad6133a003c0c9020a071c1418007034d29e6079800b027513de2ae84f694ef032c1d180e09483157425f4a2787ce04ea03dc573096901e603c800b00f528965138a25058a0adc33c4a27944a199c15d8660944b19ac33882bf0cbd109e00e83a701c91096028833a8843111c233822f0ac6159427643d386860c94169835680d701ac05d43d187a60d941e84415868a105217dc2fb084e109452042fb944a10845134283874e039a13ec28305f609f253ac241073e094a539c2410746094a1e0c527077f15bc28b435d87820d741df4293850e0a4a538c28b056514462bd829d0937126c2884a6f85e6120a536c343059a105612d82b0882710541b7841294d7120c25c852f0af529a609d83e90675299e1b7836514cb01641fa4a63864607842314a6186260cf41a74a5f813602ca025c04b0675) (q (ReplayFast.packedGroup 6 0x1dec3be89e3029e275a3bec14b029a29123bdc9c9146a05445154779873a0382174c44705d10d3619f834c8eef0cfc163834c80e301cc03880128b4b026c224831b043215562d285418aaa0d3a19ac31b0592150419a47758646029a28bc4490a2d0c36186809d055a0a2e14580128ee70f8412643cd86de0f32262c3bb0a4213123b2c25f00da0ab229ec4a30a791cc614382a08e4f02740094533858a0a1c12a85328d7b0b441aa4569849226a21b9c37307e9147e09f814d02962832232c145028e28c216fc3b30dc9099e18d872684c70b7c13185150a3a0efc28f849d0ac202a4133846485d3113c35e4265890e2a54233426385be0ba413280a90956127428f856904c50996132826d0a3e157c2324729865a0d3a1a5c34b090d1c9e18b83230db91bbe1a082e68d3b0cf4173462786260c6418a86d08b6305140a58a008b5f026405345ad84920b922d5c15d05051696197832d061d145e04c85168ae70c94544456f956215da2b6c25304f1158e10c85628ad71004243456584361d722b1c21b0ea51576024813a8aab109c292426384c611922a8c48b1345153e1d6842e89bf0fa4028813a87f7137c26e84b9079315dc1fd43c5878a0f241bc4545836607f229fc1f103ed14de201842c8a5f2aac1a7452b84b60aaa199c33305290d4655583508a03095429b4085867a0c4c1618249010913ee0368012878f0f1c1bc44f387be0fd2272c50f0af2121a250c5a505cd12062828298853b0a7455d8480893f01cc05d449b808e016a22ec47b08f20cec1cc83e107e910ee21b82e688730ccc24044298096016a213c07b15360fee27987288797111c240401f803e189a190c4470905095e0f08a5e803f007c12b877507a61dcc162877c85a70284009429184a60e6c138c39f08f9095e3bd801f0e621df2051c24905ca0a44284851a810b0b941df85270699007e051801f0efa0b4c3b980850efe0ecc168877704aa1a7419087750ef2081e1a0824904e20b92071c29d0852126c2a84085950a007e34e852f0d3a02143bd831d014614fc2948453014e1494052852b0a9a149c1df80e301ee16bc2d58775067e1de416f82e705ca10e421d845d08be005c124851f0ee6007c16780350efa1ddc12b849e810b1dec3bf869d01460d4c2948453063a0f2c0188085040e02921e5c3cb0ef10d4e18e835287db0bf405d43cb87da1a7418e80e3067a0d3429383bf05ce0b9421b8247061614043b9430b86520f2c185827e840f024c04a80bb0ddd028e27d87790ef61a7418e842707f616ac07182df067a0d342928527077e0b94173845d08be26ac05184e5040e2652051c31d01ee290425080d9129604a408e890712b6028c00b801d0a3e099401a44278ef6109c19e869d063a0d342948453014a14be04c80950a5e1d92213c77f0ef60cf434e831d069a038c0188527077e0b94213877487f70fec27dc77907a61dcc3ba8241156d1266193828c87f71dec3bc833d0d3a0c74071898b069a14a422980a7013207b43b243ed83ea038a1b1c49909f5095e12b836307da0fec214454195060d4a29fc32306a514de143829c86170c2c23845358802085c2434427848e092421387728a670ffc14e4427879609f2188c395049d00a601483108783033c534424b867a0f0206cc38f01b1041e0838426834f03240d341a5819206920d4c0c90351039606280e48267031c0994131818e04c211fc23f04950ba616f82e881af030c06b40d581860352004c55d001112862ae84a0892b15b424a452d8ada155227ac56d09e9138e2b684e287bb153c1ee45098a9e142217ac56505e9148e2b285628a0b15bc28244e989d21512290c4e90a7d13f627484fc8953148c25444a38a46128a1b1c56b06c50f762a083dc86c714cc1b144fb8a6e0d8a24ac53506c50bd629082f48013125400440e7874e031407344db8892298a1acc34306b110d606384fa876f033c513406b868e01aa1adc34514e10d5e171843481c3032c07040f5819a03d21aac34306b50a361a1835681e7033407940f1819a03c2077c0cd01dd0936122828c84830904126424f8482093a156c345055904ee067813a855f0d1415742ab868a0aaa158c34505610ace1a282b281770d1c05d40bf868e02fa111c223018109ce0a98a7881c7038c1db82730c4e1dfc0fb877d076a16c41e9877307a21de43ba8249049a295a139c62703ee0f4c3b983b707a21dfc3be83b504e60d544d582c50ee909ce0fb877d04e61a721dbc69d03ee1df4313832704e70d0c1ab82b507a60b443ba87730eee0c8401983b704e5038e26d852d01c61a7225ac209017b0d1c05e40e38ef21dec0fb8a610a4a15cc25a86ef01c61ccc3b240e383ba038a25ac77b14c214942b985ad012a12d43b2844103561c9a25ac44f043212d23aac34700d613fa26dc77b0a5a1a740fb81d703de1d943bc8a610a4a15cc071c4db0132113c071452f8e661bba296c69d0ef61dfc3bc81f703d20c743be83b514c214b4297856714d513fe029801284e7095414383ff04e613fc14e40e381c61d52280c2490ee909c628082708ab30c8c0f48033077202ac2ac8466951715842304a81812a02ca237c44108dd29ae22384668ae315cc2b8848289b3157426c42eb95460bb4175830e94bf112423344ff8a1613fa172c2df05c91c9e23e87270381) (ReplayFast.packedGroup 6 0x3bc1d5802700fa21fc08b880e80fb03dc086810b00f901e60c08171039a2a9a026c079009a278c51180d31162055c03a88d881a701e44f18a2302b201e44f18a2301a60c24183804d03f207440678137026a00040e0843f01f60dc4076801281f703dc079800d004e0e4c0c740d3809a01e40008347044a034c07d81c504e903ee07b88cd10f603ec088810f0321034e069815303fd034e026800102e205640ff404d80f20d1c0698169044a22dc0ff87ff118a01340d4416980f20d0c0f7849100f2231c069c0d310d601d40ab81fe81a705545114079868a29fc06981eb03e621341a28347032e08c403c882502d205fc42b4169868a0d0c1a3863f07fe1c0c3d7879b0b4a1ec2069c85505b60d5c16a83450826034c0b4815f110105a61ab800102aa03dc1c182d5104a00040cb815502d20dee0bc884882d30d1418382f90c7e0ffc23787b1076a2182069c00102aa0d14209822701ee04f4069837b02d20e24088810f156601f21c4c89d092610d21c1c3ab156603c20b4c0f711aa044408788f302d2207a1bdc0f7105e209c088810f107205a4405435785aa0b6c000834508260d5c0cb8867068a0c1c1a18309068e0be431f83ff0e061ebc23787b10b4a1e6c0e9835f846a21aa1abc35706be20f444b817511510d7e1af817d02ee20aa1afc82902f222121abc15306ae0d7c414817f111a08d444c435f82fa20bc07d882686af225c46a80fb11010b6e16d87ff11890b6e16a882d000205c4113813d092610d40ac889a85ab0d141a38079032e213207fc84501fe214213bc307035b06b41ab419384ee064c40d4277822e044c4674275868e2a9c0d441c5868e084c10d8217154e1c1a0d4c1a90e02083c37f41a9842a08643cc41a587fe219a0c9c115022e205a0c8c07d1119063e0c78119021e21fa0c7c81b0222203a0bdc80d02d221820b8c4fd031e05ec45880fb021e05c20c7c4fd01ee21cc43a80ff022621b40b4880e82f703dc07c81090216222c0b4881682e303dc27e888902d2205203ec0f101de0eac013881a803301f400c4169804e0eac07940fd81fa05a4436810d112905a608180f910fd03f643988bf01fa222201ac01b0069058e119886a81ab08a4428404d81aa05c402640d581aa22da099c3ff11fd04c6219843c820b2154426822b10a10036079800d06f1035e00e89cc809b05fc0bd882d009a222206ac17302de20cc026888c80ff07140d2407586861244021c44108f900664548169107900561a28347141900061ec813d1392058c269800102ba005403a807f0032022c0214019827a058c4e484d30002057400a8075003201fe40e841b032100660c883450686106c20e801905b609dc477407582de05cc0b8807500fe20ec418838901ae125c260407f868a0d1c03c804d00fe204200ac15d09a604f41a28347002a05bc0b9817100ea035403c80830032064a06ac83b0836064a03ac347044e01d44188829106608ac11281cd105d01d60268844802b0574269813d002a010e0c88019883e106c4744015827a005406a84c309460574269827504c200140418191006a106c00d883a800b0d141a182d8800327240b184d30302063c09e816700fa000425e84c3098e041425183610352006403a813105aa09ac13a8345068e22941ed8435026620dc0218005139a1fbc44942d580fa09d40c88035083e001445283db026509d61a2834305a904c60188345060a0d0c17c826104f60b6404180350036209203ac13d09a601d4130835f026101d609e8075027a01f40c8407580fa0d141a18347083e0b54452881907b610d40998837008601fc03a413180fa09d41ed813084eb204c453827704e906a60d483db1145000606a800101ad0d861cd825286bf0e0c20e83a5098a035a0b5c41d074a0eea03ec345068e05ac0b78173110a20ac015804700f909d6452841f032106a61a28347114605ac21a8133106a010c00289cd0fde223a000c38d07060e3c1b0835f06f60004001801513fa05ac09984d109b209d447381b70352232213aca7511ea09d441044d3818604f426a84d31482041406c80d501ae000400a837b06be0e0c1c488e502ba27f40b5813293fb094c45148e591ca23ba0b1c84d02aa058a41fc02102fa27320b1c9c9109a058c25e810513fa04f41a28347107e22843ff88e3086a275c419483f9392058c25e8105068a0d1c5118197046a01e453f813d115610d441f4a23868e2acc1124a0d80fe01e24fec20913c707fc0aa884c82c7030c09e80d901aa035c00a83830712278c0b188e5903a09d447249e382c623ba4ebc08100f127361d480e49393063c42147f38776148629084cc80eb008c03a418f827a05640b2815f1092219442a884d0fe62144115818f07b31ffc433418f87b205ac20d818f09a6041409847ff868a104a3f9c1bb08f901361a28347009a1fbe015807c89fb13f446788b1021a21d227ec4fd117e044443944fd8212045443f44a5806a13f4252446f891611ba15ec7f30fde0af43ff498b858e262a4d4c2bb057e1fb24c5c2c105921faa3f9c2b905861fca272c3ff0a66113c2724275872a09d4127495b947e288c2118a3c8eff0f8c1ce815b07e91df61cd839f08fd110e2218a0b13b604fc5174443888605040a589be888727340a289fc855b020404682ac81bb037422181c08ef7))) (q (q (ReplayFast.packedGroup 6 0x7f4083823308f50f6654d815686e70c8c04a80a886d30da41b943c9843608643ce43c7952a2a92101c1b1040103664ea8a371476080c25f80d88787111c04a855887770e840af80e0875705541c743a583c2192a17cc2f90675077e1c986b903be1a521c9c1e103d21ce2048c4370ddd01b60368090871f012402d406980d213ea1c6c4b707910bce5088a010296270a176c2ed05e6174c2e887550cb50bce17985d90bb60dea179c2f3086e0e341c7806b08f201641c9839581fe13fa1c9c0d106da032c1bb85bb0b7e07041fa8217046608dc3bd438f8b22164c1bd438d84420e262e385c906f7087c186c37b01790bce179830c86f702fc0238726861b088436f87cf03c2145a179c31b067e0b9c1df85610a4e0d3415a82b905e6136c17dc59d0b3e1d542fa42f38442171c2e4864d0f9601bc18680ba85db0bb43f3870f0d920dec3de82f30a4a2a6c22382fb07070824553437b85da1b2438787e706d70bcc294845306360784395435f86c209f21abc20904750cce15782b304b60b72161c2c30ccd0bb6176871f067e1a34191834f0a52114c18384ad0e150c1e04c81e10ee90bb6256830705d90c2621b81bf05ce04bc1df83ad15150c1e2568323060e111c17985a50a4a2a6c17d821b0f3d0c1e3e881e104320a0217dc01509050bce19f8a8e85db1b842d286ba83230b141d9819105de05a213bc2ed042a09da176c18903161a6213bc4470dca1a641f7827708610b860c5822e85b70ecc1da861885ab11f43bf81c0821f062422384010426043a15ec4030e610ac610a825f05da1082145c54b08cd095e03d8a9b04ad0a0604c898884ef151c2a48a9b0a0a120c13ac32d0665097e2238215045e1cb427583370ae1095e10a823186420cdc540420780f62a6c05a8337064107e619181e708cd07de162865083e7273c0a989fe83ab2304476841d11f1074e1f7842c80ab015400941cd84920ee452b41c5850209ec0ddc39504a506be16382bb0ced06a622381a587fe121c55d873083270c94166828c83230d045528249090215820c7c3ff057610b20bfc2d102f70fb41464179868216b20b9c3b507661a420b8c2fb12b505a618a820682c7262c15e415b858226a20abc44f0a69054e09f846482670c8c12b40d981860362096c2b1055e097c14541298916110423f40ff81f603fc23e81bf0001047e1a280fa820b049407040ff86ea0dac53240fd87fe102c2e040b385e602ca07dc24505c20cea078c12701e503be083820081b7079c3ba402781b6070200cc3c3078d005619683370975000602680f101a608f42458001004e03bc0fb80f1009a0d141a38019002a011c3f7812c803303ec07780d3009a000400c83b7043a03f4426882502e6219a07ec343068e1bac3af87630b4a1d4a00cc04d01de00041a2841300321d6c0d287608033006444d88c502f220b207dc0f101a6013411c40f981f203ec44f814b10dd03ee0a080fa81f322d44398145113503c6000802701a607c40fb80ef809a03fa013c04d004e210c07c884c804f034c07781eb009a009a077c04d02e103b6005805a81a7000406a801f009a213442a8141029e2124083886480eb21540a78864809b01d4026820903fd013602680d3104901360268075000203b43ff837b115223740ba81450292225c44088fb02361de2076c7ff10ce21ac07683ff00ea03543d4823503fd03b606a83450f4608d442b404d80ea03540008345003e013411a80ed0eb6104c099876081db1ffc47f81791155013603a88a100020d14076875b0ffe01343b040ed868a05e420988e280eb000403a83e30ab901d603a81fd036a215c0948001068e03b43758aa70ac503b6000821b154e0d1c37582170dd901d64358075000208d40cd40d3868a0d1c4eb407580ea048c1af80f080eb0d1c03a835f044a07b4069407580ea08d402485ab08f501d608f80d50002007c0fc81c100ea01242d580ee81ab00041a3822701da044c07e80d5044a288c06980e9009204ec1ba801281ab035442a40fd81da03f4082412990aa21940a88842822703440678200820f01242d540ff909a03fc42a4103818a041a076c0ed03da089c1a38225036207f2076c0ed01fb089c000819a81df220c47e815111c103b60768227036203ba07cc10b1019009e013884c81df0d1c07781fc81db0004081811301f2040c08981ef044e0d1c23680fd035e03b2089c1ef000207dc1a18347109a062c39d86970e9a1ba404c831d042a113c2aa410f845e11d42434103955a089c1a1849081ff052c42140f99132231c07c81010206220c41180df11ed03ee09f887880eb11dc03a40f586ce038206ac0d510ad03ce1cb80e081e30d1c13980d3044903be0e6822481db08940fe40df872e04a4070407d8356089203cc36f07e9009e07b884301f20434422802710c101361ff88e2804f0eac006c02701e900060068001009a01e40dc80ff01ee0d1c07880ef0756009c0c981af03fa058c112400d8002013400681eb00fa03dc4288115022605ea03ec001009a00340f580fe801b01f403c80df0196000407b8aa7144604d409b80f301da003421f827681e703dc0798371002501f603e80d3860e0c240e981d103f2288a03ec079060e0c240d781bb03aa288c0ad847c80f30134000807901f2210a03cc001009a211407b807901e2) (ReplayFast.packedGroup 6 0xf444d883b307721d340d9869684af2a6c5558256853308544d24295852a02a41e983490203000436540d78202035a14ac45b016201f4083849108f509de1da818d085d07ee06880cf03f508461088aa884c700043f6425b80021f820c0c2cf0d86060435641338f6e04cc3f040d9858a036212bc72906410566115899e81eb01240ac80f50275090600085ec840f012c12641f7856e14020f2c5e5031217d20d9c31b042a111c04a8257002a060e2928a91061d038e0fb847c81bb05641c740638a460e3201bc49108f10006000803701c6028c06e81830bde111c10a85f50576069403185e483070f4c0518343030606cc2cb86cd088e08541ff84870afa13c402c826305c21a7a0d9c0a303060ecc16281b283a7062c0e941b380b209da0c1c3d30da61b6c14382b704aa060c285829f00c61ac20c1c3d30da60c7c28a81790dbd037605182410bea111c10a85f1062e0a542f581b30abe060c0eb81db03ca179c2f081ab01ba080416982d5075a10dc230418384b60b3419285f1062e118c2338437075a060c23e41b3888e2a6c10381b3090d0a5610a83b3058a17940c483a484c707940ed81d702261acc184869084830164168828d05ee02c41b740e3800200dc05185e907a61afc36483b3058a038c36182d102d21b12071c6c907a61afc12a8287058a0ecc1ff80e300b20fbc00f41f787d60a520f4c05906dd06461f4824c83070b4c1cd827882d309240c14133876604ca075c243099d028e05180a983ce025419180a784ae2a7a051c0a3064602a405381d703d2078422383d30c2e190c07581ab154e148c06e8201041218dc16a8401086e121c2308579075a143c16981810ca9029e05480a3088e0f4c04a832301d6114c05340eb8aee0e343218aa7041215ac31b40a981460f4c32d40a38152028c07586570ca2078414c40eb83ee0254191865701b21dd4255845304c503661a083b30b5a05a41df82ef0ac22a92051c0a906860164120801f07de03ec08980d903ae07a40f080eb01461cf418487b481470d0419182c50492028c42c85a281d703ec3a083090f7103660548059003e0fbc19180b101d60d040c88447094210dc23e828b0f6a086406c428b835603ba075c3ef06461f641d982c5088e03ac145429986820c8c2d685150c860e0c0e640a98152196a131c1cd071a082455387b481530d0c05481d703d2078407d81130e860c243de40a9812a0c8c3ee87e5088e0d04124826305ca10dc28d851d077e11f4284849d0ac20fac054846704de0a621b7c343060308c403e42d3859a096c192856c81b7036c276822e836701741fb8a6c8307269c18889aa826b0b443b240eb83061e92048c13f13c100de00080910d8e166c2cc80370366075c0ed81e50d721a540d580dd004e080421f8137026a0de4169845701d607420d9c1b30d8d00de04880010d8e0c0435c81db089200da180c0d50b32166c0d582010366075c0f2869501ba08c4181830105c6074407480eb06f204e609c8012846310941e041b38d5e043c37040db88a6036a048c36f0122079c00080b108b608c411281fd0362124451c40d9844a07f40ff8053020e03640d9847c86df0244553820904cf079c04a8775039a12aa048c00104ce07843dd8323154e06ac1048201020e1f8c0e6847d0a2a0242184c1ab040205c402c84ff06120f04074830103a10c2602982d284cf00043d380950646086c0e68a9e80fb080403e81fe806f1ae404d80b1044a268401b4231842208343ce41cd80f62a6c11841818576018c15e4173862e1282000c001039a0dbc2468359064a116c184818102e61c920c0c48d06aa0ad41ac832503e2099c11d8181041217ac1d983a58dca17921c9c1f1032a08f21b7c1cd03be0d64192848d05ee0d0c22d826707260f444d883b3076a263c0f084ad0e6d0c261d28308839b0d0c22d830906de0d6424682f7064a0a0436f86d3072607321b7c30906860d6424682f7064a0a041c983a5008219fc333836f0c3d0e96246808d06a90e4e0ca845c86e709042b441cd8d2e0f440e6436f849200cc496430983be099a140c77d049d099e246823c800300040efc1b107b505c600584fe82170d9c1b783ce8003042c0008171046a0eac23c81a3836e08020b8c3ab03fd042e0008199021612b40ef410b8002065c25680530792036411a88d911ae117206cc8cb119a100a000c0010be6000436e822705da099c223805906fe1a9c35c86af07de060c0ab84010aea15dc2bc83bf0a461534377818f08561b6422f8aa508ce1b441d683b5059e05c42108694806f0fec10c81c8800300041bf83a50472099c10482810c95000611382ed04ce03fc02c837f088e014c06c847d036e06fc1008001019e0f041db84ff021607841c987cd006e0d04184410b91a222bc20d88d281b308f41bf844704720164104822707d611dc08383610402068c0da80d90216117c0f0879d0eda10040c184870d1e10aa085c447012a042c0c88373096e15dc2838483090e0cdc13a83f708020ffc05c82b50f561ebc02e841486e70254291845309ba119c1b981c9075a0ed4018812f0e71042e3d987cd0ade055a06cc0d903c21e743b6818312fd03665148a37140a0fb44ea814102160362210c03b06bd107e223856a883b0db41bb83f488070f040ff43ed864612bc1b943db8402)) (q (ReplayFast.packedGroup 6 0x10cc21e85430a760a3c1f7896706ba023408c805b0512240a073c13d0742038201fc0d5128206fc06a894112c6053c4ae812712d2046c4aa83a7003a2594092890301ee04a44b6401d81aa250409e83a3003a240c08283b6803b00fc4b080d512820074098403f81aa250409e8a7702460eda00ec0d5128204f453b801d12aa046c1db401d803a0e1406a8941027a29dc07b801b04c206d44b1895f029e071c4ae812712d2117c1d3838d01cd006e06a8941003609444b2401b876e03544a0801b024e25a408d8955074e00fc481812312c203dc0948131837e25b2094c26d06fa117c1de8539036a14b4098895e803703544a0813d003603cc4b4401b807e240c06a8941027a29dc4b28017070e0edc1f5826d037e25b40dc89610232117c00d87450252068201fc03f076f25740a78962807f03544a0813d024a022401f805a80370204046893512ce006c25282ba876702340ce43a59282253c0a48948873f0e7c06ac15101a90e7e4b5814513310e3629083bc80970e3409e805b108e2124025438d827a016c1c68141109a212c025438d90a62154025438987120e344b5814113310e360a7814312c50e264ae897b029225d21c1c21501650dbe10a80b30c210dae45788ad038e221a1a6c41b084623c2123c4470415025e00d80970149029e2468354806300c438585c70b92091a018c031014e268c3e940a7869a029a018c36b069a124435d834d0f7a08541b587d105c21f3c530833d0a4e0efc1b781e30e7600c43e4436f8fa20b8418e872a84bf02540f3825e86d70d342e385c9150a1f4c053870b048f1d5432640a78f7a029c326403183ea1aec04a831d05ce021417280a5086e1f14123803086a30f94126434d869a15443e9434d869a089c17687c8869b123c3e9834907121c2c00087c8854f0a9c2094337926629741368a58866b111c2434331942609b448c432184da2792132c2130816111c132421188020cc410842ef821e074a0b9c34102e50b2e0c4864080ef18040008652809f013c03b4207840e0cea0efc40108161e2a0e9c75f01272a143b180930c45054e0e9851f02a627e20e9c9c713ba050c4dc40b983be1a042f881d30cae0bbc10e864903c218f410482cb0172157c26d843708f10bbe0e9865705962ab411d42cb83be1a0416586490be2074c32b858f0b1a123433e866d06d60dec30442cb83a612b432b41df9346074c245865681732a6c165872303a6195c2238321090e0cdc0ef86490172182410f85f1156a07f20efc1d30cae08740ef8a3881731c8c03d809b04aa05f405c42cb83a6195c245867f083e1a020e9c2cb03a60bba198c0b309d5074e0e9860906922a1434080010cd9074e0e983350cc5074e54286810cfe1ccc324858f0b1a0c940c9866d051a19d415a820f06620ffc086857900ba153405d81d3013a18b402b8012866b2a14340867f0e66192422481db154a157c54d833188920cc216fc18905bd0bbe2f883350cfa19b419f831d069e149454d867f0e6619f4304801505dd0cd633e866d067e192422785f1063a02640ec834f0a4a14c43918a9b09e2072c243822f02de18f2198c20b0c790bbe53e863c859f07642ab42cb842618f215dc28f04d608fa151c13d07e90a8620c829b059500fe005803e8513002c01e41a78866069a12bc1d90b5d069615d81a483530e7c127418d85120aca0b6c63f031a18da086c2bb035101b6167806c8213042408641698702040c11f84f50991045642d885d067504462858a9b02d1039619181e708c50086010816d01c904364a18947022a2532084c111021a04244c6411192f204444b94255889e072a105c2130ad505fe1058aa882d30a8c15082ef087101be037817e817b095c0ab40938ec21d641e98757058a0ecc34c80930eb60b440b44093863e0b142238255026614440498095041202f437541698eae1d640b4875c816b085454d807b01690af615d82bc861f0c4c34e4179862a05e205bc215150d02d605a80b7066e29ba185c525016701ec54d8485090e0cdc0594309951a0292170c4ab08a601ec29482e0806300c418543018436100400a84850af60bd655584b905c32a3c1978a8084eb0c7404a8219089e150400a832f061d096e1c5801706c5095e1a8857a839b0c6c12b4183802a025418d8447039a060a02fc05f08120d8a0f4c2c704e9061e27184c88303061c3724133858a14cc1ff828704aa143414e833105e9018e0f4825b014e116c03186c1088e0004163834906360d3424885250a5211e42858523086e29d423083ad0766060435f4063814e0a541a183d301461f5405385cd0b9e0ac409980630f6d0a5622d849110d221ac02c845c84b7096c053829484b7029c12d42b183da0c220c0c03b030209f214ac2ed0fc107a605381e906920f4c00087d50e7e0f0c36041e981a6116c058849110d207a212dc34904b507a602c830081ab051c4b140a783d20a5406a80a703ae076c0f380fb02260c2435b82e10d69029e14a8059014e0dbc1d9833500021a840c582b0866b111c19a436f8dbe1b5c170c085000105660ac898084af157c12b8566814f025405342d389d21332166c0010e8d0a7e29784ee83d30a7c16681e90692000434941e988b60a54130829f07a20ee442f80b103d10b360f38095052a029e18f80a6853f0a54130845b0922) (ReplayFast.packedGroup 6 0x40436a41c38c7200cc30941b9859a1d3a0cec0010cdd064612085f68007000c4cc4185827a06720beca9b02db055c31b41538356009a088c3ff0221024e38d80930e0904b60c2816c8207064432e406d82a604b2030c01700d9017e030805e81d307ec186409b853605f408140938816026c049406f8486091403740a1814203a40e841a7842617f20cbc43b038106360c682d681fb076407e4195856a153a013c43b004d06461658686831f0e6c13e4181876a06020bfc33305b105d61cb83a108e101be159806e8083010448f41118582044207ec20f063a08b407e82ce82df086c20080b281fb0cb414f404f80a20cea016c02d05fe0cec07e804e82d325b44a8813f12fd021e043816f028a05a20b7c16f13b105c60f880da82df021c0a089ca82d3282409f8a2c82bf057c0b48145029625720b4c943028225020afc94912c604fc4ba409185e6057c0488a3282bf16c40a089d082a7090c12282ab00dd04ce0a9813302be05040a789c082bf273c0a489b48267054c28f815103e504c609889d3140604fc5104131826227dc0a589b6826305140a089c48247043c1ac40bd832e06542f08195032e160c2c080bd06f617e205ec195032e02f430e848f0c42000430d40bd832e0654309861f063a02f42fc80b9067a086c200830b069d02f60cb81950c26187c110861b0246185419f80bc825305540ff41238c3e0b1c30d411f8e4e127c009407986ca01e208cc32904f5035e0b780d6821f0bdc17c406d851e01b2081c3a9107e0b4c20640ff86ca0d9c2084085810a1d1207ec34505fe0aa419d406d80da09ac27b8513054103ee10a821081e309b449740e7823e01ba036c3870575004601c806c801f004400740e382be03c206dc1650ef10146028819080bf101402f40d981f60ac206ac31701b1003e0078170813f0ae433c406f86ea0dc4207806f01f603f443340938816084c243408f87fe26ba043ca0913f6052c4de406f81fe162a035c39f074900fe39a872e803707640bf400d80d60d1c07d811309fd001e00d800d007e001c2dd85bd0ea9001e542844f000e01bc1a48087091a007c049820f011d024e0ed8aa50abe2a6c10581d2810f2a14003806f15120d5417e809f010e024a04fc4b5011d021e15a8087153a007a04dc5790a1e07da047c7970f1a13943c4403f801a00fc542848d000e178c00f86330c62083c05f84010c4500fe54482f706861172006c01b001a00fc00f8a850ee2001c312806f0ede1da415f80870ea500fe00d800d0c4a12341a4806f03a6104c0ef89b2803b078404c820f01b5006e0068007150a006c01f86fd0dda1bec18f84490de6007400383550d120b4404c81330de90076246801d003d00fe01f8a85000e09843c4808f003e12341b98790811f2a1435587710f2e08340ec8211012500fe0038349063e018c24686bd007e026c224808f0d521a8c09986a0811f11240f085590a7e263a01fc0010ecd007622481db154a157c54d820b0dd5006e542801c801b003400d8a850d55006e01f801f0442006c344403f8692074c2f18227000e018c3548689010e01bc15f86a2801b00fc542800d011e1bf41a481d304261e5c20080b30a2a2a14003879102f21e22047c0070692074c1098227001a023c03186fb080202fa047c34903a601fc318403f801a007c24681eb047a00fc542808f003b0d2400e408f891a0d5454280070692074c1688199011e077c209828107a20cda006c00d0b7616f43aa8630801b088c1a481d30802003415a8499013e007c03f8007057e18cc037878c817f111c0f383c70669021e10982de801b0d240e98401013e007c0c4805d001a06740378087082626ba04fc48d06aa0a9c4d9407f83ce043a022c383152d0086107842703b2184200ec5fb003a18a2003c0210f06008434f8007003e0d24542878503ce0bba010c02107a6178a010c07f064a001c1a483d303260a3454282b50c5218ac3198001088e0ffc2fd802115360444243805d041202fa010c447003e079c143855f0a06151c0fc80e5086e008419680e2804310dc1d883af003e0ffc13b85fb088e0a1c2c3858507960a742bb857905e2096426e850f0e62017405d80bf013e082431281cb039210cc01083eb08f900861ff8287031e062401084c909961254254804507b901fe1e98630800f001c01fc32506b10076000863280370d24350848f00021aaa003c349091e1e1400386f100021e02003c5b30b6a0dea001c0d500060fac1d24003800e000c0a48a731325003649b897d054e25da003c0030286052406a83eb027a0e944ba800701ee0494093811b120a265c4ac800d02ea24e4023808100b500361d3826d002e0e1c0b4810307de1fca003c3eb01aa0e940018149028625d41dd899d027a03cc4cb81b9036a261c4c2800704c209b448280890081001e219845f0292050c4ba8387027a001c4828089034210f44cf82350aa62644259807e800f117c1c380170232001c11f83ef087a135c1ae400789f2150c21e400381aa250400181b912c1000e06a89410036098400e8965070e00fc073896d027a03cc070896906ca117c0da895f086610f42a9855b098e12cc270800712aa048c11f8003002e069c48181c30019048e06a89410036098400e8965070e00fc073896d027a03cc4b4845f12c6053c4ae81b512be)))) (q (q (ReplayFast.packedGroup 6 0x1a0b2c13d050501e609e807882c704f42734161827a13ca0aec13d0461055609e8368829b04f420e414b827a0e3a02ac055000d037e09e80de81e704f4079413f827a117209bc13d14ed04d61f880068267059400340e182c2001a06cc15d000d024e0aa800680db04dc0034069827a038202fc3f3000d016609e83c0804f009c003403780fa2a1401b405780d201b201bc0370272196c343807d0686016430687330062076c2fa80b90646164431f84470ce20a44110817300ae10dc0688013019211f401680230cf20fc40a58265049a199c1d6810f04fd016610a82670be900de03e8139006e1fa437183d30ff6200c403831500b21c842ee834302f2145428e8427093a00c439580d903c61d4202cc5dd016d00de049805900be001c05b80cb019e00dc099409380c61a34387871d088e079c38c83d30e2a16841ca813f026a024a0a5c2b704920d0414985070a3205e209fc24906820a140bc81730a3610dc28481ad08f904e6050807d80fa04e4400822705da268c4044139900201f4113848b038d02ae23d847900f20da41f183990155047e20589ae80fb176403e871f016e1a0a03ec0b1023e2024220807d020e11f208fc001100103f6058819681d307fc0fe8107036e11f2073c84701ce050409f887681cf22cc0a2887080b7022c144805a81af03a44cc8949029a25d2038c0e700e10066073801881a3039c0f940c981ce047a063c0e708a101a60738068818b039c186405581ce0152061c0e7078902de07387548157039c1bc401381ce004a050c34300660d6424682f708b9027e06d8388813302644f78145143902660a88149137d01be4a9814512dd019e04f81af00ce0b043374067835e19aa02fc081011a05ea01fc10f051900de1bb836d14c9007e0b38133000d003602b800680130164003c14b00121ccc055801f000e00dc04c800d0c4900de004800d0bc5002600480070156007c34480990dda092c21b8180802f096c1724009800e0c4c19e834f0a4e14142a08009049610dc23e83eb0516001c01881e90ecd002601b80ab003e08540038313067a0d3c2928a9b0906030c06b844b089a02dc05680af000e0cf418980ab003e15042d4834f0a52114c29383bf0a4a02d402282e50d360e2c04b8163002e017c0048363094e101c033403781ae10dc055801f042a001c189833d069e149454d8483088a00dc02283f7016a01740378527077e07bc0688ab309be043c0f781ab038205d401f80a102720062061c037000e0c4c19e80ab003e150406180c5018e03242d381ef0356260c4ab894512be2614115827312e1035e1258006806f001c189833d069e149c1df8037086e0c3a01bc0ab000e0d2401b409986260cf41a7853109e214a4229852515361c8c107844f0132121a055c4ad0156001c189833d0a8202f406b852908a602ac2a886fd060e1a2206bca61000d02ae3128031000e0034376869b06021d4a003c00701fa18bc2db85b90eaa110437c80ab01ae007a07ec795030e03f437c41878b6e16e43aa862e815702ac3ca80fd80021e1a055c6a7088211f43c980ab03b20a2c3b640d7891611e2055c0fb03a500660fa801881330c7404c81d901fa095411780ab040a061c06b41ad87d60a5a0a5c14b000e1e3a0a5c14b0dee003405c414b82961dac13a86a4832f06ac0f7844105aa01f20a5c14b0f22060e2208181851611f20a5c56503061a92074c0e9029605444bd40e99286053c4a7403380b200ca053c1ad0dc501060ef866503921a0a019c5510066010405e80a68083010405ec0e701d10106019860f0636111c01985fd0c1a100405e8605042e0102053c21f0c1e182c30685fd091a0d5c05340338aa200ca094c7770ce500ce01980bd843e0874094837e814f029c24682b5030202f2019c0b1032e0d2424685730065065e1138219032e1a1432782750bed065e058819d01621694223864b0c6a0c6c200822d090e15ec55587770c8d00ce0c88033032d0866119868683bb15ec55587770bd9065e0cb864e806702f40ee839307a2087c0198a430cd20b6c3334041867e0b1c1a54033843e02f41c981dd0066010205ec21f017a08f210bc2190bfa085c1164219843208b20cec19d0c1508ce1768670843f087c11f823308f606dc077423f8a8a087e23e8479046605740ff404f8686064c02741b983721b9a074c21f01d108b631a821b0bfd06b617686d6832f17fc000864682c70c7404a8309151d034606880cb032d056e06887348277056c0b14117810604ea01ac117006900b6182802c803306b400c84708443016c2148047060602ea106c367079901de03b865c832306442ef419f841a067a04fc09f0d05058e0b187f710020adc402419f9496248c1368a4682b7262c0ad413b82ca126a014c13d0275009601280288337066c02c819e8423277c0a38a0e8387070c2f2420d841a29241378920841b09a4135892483f307e452741fb9216249c0a3891483ef07dc52641f993b6051c50541f79412051c4ec41f38e4e02ea0f5c3d7013500d6136803483c30f9c0b5c1550ab900d600b8381006a14f40b5409f813e19c2082c39d02c204120efc1df058e0b0a0efc6710592197a0e8c39b049d04b6113812c8203040434541cb827a016a0d0c13d0341056e0ad87f1058a1ff20e4c2c50cdd071e17688088203) (q (ReplayFast.packedGroup 6 0x60c18c834100fa150432240a38012180a000c009001a044c16e82d706922a1406486690c06000432f4057856a0fac02b401d803a1c5c01087c6803b01fc12f801d0e1101fe003807f000e1c3400387a1014601f435f83010fb9028e54280070faa02ac38686bf01461f7a055c00700ff194400385cb016d018e0558063008601fc31c40ab800e0a52031c45b000e124403e831b08f2018c21b81e7155e073410987ac814f06fc06b407d800e1f6c03e87130cca175c05b407d80fa098c3fc407d8da2199400380b1001201f40c58021032e1f0a043c007030901a633080690fe2175454287eb0fea000405b871080d317540348711016e1982034c0070fae1b340d982750fea1efc00380fc80b707640764057831214da003c00700b501065258a19028a27aa01fc03f142e05144f4403f82a205244dd403d87360a8a008c0f901ce05d2002c011000a034c53d400580760014046813507c6039c0da8200800b00ec008813507c600140ba803d02e6039a01ec2ff07be045c01e818c80770f8401f803b0081012e05b8032808301041b083e100220f7c295813507c60ddc1b380690096014c1ca80eb00720464085835e8097019c0d0808680770f841ef80410a5600ec0338114807701041b083e10022034c1bb8053007603ac13d82f7067501061ef8377008226541bb83df0022015c09a80d300820f8c53d802f0095015e1bb83df026a0f8c0f680418276015c020404785ee0162011c04700450286190890680eb07541a688bd082e230a003c1f9014201d4425884d0092016400340758142012400381a7014e01d402c40a790c6053c42940a183f2001c0088388813b041c06b40359326266c482899712ea00d449c4077844a06dc0fe400b8172028432e809d00ee002c05c407786921ccc5428076813b116c32d8491008611e421b809d0e66190c26d817d0abd027632c80430c020c0431b400b814219743218589014e180406282090156027400580bb0192017432a865b021a194a055c0a70c0216241a3801300660032053c043016209d403b40a180860c6454280a10cb21494293833d15360efc173865b086e11f4145816d0c8502865428659067a010c18c834e812307ec0e98151028a247203cc211038d01be0fc818480cb04b40c480a68087019402185e90aa217dc18d844700c601bc2ef85e5043607742b54065808617a403785f3091e0642021c22700ca010c03c8349010b1244434886b027d01e60378190808701bc2ef8a85008617cc05c833d06260a2c2a085e680df02f40374065800e019403c822501d101960428455000e17a42f2821300c6079439984010bbe02cc1b7854700ca075c2f98327091212640ca8472810b001c2f485e50bee018c3998247153601940c84079800e01be2f485e500de018c39985e707b20192037c5f3006e0d0c2bf8733150a179c2fb82e903b617940ab85770af2148c2878aa50bd6064c2f785ed00660af4006805d01a101962928a610171008e011801280b7004423d402f80aa03840e48105023603841ce803d01960bfc181816100b60e54040802e80b70bfc0e5816706b60b5c512885a80ab06fc23e403d94e600f40df813308f900f606582ff05ee009402a814301ba012401e80830116060413f811d01e5015617f82f701c609fc13c812500b500f606582ff05ee09ec13c80df007901360068012807b00e402a4011800e00440b8804d046e00f40378199011a02040a68079035e02ac05080ff055e07b409d835f00ca11ac23c406f8022013411b899f075605c4037800680a3243c0a2891a807b00440268007011204ac01e404d820e004400381f101b6057a008c011004b06d40774011809a041c003802502b603e40738051002202dc0ba40518122001a026c04d004a08d423c404d847207e411d402588ee009411e404b809629ec45d81411149012e4238141117100960268477020e0e640038161037e29d401283e114f6048c08782ff11be211c0a2804b01120234156827b027621f2025c16703de05fc43e4025835a001a008c01103f2012c0034011800e07e40b480530142039c07c820514ce05340aa848b072a080c09882390382073c53d833b004a0a8c02883910022110c084812f08be06e43a480850e95009601c832b0049073e0e78458840b007c0fcc23501d107de007816483eb218c420815110a507ce49889250292246a0f7c2b500ce105402041ed92ce26540a2894a83d3252c4d681511329060618182ff0301077e0fb81df029205444de41df943605144f641d39212052448841c9873a01a20e3ca1f14a205144f941af87c211e40d6c399054503fe07f8160813302640fc41a787c6069a076c20f045e13ac2778a9b15561ca454c405180a21dcc00f40cd87c60a8a01ec0ed007900ae066802a834f00a4003415383da054a0c3c215034d050e42381430282052446041439166050c46d4181805e004a0bdc26904de245c0a2890c82bb06ac19c834302ba0802015c0470056004a0bcc2a506a104e632c82c70cb5029e004861280c704f436b82fb0d1a01f419f80630062150418986de80c7060c03186c902720d2405340638dc6089c03185f4827b0d2401b40ab827a02aa0bac13d0851016e09e805a82e704f41d94033827a0882003c033000d059e09e849a81db04f4076415382a6) (ReplayFast.packedGroup 5 0x3613e819f0001001e00a8349150a010c00b8007006e079c00c8447001a0004552855f153602e406a864702ae18ea006c01502262a1400b8019088e0d2401b8043000e079c1918343002200340c9801b08fa10dc0db84630402157c03b841300da024c0278a9b01a20b8c03a801f0056030c0de806506d5006e09a80d9040e08040d8884e803300545428349006e001c00b80430e66111c05481870bfa091c20085770af202fc291854d000203941928193086e0a34303805708f90056008801b08fa036410081ab0022006c23e80d9003200540ff40198022044c00d847d01b2013402f8135001a0d1c0688073003a00b4011802b05b21dcc0338413040e031c448810f120e23ac4238177038a00640e1401b8882005c05c84370036092c0ce40118296068c23e80050546052c1ce80870021007e10586348037010c00f8437000e079c191801a803f116c00ec01d08f1006e39980b9088e118c2b38aab0962298412b864a802f006c021813d0686011400f818b002e193c01080330c1d005e00d8017003f007c3078027089e1ccc3274027803e183c00d8595001a034402e8673018a082409e81a500e219ea00fc01b0086011409e867300b6190401080fb02de193c0f185150c4202e41a0831902a5006e021801d00361a1c342805d003e19ec2ca8641060201c4307401f85820444018401b8d0e1a1402180270a6213c4022801f0c9e006c320401f80861a1c34280270a6213c400f804500f6030414c860e80f70114104805b045d009e18e8128803f010c342801f004e00c62928352804f011402181d90c9e00c4104807b0446010c02281d90c9e078c31081d70c1e009c0ac401f8d0a1a1c163801e804f1a1418e8a81065e0d3c0d580b90a4e021c1df802680632694114899e803f007c0f38672803f01f4018400b8112007a003c007001501de003807680fb001c09c4069800e05ca031c0070335016e00381028097001c0694045800e1972018c0070ca500760038490802b001c112400180fe000436780150d16007403e80630c4e0cf42a086d503061aca00ec349150a040200ac001022602dc021400180fe0004018818b00960054542801d002f001c069828b02ba11f419d81bf03e90056003807f000200c40c5804b00fa021418e818300b61c243e085c50b86085404a82e105ea005419e8a6104960114052857b05d6149429383f907fa120c05680af016a0efc2258097002d00c6025807f0e2a02a43fd8a85030601f413a80308097001c000811301a6012a000c113001a002400080a3019201a42098a25011e047c3d640a38012197c03f8009014602a433480b9150a))) (q (q (ReplayFast.packedGroup 4 0x12c02980cf072a0974023827a8047008c13e402181c629cc13e401b8546058c0c74017866205240788a528027004c1378269121a05444954013802205444f389f1121e018449d4011926209ac52a400d84de09a44958149122d000e00b80210006038c0064003804200440f0801300060e440b040138042005c00640118042005c008800d80d20032008c021010e0084040808d0036004407b8121020e2664013801312521064491402780360084046801102d60f540838999024203dc04080171336009c523893f13ea106404d402793320204046899500c224e200dc01b0042009c0438017001a0e4400c402780d2008200dc9490042266403c81471422006c046806e803726640a38021002e0244504801b0102021a00bc017004709c412940178736005a010c021000e00641ce810702bd008602a80d6803f0834014401d80960cea009c9131252248c0f589008023018c004801f00420074067809d0116002402981370022000401c80128043027c0af401f80c6002400f815f01b6000a00fc063003a008407a801e8043002402983e310a621540108083067600f40bc8034804300341af81d0803f035c004401d801203cc0af80d70722033200dca0700c224f200cc009002f001415140158736002401d82a2802326544c98269132d) (ReplayFast.packedGroup 3 0x34008800e8003000c020827d00020cc40a280a0802300840008251002e000a007ca1914b60524525400d81c6077a005c007001607dc006800b003600040078391073602240018011002609ac4f381451429004e0288002802305ec001400f8032002a006c00b073a0a8c1f0802f0039002e00d8001001e002c128801101e60224006400b8002002c001809104d609bc04c8311007d00460938125001b000c00681f3002209ac0a48a14801f004c007801f805e012c02c401380360004044808100920784001847d0352004c23d8469003d006e15a80070112008c002801a8047001c15a80890042008c0dd806b0112)) (q (ReplayFast.packedGroup 1 0x57a000c087011a00040248003003e002c0f44003800201240b24001801601a40038089000600140b18019002a0e740004003800e0224034800b03be) (ReplayFast.packedGroup 0 0x200240034001800e000c23e8001014d000e012800103ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14606 : (runProg 6 (evenMask 217) (s14606,get4 s14606 0) p14606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h63 h64 h78 h80 h87 h90 h93 h94 h102 h120 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u78 (R u74 Z491 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have good : Claims4 f s14606 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5828 u102 102) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R Z7577 u64 64),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,(R u63 Z2796 63),(R Z4774 u8 8)⟩,⟨⟨(R u70 Z382 70),Z6340,(R u70 Z382 70),(R u70 Z382 70)⟩,Z1888,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z4891 u8 8) u106 106)⟩,⟨⟨Z995,(R Z6739 u94 94),Z995,Z995⟩,(R u107 Z2233 107),Z3653,(R Z5225 u87 87)⟩,⟨⟨Z1201,(R (R (R Z7342 u16 16) u64 64) u80 80),Z1201,Z1201⟩,(R u49 Z2525 49),(R Z3986 u8 8),(R Z5473 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6024,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1604,(R Z7643 u94 94),Z1604,Z1604⟩,Z2852,(R Z4796 u8 8)⟩,⟨⟨(R u107 Z558 107),Z6420,(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z2020 u47 47),Z3353,(R (R Z4958 u76 76) u102 102)⟩,⟨⟨Z1022,(R Z6849 u94 94),Z1022,Z1022⟩,(R u43 Z2251 43),Z3719,(R Z5307 u120 120)⟩,⟨⟨(R Z1253 u120 120),(R (R Z7372 u16 16) u80 80),(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u113 Z2557 113),(R Z4238 u120 120),(R Z5542 u87 87)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z6234 u16 16) u80 80),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7759,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u126 (R u90 Z2985 90) 126),(R (R Z4823 u8 8) u87 87)⟩,⟨⟨(R Z776 u77 77),Z6478,(R Z776 u77 77),(R Z776 u77 77)⟩,Z2057,Z3493,(R (R Z5013 u76 76) u102 102)⟩,⟨⟨Z1097,(R (R Z7294 u16 16) u80 80),Z1097,Z1097⟩,(R u45 Z2334 45),Z3806,(R Z5376 u106 106)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),Z7419,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,Z2654,(R (R Z4408 u87 87) u120 120),(R Z5674 u106 106)⟩⟩,⟨⟨⟨Z318,(R (R Z6276 u16 16) u80 80),Z318,Z318⟩,Z1837,(R Z3073 u64 64),(R Z4869 u8 8)⟩,⟨⟨(R Z932 u66 66),(R (R Z6600 u64 64) u94 94),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u109 (R u107 Z2139 107) 109),Z3598,(R (R Z5047 u76 76) u120 120)⟩,⟨⟨Z1134,(R (R Z7322 u16 16) u80 80),Z1134,Z1134⟩,(R u49 Z2492 49),Z3859,(R (R Z5427 u87 87) u120 120)⟩,⟨⟨Z1423,(R (R Z7460 u64 64) u94 94),Z1423,Z1423⟩,(R u113 Z2713 113),(R (R Z4735 u8 8) u76 76),(R (R Z5764 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5863 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1572,(R Z7599 u94 94),Z1572,Z1572⟩,(R u63 Z2804 63),(R (R Z4778 u8 8) u106 106)⟩,⟨⟨(R u70 Z391 70),Z6356,(R u70 Z391 70),(R u70 Z391 70)⟩,(R u109 Z1930 109),(R u126 Z3302 126),(R Z4922 u76 76)⟩,⟨⟨Z1000,Z6780,Z1000,Z1000⟩,(R u107 Z2237 107),Z3675,Z5249⟩,⟨⟨Z1210,(R (R Z7354 u16 16) u80 80),Z1210,Z1210⟩,(R u49 Z2529 49),(R Z4010 u8 8),(R Z5485 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6116,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1626,Z7650,Z1626,Z1626⟩,(R Z2861 u64 64),(R (R Z4805 u8 8) u102 102)⟩,⟨⟨(R Z589 u10 10),Z6440,(R Z589 u10 10),(R Z589 u10 10)⟩,Z2035,Z3388,(R (R Z4962 u76 76) u120 120)⟩,⟨⟨Z1031,(R Z6853 u94 94),Z1031,Z1031⟩,(R u107 Z2276 107),Z3760,Z5318⟩,⟨⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u49 Z2588 49),Z4323,(R (R Z5547 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z6244 u16 16) u80 80),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1742,(R Z7777 u94 94),Z1742,Z1742⟩,(R u43 Z3009 43),(R (R Z4843 u8 8) u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6508,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2066,Z3500,(R (R Z5017 u76 76) u120 120)⟩,⟨⟨Z1104,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1104,Z1104⟩,Z2435,Z3827,(R Z5394 u102 102)⟩,⟨⟨Z1383,Z7426,Z1383,Z1383⟩,Z2670,(R Z4500 u120 120),(R (R Z5683 u102 102) u120 120)⟩⟩,⟨⟨⟨Z330,(R (R (R Z6290 u16 16) u64 64) u80 80),Z330,Z330⟩,Z1849,Z3089,(R Z4873 u8 8)⟩,⟨⟨Z970,Z6660,Z970,Z970⟩,(R Z2179 u10 10),Z3613,(R Z5204 u120 120)⟩,⟨⟨Z1151,(R (R Z7327 u16 16) u80 80),Z1151,Z1151⟩,(R u113 Z2508 113),Z3864,Z5447⟩,⟨⟨Z1433,Z7470,Z1433,Z1433⟩,(R u113 Z2726 113),(R (R Z4741 u8 8) u76 76),(R Z5783 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5976,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1580,(R (R Z7604 u64 64) u94 94),Z1580,Z1580⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z4784 u8 8)⟩,⟨⟨(R Z404 u80 80),Z6378,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1964,(R (R Z3315 u120 120) u127 127),(R Z4943 u76 76)⟩,⟨⟨Z1004,Z6789,Z1004,Z1004⟩,(R u107 Z2241 107),Z3686,Z5278⟩,⟨⟨(R Z1224 u8 8),(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u113 Z2549 113),(R (R Z4034 u8 8) u120 120),(R Z5496 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z6136 u94 94),Z141,Z141⟩,⟨Z1656,(R Z7656 u94 94),Z1656,Z1656⟩,(R Z2866 u64 64),(R (R Z4809 u8 8) u120 120)⟩,⟨⟨Z724,Z6456,Z724,Z724⟩,Z2047,Z3437,(R (R (R Z4975 u76 76) u87 87) u120 120)⟩,⟨⟨(R Z1064 u29 29),Z6874,(R Z1064 u29 29),(R Z1064 u29 29)⟩,(R u45 Z2307 45),Z3764,Z5322⟩,⟨⟨(R u90 (R u74 Z1336 74) 90),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u90 (R u74 Z1336 74) 90),(R u90 (R u74 Z1336 74) 90)⟩,Z2639,Z4332,(R Z5569 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6256 u16 16) u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1781 u66 66) u106 106),(R Z7791 u94 94),(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,(R u107 Z3028 107),(R Z4859 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6554,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2084,Z3521,(R Z5024 u76 76)⟩,⟨⟨Z1113,(R (R Z7305 u16 16) u80 80),Z1113,Z1113⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3831,(R Z5412 u120 120)⟩,⟨⟨Z1410,(R Z7433 u64 64),Z1410,Z1410⟩,(R Z2679 u120 120),(R Z4574 u120 120),(R Z5698 u120 120)⟩⟩,⟨⟨⟨Z341,Z6302,Z341,Z341⟩,Z1858,Z3102,(R (R (R Z4879 u8 8) u102 102) u120 120)⟩,⟨⟨(R Z984 u87 87),Z6678,(R Z984 u87 87),(R Z984 u87 87)⟩,(R u43 Z2223 43),Z3619,Z5213⟩,⟨⟨Z1157,(R (R Z7332 u16 16) u80 80),Z1157,Z1157⟩,(R u113 Z2513 113),Z3880,Z5451⟩,⟨⟨(R u90 Z1450 90),Z7480,(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u126 Z2769 126),(R (R (R Z4745 u8 8) u76 76) u106 106),Z5797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u63 Z1591 63),Z7618,(R u63 Z1591 63),(R u63 Z1591 63)⟩,Z2843,(R Z4790 u8 8)⟩,⟨⟨(R u43 Z522 43),(R Z6400 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,(R Z1969 u6 6),Z3325,(R (R Z4952 u76 76) u87 87)⟩,⟨⟨Z1009,Z6812,Z1009,Z1009⟩,(R u43 Z2246 43),Z3710,(R (R Z5288 u102 102) u120 120)⟩,⟨⟨Z1244,(R (R (R Z7366 u16 16) u80 80) u94 94),Z1244,Z1244⟩,(R u113 Z2553 113),(R Z4102 u76 76),(R Z5522 u87 87)⟩⟩,⟨⟨⟨Z174,Z6152,Z174,Z174⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z7747 u64 64),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,Z2949,(R (R Z4817 u8 8) u87 87)⟩,⟨⟨(R Z750 u47 47),Z6470,(R Z750 u47 47),(R Z750 u47 47)⟩,Z2051,Z3465,(R Z4997 u76 76)⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u109 Z2322 109),Z3794,Z5358⟩,⟨⟨(R u90 (R u74 Z1347 74) 90),(R Z7414 u94 94),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,Z2648,Z4352,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z6266 u16 16) u80 80),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u43 Z1802 43),(R Z7831 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z3047 u127 127),(R Z4863 u8 8)⟩,⟨⟨Z906,(R Z6568 u64 64),Z906,Z906⟩,(R (R Z2099 u102 102) u120 120),Z3557,(R Z5037 u76 76)⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R (R Z2484 u80 80) u110 110),Z3847,(R (R Z5423 u87 87) u102 102)⟩,⟨⟨Z1419,(R Z7455 u94 94),Z1419,Z1419⟩,(R u49 Z2688 49),(R Z4694 u120 120),(R Z5755 u106 106)⟩⟩,⟨⟨⟨(R Z350 u87 87),(R Z6316 u94 94),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1884,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R Z4885 u8 8) u120 120)⟩,⟨⟨Z990,Z6690,Z990,Z990⟩,(R u107 Z2227 107),Z3637,Z5217⟩,⟨⟨Z1164,(R (R Z7338 u16 16) u80 80),Z1164,Z1164⟩,(R u113 Z2521 113),Z3884,(R Z5467 u106 106)⟩,⟨⟨(R u93 Z1503 93),(R Z7569 u94 94),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u63 Z2789 63),(R Z4768 u8 8),Z5808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5832 u102 102) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u29 29),(R Z7588 u94 94),(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R (R Z1540 u14 14) u26 26) u29 29)⟩,Z2797,(R Z4775 u8 8)⟩,⟨⟨(R u70 Z383 70),(R Z6348 u64 64),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1889,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z4894 u8 8) u120 120)⟩,⟨⟨Z996,(R (R Z6766 u16 16) u80 80),Z996,Z996⟩,(R u107 Z2234 107),Z3671,(R Z5228 u87 87)⟩,⟨⟨Z1205,(R (R Z7343 u16 16) u80 80),Z1205,Z1205⟩,(R u49 Z2526 49),(R Z3988 u8 8),(R Z5477 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6028 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1610 93),Z7646,(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2853,(R (R Z4799 u8 8) u87 87)⟩,⟨⟨Z573,Z6424,Z573,Z573⟩,(R Z2021 u47 47),Z3357,(R Z4959 u76 76)⟩,⟨⟨Z1026,(R Z6850 u94 94),Z1026,Z1026⟩,(R u43 Z2252 43),Z3756,(R Z5313 u87 87)⟩,⟨⟨Z1254,(R (R Z7375 u16 16) u80 80),Z1254,Z1254⟩,(R u113 Z2558 113),Z4254,(R Z5544 u87 87)⟩⟩,⟨⟨⟨Z194,(R (R Z6236 u16 16) u80 80),Z194,Z194⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7762 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u126 (R u90 Z2990 90) 126),(R Z4839 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6482,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2060,Z3495,(R Z5014 u76 76)⟩,⟨⟨Z1099,(R (R Z7295 u16 16) u80 80),Z1099,Z1099⟩,(R u109 (R u107 Z2409 107) 109),Z3823,(R Z5378 u120 120)⟩,⟨⟨Z1360,(R Z7422 u64 64),Z1360,Z1360⟩,Z2663,Z4477,Z5675⟩⟩,⟨⟨⟨Z320,(R (R Z6278 u16 16) u80 80),Z320,Z320⟩,Z1840,(R Z3075 u64 64),(R (R Z4870 u8 8) u106 106)⟩,⟨⟨Z941,Z6620,Z941,Z941⟩,(R u109 (R u107 Z2140 107) 109),Z3599,(R (R Z5051 u76 76) u120 120)⟩,⟨⟨(R u70 Z1137 70),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u49 Z2505 49),Z3860,(R Z5428 u87 87)⟩,⟨⟨Z1430,Z7464,Z1430,Z1430⟩,(R u113 Z2714 113),(R (R Z4736 u8 8) u76 76),(R Z5774 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5960,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1577,(R Z7600 u94 94),Z1577,Z1577⟩,(R u63 Z2807 63),(R Z4779 u8 8)⟩,⟨⟨(R u70 Z392 70),Z6364,(R u70 Z392 70),(R u70 Z392 70)⟩,(R u109 Z1931 109),(R u126 Z3303 126),(R Z4928 u76 76)⟩,⟨⟨Z1001,(R Z6784 u94 94),Z1001,Z1001⟩,(R u107 Z2238 107),Z3680,(R Z5254 u120 120)⟩,⟨⟨Z1216,(R (R Z7356 u16 16) u80 80),Z1216,Z1216⟩,(R u49 Z2530 49),(R Z4024 u8 8),(R Z5490 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1636,(R Z7652 u94 94),Z1636,Z1636⟩,(R Z2862 u64 64),(R Z4806 u8 8)⟩,⟨⟨(R Z590 u16 16),(R Z6448 u64 64),(R Z590 u16 16),(R Z590 u16 16)⟩,Z2043,Z3432,(R Z4963 u76 76)⟩,⟨⟨Z1032,Z6865,Z1032,Z1032⟩,(R (R Z2294 u76 76) u106 106),Z3761,(R Z5319 u102 102)⟩,⟨⟨(R u93 (R u90 Z1281 90) 93),(R (R Z7383 u16 16) u80 80),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,(R u113 Z2605 113),Z4329,(R Z5554 u87 87)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z6246 u16 16) u80 80),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1754,(R Z7782 u94 94),Z1754,Z1754⟩,(R u63 (R u43 Z3011 43) 63),(R Z4844 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6538,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2072 u8 8),Z3505,(R (R Z5021 u76 76) u102 102)⟩,⟨⟨Z1106,(R (R Z7301 u16 16) u80 80),Z1106,Z1106⟩,(R (R Z2456 u47 47) u64 64),Z3828,(R Z5405 u106 106)⟩,⟨⟨Z1385,Z7428,Z1385,Z1385⟩,Z2674,Z4554,(R Z5689 u120 120)⟩⟩,⟨⟨⟨Z331,(R (R (R Z6292 u16 16) u64 64) u80 80),Z331,Z331⟩,Z1850,Z3093,(R (R Z4876 u8 8) u102 102)⟩,⟨⟨Z971,Z6662,Z971,Z971⟩,(R u43 Z2213 43),Z3614,(R Z5208 u87 87)⟩,⟨⟨Z1152,(R (R Z7328 u16 16) u80 80),Z1152,Z1152⟩,(R u113 Z2509 113),Z3866,(R Z5448 u106 106)⟩,⟨⟨(R u90 Z1440 90),Z7474,(R u90 Z1440 90),(R u90 Z1440 90)⟩,Z2734,(R (R Z4742 u8 8) u76 76),(R Z5789 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5980,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u63 Z1581 63),Z7612,(R u63 Z1581 63),(R u63 Z1581 63)⟩,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z4785 u8 8) u87 87)⟩,⟨⟨Z512,Z6380,Z512,Z512⟩,(R Z1965 u6 6),Z3318,(R (R Z4944 u76 76) u102 102)⟩,⟨⟨Z1006,(R Z6797 u94 94),Z1006,Z1006⟩,(R u43 Z2243 43),Z3691,Z5280⟩,⟨⟨(R Z1227 u8 8),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u113 Z2550 113),(R (R Z4036 u8 8) u120 120),(R Z5499 u120 120)⟩⟩,⟨⟨⟨Z161,Z6140,Z161,Z161⟩,⟨Z1658,(R (R Z7659 u64 64) u94 94),Z1658,Z1658⟩,(R u49 Z2902 49),(R Z4810 u8 8)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z6458 u94 94),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z2048,Z3439,(R Z4993 u76 76)⟩,⟨⟨Z1065,(R Z6882 u64 64),Z1065,Z1065⟩,(R u45 Z2309 45),Z3765,(R Z5323 u120 120)⟩,⟨⟨(R u90 Z1337 90),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u90 Z1337 90),(R u90 Z1337 90)⟩,Z2645,Z4334,(R (R Z5572 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R (R (R Z1782 u66 66) u102 102) u106 106),Z7819,(R (R (R Z1782 u66 66) u102 102) u106 106),(R (R (R Z1782 u66 66) u102 102) u106 106)⟩,(R u107 Z3033 107),(R (R Z4860 u8 8) u102 102)⟩,⟨⟨Z883,Z6558,Z883,Z883⟩,Z2093,Z3545,(R (R Z5025 u76 76) u120 120)⟩,⟨⟨Z1122,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1122,Z1122⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3842,(R Z5419 u87 87)⟩,⟨⟨Z1411,(R Z7444 u94 94),Z1411,Z1411⟩,(R Z2680 u120 120),(R Z4576 u120 120),(R Z5702 u120 120)⟩⟩,⟨⟨⟨Z344,Z6304,Z344,Z344⟩,Z1862,Z3103,(R (R Z4880 u8 8) u102 102)⟩,⟨⟨(R Z985 u87 87),Z6680,(R Z985 u87 87),(R Z985 u87 87)⟩,(R u43 Z2224 43),Z3620,(R Z5214 u102 102)⟩,⟨⟨Z1158,(R (R Z7333 u16 16) u80 80),Z1158,Z1158⟩,(R u113 Z2515 113),Z3881,Z5464⟩,⟨⟨(R u90 Z1452 90),Z7483,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u126 Z2778 126),(R (R Z4746 u8 8) u76 76),(R Z5798 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6012,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u63 Z1592 63),Z7619,(R u63 Z1592 63),(R u63 Z1592 63)⟩,Z2844,(R (R Z4791 u8 8) u102 102)⟩,⟨⟨(R u43 Z531 43),Z6404,(R u43 Z531 43),(R u43 Z531 43)⟩,Z2006,Z3337,(R Z4954 u76 76)⟩,⟨⟨Z1016,Z6813,Z1016,Z1016⟩,(R u43 Z2248 43),Z3712,(R Z5294 u120 120)⟩,⟨⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z7367 u16 16) u80 80) u94 94),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,(R u113 Z2554 113),(R Z4104 u76 76),(R Z5525 u87 87)⟩⟩,⟨⟨⟨Z186,Z6156,Z186,Z186⟩,⟨(R (R Z1674 u80 80) u94 94),Z7752,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2960,(R (R (R Z4818 u8 8) u87 87) u102 102)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z6472,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2052,Z3467,(R (R Z4998 u76 76) u120 120)⟩,⟨⟨(R Z1091 u87 87),Z7077,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3797,(R Z5359 u120 120)⟩,⟨⟨(R u90 Z1348 90),Z7416,(R u90 Z1348 90),(R u90 Z1348 90)⟩,Z2651,(R Z4354 u120 120),Z5667⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R Z6270 u16 16) u80 80),(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,⟨(R u107 Z1815 107),Z7833,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z3052,(R (R Z4864 u8 8) u120 120)⟩,⟨⟨(R u90 Z920 90),(R Z6586 u94 94),(R u90 Z920 90),(R u90 Z920 90)⟩,(R Z2100 u120 120),Z3572,(R (R Z5038 u76 76) u120 120)⟩,⟨⟨Z1128,(R (R Z7314 u16 16) u80 80),Z1128,Z1128⟩,(R (R Z2485 u80 80) u110 110),Z3848,(R Z5424 u87 87)⟩,⟨⟨Z1420,(R Z7456 u94 94),Z1420,Z1420⟩,(R u49 Z2694 49),(R Z4696 u120 120),Z5756⟩⟩,⟨⟨⟨(R Z351 u87 87),Z6320,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1885,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z4886 u8 8)⟩,⟨⟨Z991,Z6692,Z991,Z991⟩,(R u107 Z2228 107),Z3639,(R Z5218 u120 120)⟩,⟨⟨Z1166,(R (R Z7339 u16 16) u80 80),Z1166,Z1166⟩,Z2522,Z3885,Z5468⟩,⟨⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z7572,(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,Z2790,(R Z4769 u8 8),(R Z5811 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5843 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R (R Z1544 u14 14) u26 26) u29 29) u62 62),Z7595,(R (R (R (R Z1544 u14 14) u26 26) u29 29) u62 62),(R (R (R (R Z1544 u14 14) u26 26) u29 29) u62 62)⟩,(R u63 Z2801 63),(R (R Z4776 u8 8) u102 102)⟩,⟨⟨Z386,Z6352,Z386,Z386⟩,Z1890,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z4895 u8 8)⟩,⟨⟨Z998,(R (R (R Z6770 u16 16) u80 80) u94 94),Z998,Z998⟩,(R u107 Z2235 107),Z3672,(R (R Z5231 u87 87) u120 120)⟩,⟨⟨Z1206,(R (R (R Z7344 u16 16) u80 80) u94 94),Z1206,Z1206⟩,(R u49 Z2527 49),(R Z3989 u8 8),Z5478⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6108 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1623 u87 87) u127 127),Z7647,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,Z2856,(R Z4801 u8 8)⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z6428,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,Z2025,Z3359,(R (R Z4960 u76 76) u106 106)⟩,⟨⟨Z1027,(R Z6851 u94 94),Z1027,Z1027⟩,(R u107 Z2273 107),Z3758,Z5315⟩,⟨⟨(R (R Z1276 u26 26) u29 29),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u49 Z2576 49),Z4256,(R (R Z5545 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6240 u16 16) u80 80),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7772 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2999,(R Z4840 u8 8)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6484,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2061,Z3496,(R (R Z5015 u76 76) u106 106)⟩,⟨⟨Z1100,(R (R Z7296 u16 16) u80 80),Z1100,Z1100⟩,(R u109 (R u107 Z2419 107) 109),Z3825,Z5387⟩,⟨⟨Z1361,Z7424,Z1361,Z1361⟩,Z2664,Z4479,(R Z5676 u120 120)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z6280 u16 16) u80 80),(R Z321 u8 8),(R Z321 u8 8)⟩,Z1841,Z3076,(R Z4871 u8 8)⟩,⟨⟨Z959,Z6640,Z959,Z959⟩,(R Z2177 u10 10),Z3601,Z5193⟩,⟨⟨(R u70 Z1140 70),(R (R Z7325 u16 16) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u113 Z2506 113),Z3861,Z5444⟩,⟨⟨Z1431,Z7468,Z1431,Z1431⟩,(R u113 Z2719 113),(R (R (R Z4737 u8 8) u76 76) u87 87),(R (R Z5775 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5968 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1578,(R Z7601 u94 94),Z1578,Z1578⟩,Z2810,(R (R Z4780 u8 8) u120 120)⟩,⟨⟨(R u70 Z395 70),Z6372,(R u70 Z395 70),(R u70 Z395 70)⟩,(R Z1939 u102 102),(R u126 Z3306 126),(R (R Z4933 u76 76) u120 120)⟩,⟨⟨Z1002,Z6786,Z1002,Z1002⟩,(R u107 Z2239 107),Z3683,Z5268⟩,⟨⟨Z1219,(R (R Z7357 u16 16) u80 80),Z1219,Z1219⟩,(R u49 Z2531 49),(R (R Z4026 u8 8) u106 106),Z5491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6124,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7654 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R Z2864 u64 64),(R (R Z4807 u8 8) u106 106)⟩,⟨⟨(R u45 Z631 45),Z6450,(R u45 Z631 45),(R u45 Z631 45)⟩,Z2044,Z3433,(R (R Z4969 u76 76) u87 87)⟩,⟨⟨Z1036,(R Z6868 u64 64),Z1036,Z1036⟩,(R u45 Z2300 45),Z3762,Z5320⟩,⟨⟨(R u93 (R u90 Z1287 90) 93),(R (R Z7384 u16 16) u80 80),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,Z2628,Z4330,(R (R Z5555 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6248 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1779 u66 66) u102 102) u106 106),(R Z7783 u94 94),(R (R (R Z1779 u66 66) u102 102) u106 106),(R (R (R Z1779 u66 66) u102 102) u106 106)⟩,(R u63 (R u43 Z3016 43) 63),(R (R Z4845 u8 8) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6540,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2080,Z3506,(R Z5022 u76 76)⟩,⟨⟨Z1108,(R (R Z7302 u16 16) u80 80),Z1108,Z1108⟩,(R (R Z2457 u16 16) u47 47),Z3829,(R Z5408 u120 120)⟩,⟨⟨Z1391,Z7429,Z1391,Z1391⟩,(R Z2675 u120 120),(R Z4558 u102 102),(R Z5693 u106 106)⟩⟩,⟨⟨⟨Z333,Z6296,Z333,Z333⟩,Z1853,Z3096,(R (R (R Z4877 u8 8) u102 102) u106 106)⟩,⟨⟨Z982,Z6674,Z982,Z982⟩,(R u43 Z2214 43),Z3616,Z5210⟩,⟨⟨Z1154,(R (R Z7330 u16 16) u80 80),Z1154,Z1154⟩,(R u113 Z2510 113),Z3868,Z5449⟩,⟨⟨(R u90 Z1441 90),Z7475,(R u90 Z1441 90),(R u90 Z1441 90)⟩,Z2737,(R (R (R Z4743 u8 8) u76 76) u102 102),(R Z5791 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 Z1582 63),Z7613,(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z4787 u8 8)⟩,⟨⟨(R u43 Z519 43),Z6384,(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1967 u6 6),Z3321,(R Z4947 u76 76)⟩,⟨⟨Z1007,(R Z6809 u94 94),Z1007,Z1007⟩,(R u43 Z2244 43),Z3707,(R Z5281 u120 120)⟩,⟨⟨Z1238,(R (R (R Z7364 u16 16) u80 80) u94 94),Z1238,Z1238⟩,(R u113 Z2551 113),(R Z4038 u8 8),Z5500⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6144,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1660,Z7663,Z1660,Z1660⟩,(R Z2942 u125 125),(R (R Z4814 u8 8) u87 87)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z6460 u94 94),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z2049,Z3460,(R (R Z4994 u76 76) u102 102)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7055 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2310 45),Z3767,Z5324⟩,⟨⟨(R u90 (R u74 Z1341 74) 90),Z7411,(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,Z2646,Z4336,Z5663⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u43 Z1789 43),Z7823,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u107 Z3035 107),(R Z4861 u8 8)⟩,⟨⟨(R Z904 u26 26),Z6560,(R Z904 u26 26),(R Z904 u26 26)⟩,(R (R Z2096 u102 102) u120 120),Z3547,(R Z5026 u76 76)⟩,⟨⟨(R u70 Z1124 70),(R (R Z7307 u16 16) u80 80),(R u70 Z1124 70),(R u70 Z1124 70)⟩,Z2478,Z3843,(R Z5421 u87 87)⟩,⟨⟨Z1412,Z7451,Z1412,Z1412⟩,Z2681,Z4594,(R Z5753 u102 102)⟩⟩,⟨⟨⟨Z348,Z6312,Z348,Z348⟩,Z1879,(R u63 (R u45 Z3117 45) 63),(R (R Z4883 u8 8) u106 106)⟩,⟨⟨Z986,Z6684,Z986,Z986⟩,(R (R u43 Z2225 43) u47 47),Z3633,Z5215⟩,⟨⟨Z1160,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1160,Z1160⟩,(R u113 Z2516 113),Z3882,(R Z5465 u102 102)⟩,⟨⟨(R u90 Z1454 90),(R Z7532 u94 94),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R (R Z2783 u102 102) u120 120),(R (R (R Z4747 u8 8) u76 76) u120 120),Z5799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6016,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1599 93),Z7623,(R u93 Z1599 93),(R u93 Z1599 93)⟩,Z2847,(R Z4794 u8 8)⟩,⟨⟨(R u107 Z556 107),Z6412,(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z2017 u47 47),Z3339,(R Z4956 u76 76)⟩,⟨⟨Z1019,Z6814,Z1019,Z1019⟩,(R u43 Z2249 43),Z3715,(R (R Z5299 u106 106) u120 120)⟩,⟨⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z7368 u16 16) u80 80) u94 94),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,(R u113 Z2555 113),(R (R Z4106 u76 76) u120 120),(R Z5527 u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z6160,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨(R (R Z1677 u80 80) u94 94),Z7754,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R (R Z2968 u26 26) u62 62),(R (R (R Z4820 u8 8) u87 87) u106 106)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z6474,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z2054,Z3488,(R Z4999 u76 76)⟩,⟨⟨Z1095,(R Z7098 u94 94),Z1095,Z1095⟩,(R u45 Z2330 45),Z3799,Z5373⟩,⟨⟨(R u90 (R u74 Z1349 74) 90),Z7417,(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,Z2652,(R Z4356 u120 120),(R Z5668 u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z6272 u16 16) u80 80),Z300,Z300⟩,⟨(R u107 Z1819 107),(R Z7847 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z3056,(R Z4865 u8 8)⟩,⟨⟨(R u90 Z924 90),(R Z6592 u94 94),(R u90 Z924 90),(R u90 Z924 90)⟩,(R (R Z2101 u102 102) u120 120),Z3575,(R (R Z5042 u76 76) u106 106)⟩,⟨⟨(R u70 Z1131 70),(R (R Z7320 u16 16) u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u49 Z2490 49),Z3854,(R (R Z5425 u87 87) u106 106)⟩,⟨⟨Z1421,(R Z7457 u94 94),Z1421,Z1421⟩,Z2705,(R Z4710 u120 120),(R Z5757 u120 120)⟩⟩,⟨⟨⟨(R Z352 u87 87),Z6326,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1886,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z4889 u8 8) u106 106)⟩,⟨⟨Z993,(R Z6700 u64 64),Z993,Z993⟩,(R u107 Z2230 107),Z3641,Z5219⟩,⟨⟨Z1167,(R (R Z7340 u16 16) u80 80),Z1167,Z1167⟩,(R u49 Z2523 49),Z3886,(R Z5469 u120 120)⟩,⟨⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),Z7573,(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,(R u63 Z2792 63),(R (R Z4770 u8 8) u87 87),(R Z5818 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5857 u106 106) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),(R Z7598 u94 94),(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,(R u63 Z2802 63),(R Z4777 u8 8)⟩,⟨⟨Z389,Z6354,Z389,Z389⟩,(R u45 Z1892 45),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z4898 u8 8) u120 120)⟩,⟨⟨Z999,(R (R Z6773 u16 16) u80 80),Z999,Z999⟩,(R u107 Z2236 107),Z3674,Z5248⟩,⟨⟨Z1208,(R (R (R Z7353 u16 16) u80 80) u94 94),Z1208,Z1208⟩,(R u49 Z2528 49),(R Z3991 u8 8),(R Z5483 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6112,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1625,Z7648,Z1625,Z1625⟩,Z2859,(R Z4803 u8 8)⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z6432,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,Z2032,Z3385,(R Z4961 u76 76)⟩,⟨⟨Z1028,(R Z6852 u94 94),Z1028,Z1028⟩,(R u107 Z2274 107),Z3759,Z5317⟩,⟨⟨(R Z1278 u26 26),(R (R Z7377 u16 16) u80 80),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u49 Z2579 49),Z4321,(R Z5546 u87 87)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z6242 u16 16) u80 80),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1731,(R Z7776 u94 94),Z1731,Z1731⟩,(R u63 (R u43 Z3005 43) 63),(R (R Z4841 u8 8) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6492 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2063,Z3498,(R Z5016 u76 76)⟩,⟨⟨Z1102,(R (R Z7297 u16 16) u80 80),Z1102,Z1102⟩,(R u109 (R u107 Z2421 107) 109),Z3826,(R Z5392 u102 102)⟩,⟨⟨Z1362,(R Z7425 u94 94),Z1362,Z1362⟩,Z2669,(R Z4498 u120 120),Z5677⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6284 u16 16) u80 80),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1847,(R Z3077 u64 64),(R (R Z4872 u8 8) u120 120)⟩,⟨⟨Z960,Z6648,Z960,Z960⟩,(R Z2178 u10 10),Z3602,Z5203⟩,⟨⟨(R Z1143 u94 94),(R (R Z7326 u16 16) u80 80),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u113 Z2507 113),Z3863,(R Z5446 u102 102)⟩,⟨⟨Z1432,Z7469,Z1432,Z1432⟩,(R u113 Z2720 113),(R (R Z4739 u8 8) u76 76),(R Z5779 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5972,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u63 Z1579 63),(R Z7602 u94 94),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R (R Z2834 u120 120) u127 127),(R Z4781 u8 8)⟩,⟨⟨Z398,Z6376,Z398,Z398⟩,Z1955,Z3309,(R Z4937 u76 76)⟩,⟨⟨Z1003,Z6788,Z1003,Z1003⟩,(R u107 Z2240 107),Z3684,(R Z5273 u120 120)⟩,⟨⟨Z1223,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1223,Z1223⟩,(R u49 Z2532 49),(R (R Z4028 u8 8) u106 106),(R Z5494 u106 106)⟩⟩,⟨⟨⟨Z139,Z6132,Z139,Z139⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7655 u94 94),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R Z2865 u64 64),(R Z4808 u8 8)⟩,⟨⟨(R u45 Z633 45),Z6454,(R u45 Z633 45),(R u45 Z633 45)⟩,Z2046,Z3434,(R (R Z4974 u76 76) u87 87)⟩,⟨⟨Z1041,Z6870,Z1041,Z1041⟩,(R u45 Z2301 45),Z3763,(R Z5321 u106 106)⟩,⟨⟨(R u90 Z1335 90),(R (R Z7385 u16 16) u80 80),(R u90 Z1335 90),(R u90 Z1335 90)⟩,Z2633,Z4331,(R Z5567 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6254 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z7787 u94 94),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,(R u63 (R u43 Z3018 43) 63),(R Z4846 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6552,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2082,Z3517,(R (R Z5023 u76 76) u106 106)⟩,⟨⟨Z1110,(R (R Z7303 u16 16) u80 80),Z1110,Z1110⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3830,Z5409⟩,⟨⟨Z1399,Z7430,Z1399,Z1399⟩,(R Z2676 u120 120),(R Z4560 u102 102),(R (R Z5694 u106 106) u120 120)⟩⟩,⟨⟨⟨Z335,Z6300,Z335,Z335⟩,Z1856,Z3101,(R (R Z4878 u8 8) u102 102)⟩,⟨⟨(R Z983 u87 87),Z6676,(R Z983 u87 87),(R Z983 u87 87)⟩,(R u43 Z2222 43),Z3618,Z5212⟩,⟨⟨Z1155,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1155,Z1155⟩,(R u113 Z2511 113),Z3875,(R Z5450 u120 120)⟩,⟨⟨(R u90 Z1443 90),Z7479,(R u90 Z1443 90),(R u90 Z1443 90)⟩,Z2750,(R (R Z4744 u8 8) u76 76),(R (R Z5792 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u63 Z1590 63),Z7614,(R u63 Z1590 63),(R u63 Z1590 63)⟩,Z2841,(R Z4789 u8 8)⟩,⟨⟨(R u43 Z521 43),Z6392,(R u43 Z521 43),(R u43 Z521 43)⟩,(R Z1968 u6 6),Z3324,(R (R Z4948 u76 76) u120 120)⟩,⟨⟨Z1008,Z6811,Z1008,Z1008⟩,(R u43 Z2245 43),Z3708,Z5282⟩,⟨⟨Z1241,(R (R (R Z7365 u16 16) u80 80) u94 94),Z1241,Z1241⟩,(R u113 Z2552 113),(R Z4088 u76 76),(R Z5503 u120 120)⟩⟩,⟨⟨⟨Z173,Z6148,Z173,Z173⟩,⟨Z1669,(R Z7739 u94 94),Z1669,Z1669⟩,Z2946,(R (R Z4816 u8 8) u87 87)⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z6464,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z2050,Z3463,(R (R Z4996 u76 76) u106 106)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7056 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2311 45),Z3773,Z5354⟩,⟨⟨(R u90 (R u74 Z1343 74) 90),Z7413,(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,Z2647,Z4350,(R Z5664 u102 102)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z6264 u16 16) u80 80),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u43 Z1801 43),(R Z7826 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u107 Z3045 107),(R (R Z4862 u8 8) u106 106)⟩,⟨⟨(R Z905 u26 26),(R Z6566 u64 64),(R Z905 u26 26),(R Z905 u26 26)⟩,(R (R Z2098 u102 102) u120 120),Z3553,(R (R (R Z5032 u76 76) u102 102) u120 120)⟩,⟨⟨Z1125,(R (R Z7309 u16 16) u80 80),Z1125,Z1125⟩,(R (R Z2483 u80 80) u110 110),Z3845,(R Z5422 u87 87)⟩,⟨⟨Z1413,(R Z7453 u94 94),Z1413,Z1413⟩,(R u49 Z2682 49),Z4602,Z5754⟩⟩,⟨⟨⟨(R Z349 u87 87),(R Z6314 u94 94),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1882,(R u126 Z3195 126),(R Z4884 u8 8)⟩,⟨⟨Z989,(R Z6688 u64 64),Z989,Z989⟩,(R u107 Z2226 107),Z3635,(R Z5216 u106 106)⟩,⟨⟨Z1161,(R (R Z7337 u16 16) u80 80),Z1161,Z1161⟩,(R u113 Z2517 113),Z3883,Z5466⟩,⟨⟨(R Z1464 u76 76),Z7568,(R Z1464 u76 76),(R Z1464 u76 76)⟩,Z2787,(R (R Z4748 u8 8) u76 76),(R Z5807 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z6020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1601 93),Z7627,(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2850,(R (R Z4795 u8 8) u120 120)⟩,⟨⟨(R u107 Z557 107),(R Z6416 u94 94),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z2018 u47 47),Z3351,(R Z4957 u76 76)⟩,⟨⟨Z1020,(R Z6847 u64 64),Z1020,Z1020⟩,(R u43 Z2250 43),Z3716,(R Z5303 u120 120)⟩,⟨⟨(R (R Z1252 u87 87) u120 120),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,(R u113 Z2556 113),(R (R Z4108 u76 76) u120 120),(R (R Z5528 u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z6168 u64 64),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7755,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u126 (R u90 Z2979 90) 126),(R (R (R Z4822 u8 8) u87 87) u120 120)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6476,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z2055,Z3491,(R Z5012 u76 76)⟩,⟨⟨Z1096,(R Z7138 u94 94),Z1096,Z1096⟩,(R u45 Z2331 45),Z3800,(R Z5374 u102 102)⟩,⟨⟨(R u90 (R u74 Z1353 74) 90),Z7418,(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,Z2653,(R (R Z4406 u87 87) u120 120),Z5673⟩⟩,⟨⟨⟨Z315,(R (R Z6274 u16 16) u80 80),Z315,Z315⟩,(R u107 Z1828 107),Z3067,(R (R Z4868 u8 8) u102 102)⟩,⟨⟨(R u90 Z927 90),(R (R Z6598 u64 64) u94 94),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u45 (R u43 Z2103 43) 45),Z3578,(R (R (R Z5043 u76 76) u106 106) u120 120)⟩,⟨⟨(R u70 Z1133 70),(R (R Z7321 u16 16) u80 80),(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u49 Z2491 49),Z3858,(R Z5426 u87 87)⟩,⟨⟨Z1422,(R Z7458 u94 94),Z1422,Z1422⟩,(R u113 Z2708 113),(R (R Z4734 u8 8) u76 76),Z5758⟩⟩,⟨⟨⟨(R u70 Z380 70),Z6332,(R u70 Z380 70),(R u70 Z380 70)⟩,Z1887,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z4890 u8 8) u106 106) u120 120)⟩,⟨⟨Z994,(R Z6708 u64 64),Z994,Z994⟩,(R u107 Z2232 107),Z3652,(R Z5223 u87 87)⟩,⟨⟨Z1168,(R (R Z7341 u16 16) u80 80),Z1168,Z1168⟩,(R u49 Z2524 49),(R (R Z3974 u8 8) u76 76),Z5470⟩,⟨⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),Z7574,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,(R u63 Z2795 63),(R Z4772 u8 8),(R (R Z5819 u102 102) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14606 ok14606)
